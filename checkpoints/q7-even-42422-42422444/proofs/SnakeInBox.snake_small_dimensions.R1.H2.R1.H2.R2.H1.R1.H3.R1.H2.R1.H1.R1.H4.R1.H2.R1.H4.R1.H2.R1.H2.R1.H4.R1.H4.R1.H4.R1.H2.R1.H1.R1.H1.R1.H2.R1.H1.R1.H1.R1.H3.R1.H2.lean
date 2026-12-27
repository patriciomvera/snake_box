import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s40088 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326245) (lf 9003074032256896827400) (lf 90117)) (node (lf 1071953480082833550) (lf 7379409281792660979736) (lf 111063962566726) (lf 1071953480082833550)) (node (lf 100344827939109294114947140) (lf 7822338316140471222316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 141300800765985) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105863934074890) (lf 3342667) (lf 108861181181966) (lf 9961593105863934074890)) (node (lf 135252682399910) (lf 6862900449926877265948) (lf 9224416983027188301898) (lf 135252682399910)) (node (lf 5436448785) (lf 9298113871936450363438) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 141300800765974) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738740763) (lf 3408249) (lf 16375513110) (lf 50031738740763)) (node (lf 4228243487) (lf 8043537107742221467678) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 9298077847537477845046) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302006923448) (lf 17248878696) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100067236446375) (lf 1117002666804314147) (lf 1126008766681628698) (lf 100067236446375)) (node (lf 117661570236615) (lf 7527082322370501181480) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038111) (lf 9298140907827865796680) (lf 14967038111) (lf 14967038111)) (node (lf 2105599) (lf 1126034058066739316) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926016521) (lf 3440943) (lf 1098955282677153804) (lf 40134926016521)) (node (lf 11879702697) (lf 7527082313574408159256) (lf 135255500439656) (lf 11879702697)) (node (lf 121509793800333) (lf 9371909854331165917228) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399415980) (lf 1044923633363648520) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 82209907429036952849072140) (lf 3424599) (lf 8560172033800502018062) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 6641602571436743295004) (lf 12416622745) (lf 12416622745)) (node (lf 22683500628) (lf 7379517383576880857140) (lf 22683500628) (lf 22683500628)) (node (lf 139104664330421) (lf 130852689133594) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17044242358287) (lf 3441021) (lf 1044943972181000214) (lf 17044242358287)) (node (lf 1056831) (lf 7822239229252087496734) (lf 1056831) (lf 1056831)) (node (lf 6107521051) (lf 9298140897932261146678) (lf 6107521051) (lf 6107521051)) (node (lf 140204578857179) (lf 141303619682354) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 128104447402149) (lf 5829855753602429288464) (lf 137449960325156) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 9371846801737359360040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827037) (lf 9372026965513663807564) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 9076437670186895654920) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033271307) (lf 3359035) (lf 107761535320076) (lf 5033271307)) (node (lf 33538661834789) (lf 8043618169236979400728) (lf 909835981346619442) (lf 33538661834789)) (node (lf 52232104534031) (lf 6863008546213539004462) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735727) (lf 1071933685786066956) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1745077) (lf 3195235) (lf 91262015455254) (lf 1745077)) (node (lf 137451705696443) (lf 8043600157037493141532) (lf 137451705696443) (lf 137451705696443)) (node (lf 16443416773) (lf 7600977391653600460852) (lf 16443416773) (lf 16443416773)) (node (lf 136905775538391) (lf 1157559255659610148) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 270367) (lf 810727101253836816) (lf 1126030756914511894) (lf 270367)) (node (lf 1548449) (lf 9371783745845017919518) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 9371864826031473524794) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 1157552660871446598) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11068532865974057410572) (lf 8043537100045640073232) (lf 111061815083046) (lf 11068532865974057410572)) (node (lf 8560226109437932765320) (lf 9371927866530652176424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990891) (lf 9298239990318203011150) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 1044909887320178696) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112711552868493) (lf 3342661) (lf 891790796242731022) (lf 112711552868493)) (node (lf 34638307680295) (lf 9298113859841822457880) (lf 9076707919149887209540) (lf 34638307680295)) (node (lf 131406606491851) (lf 7600959373956556062766) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991998988336) (lf 1098966829294845966) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10330428900450345598984) (lf 3375473) (lf 1125990074983677974) (lf 10330428900450345598984)) (node (lf 12685107357) (lf 8043699236229295472668) (lf 12685107357) (lf 12685107357)) (node (lf 135254830153943) (lf 9371909858729212428340) (lf 135254830153943) (lf 135254830153943)) (node (lf 66528440393817) (lf 1157562554328760358) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10773096719422698307588) (lf 1144006672784883747) (lf 15838576666) (lf 10773096719422698307588)) (node (lf 1459212463588810756) (lf 9372026940224896368670) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376087639) (lf 9298239979323086733370) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186097745982) (lf 1071984265468428392) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 26941189316623) (lf 8043708236831480463376) (lf 13288128562) (lf 26941189316623)) (node (lf 119860593524939) (lf 7600878308063751618604) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355549880488) (lf 9372026971011221946454) (lf 136355549880488) (lf 136355549880488)) (node (lf 3522841) (lf 135249057988616) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 872488965) (lf 3260711) (lf 78074720927756) (lf 872488965)) (node (lf 1450033) (lf 8855148807692109463576) (lf 134153707094086) (lf 1450033)) (node (lf 130306155323595) (lf 9371864818334892130348) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441399271468) (lf 134151224172660) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 113810124972175) (lf 3359055) (lf 130851414065166) (lf 113810124972175)) (node (lf 8120639543) (lf 7822131141761518780444) (lf 9076897073632771997770) (lf 8120639543)) (node (lf 14027448525) (lf 9371909855430677545006) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 141303082745878) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404369013426366930954) (lf 3506553) (lf 108856349179926) (lf 10404369013426366930954)) (node (lf 12819325103) (lf 8043555122140730982430) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 8855364996966898057270) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979451) (lf 17248927854) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1384489) (lf 1080977167783411747) (lf 1126030756914511898) (lf 1384489)) (node (lf 1646665) (lf 7896026211044618059816) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 9372081006510169096264) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 630578716099051528) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083657228297) (lf 3162419) (lf 9395453964) (lf 9740205152083657228297)) (node (lf 11879686289) (lf 9297969744653746339864) (lf 135255768875116) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 9372026947921477763116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1157555955245629448) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 3391835) (lf 7453376396575170412558) (lf 97316511015053)) (node (lf 16711622809) (lf 9297933718055750565916) (lf 16711622809) (lf 16711622809)) (node (lf 5973385285) (lf 9297978767246163886132) (lf 5973385285) (lf 5973385285)) (node (lf 1135041812513849524) (lf 1157516374705487908) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 52228882915343) (lf 3359103) (lf 1126008766681628694) (lf 52228882915343)) (node (lf 466993) (lf 9150404802561591132190) (lf 466993) (lf 466993)) (node (lf 138003542139083) (lf 9372062982216054931510) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034554964132026) (lf 141304022384690) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 128104447385737) (lf 6198808649475800924176) (lf 1098968476816916516) (lf 128104447385737)) (node (lf 110514274869385) (lf 8043699242826365239336) (lf 110514274869385) (lf 110514274869385)) (node (lf 1826977) (lf 7896161339924160348238) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 74770146312200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3375425) (lf 129751768203276) (lf 1155085)) (node (lf 11363716797751741530148) (lf 8043681219631762702360) (lf 1062960569982206002) (lf 11363716797751741530148)) (node (lf 61029271330831) (lf 7896026214343152943150) (lf 61029271330831) (lf 61029271330831)) (node (lf 131407411798191) (lf 141296773840910) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14295670941) (lf 3342691) (lf 129749620047894) (lf 14295670941)) (node (lf 1548349) (lf 7600896313666168111132) (lf 1548349) (lf 1548349)) (node (lf 7986733143) (lf 9298077846437966217268) (lf 7986733143) (lf 7986733143)) (node (lf 136905775308983) (lf 17248337958) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319071) (lf 1134986279256350736) (lf 1062939679260966938) (lf 1319071)) (node (lf 2105529) (lf 9371864810638310735902) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 9371873833230728282170) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245805) (lf 1098987168514752545) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 130304007577741) (lf 9371756716550672252944) (lf 134151559610406) (lf 130304007577741)) (node (lf 1663051) (lf 6862972516317008347180) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 8043744303011894837332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457297) (lf 90169080578056) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112161729937549) (lf 3260743) (lf 1071934784021905422) (lf 112161729937549)) (node (lf 65424633159703) (lf 9298122867041077215256) (lf 9224416979728653418564) (lf 65424633159703)) (node (lf 122609439662223) (lf 9371846805035894243374) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107217) (lf 1125988427059118094) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028833030774792) (lf 3482023) (lf 1062940778772611094) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 7896161312436369653788) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 9372026952319524274228) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 2105394) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 98967590600869) (lf 900815587817930787) (lf 16778215450) (lf 98967590600869)) (node (lf 116561924391109) (lf 7527046293573482151976) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376054863) (lf 9372080998813587701818) (lf 6376054863) (lf 6376054863)) (node (lf 140204310388959) (lf 1157560359734657128) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 61027123585039) (lf 9298122862643030704144) (lf 15972810802) (lf 61027123585039)) (node (lf 1679437) (lf 7600896322462261133356) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 9298239996915272777818) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3326235) (lf 909801896485994504) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 4630618117) (lf 3457321) (lf 9076437672385918910476) (lf 4630618117)) (node (lf 7583703087) (lf 9371702677753190219800) (lf 129755928952906) (lf 7583703087)) (node (lf 112713566560397) (lf 8855364991469339918380) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 88519813021704) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113260302041231) (lf 3227987) (lf 882783596854001678) (lf 113260302041231)) (node (lf 3825541145) (lf 9150296715071022415900) (lf 3825541145) (lf 3825541145)) (node (lf 14027432137) (lf 9371927869829187059758) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 141303753916438) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51129237069837) (lf 3219847) (lf 130849266090006) (lf 51129237069837)) (node (lf 17114325175) (lf 7895990176750040891422) (lf 17114325175) (lf 17114325175)) (node (lf 6241869851) (lf 7896161326730020814902) (lf 6241869851) (lf 6241869851)) (node (lf 1702429936701104186) (lf 16778535034) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 26940786647049) (lf 1117009263874179107) (lf 11006263332) (lf 26940786647049)) (node (lf 57729796874311) (lf 8043618178033072422952) (lf 57729796874311) (lf 57729796874311)) (node (lf 761937) (lf 8043735291414593568844) (lf 761937) (lf 761937)) (node (lf 3227907) (lf 8707493781512778776584) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92369178460297) (lf 3326259) (lf 1125976880844062732) (lf 92369178460297)) (node (lf 16174686353) (lf 7822239225953552613400) (lf 137454926381166) (lf 16174686353)) (node (lf 8707854109071898083468) (lf 7600869301964008489006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 1125988426656464904) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850316) (lf 3375457) (lf 8560199055398266290190) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 8043564128240474112028) (lf 67624059232283) (lf 67624059232283)) (node (lf 7852433477) (lf 7600896326860307644468) (lf 7852433477) (lf 7852433477)) (node (lf 69827109511223) (lf 90163309215777) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550798350) (lf 3473791) (lf 1107996566926999574) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 7527109338470707314718) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 137453853442267) (lf 8043681238323460374586) (lf 137453853442267) (lf 137453853442267)) (node (lf 68727732084845) (lf 1157554859760517188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8560118005452542083208) (lf 8043483056850111528976) (lf 8707773020082839044132) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 9150512894450206359592) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810593) (lf 8043744299713359953998) (lf 1810593) (lf 1810593)) (node (lf 3227913) (lf 1098953083653898248) (lf 3227913) (lf 3227913)))) (node (node (node (lf 42333143965709) (lf 3506497) (lf 137448349712396) (lf 42333143965709)) (node (lf 12685058213) (lf 9298077831044803428376) (lf 1108013059601662002) (lf 12685058213)) (node (lf 114912858300615) (lf 7379535394676855488558) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080995317913600174) (lf 9530515470) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47832447000599) (lf 3309929) (lf 137447140966422) (lf 47832447000599)) (node (lf 8389107771) (lf 8855274910680699322396) (lf 8389107771) (lf 8389107771)) (node (lf 7986667543) (lf 8855364995867386429492) (lf 7986667543) (lf 7986667543)) (node (lf 140204310192311) (lf 1157536166049300518) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 303139) (lf 1134992876326117404) (lf 1062940778772611098) (lf 303139)) (node (lf 9445588753034933305504) (lf 8043744273325080887326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 9371900854828492554298) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 1044946175029739594) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 130304812884109) (lf 7600896307069098344464) (lf 9224254833649393369126) (lf 130304812884109)) (node (lf 12175256455500821782538) (lf 6862999537914772619308) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1621361844068098088) (lf 9371927890719907987540) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3277079) (lf 9127215112) (lf 3277079) (lf 3277079)))) (node (node (node (lf 25840603766799) (lf 3457353) (lf 9529671694) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 9372026936926361485336) (lf 9076707920249398837318) (lf 93696104730989123407757334)) (node (lf 8781650092566125297806) (lf 8855364992568851546158) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107209818288) (lf 141298384551958) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 17044376608779) (lf 3277173) (lf 1125991174495322134) (lf 17044376608779)) (node (lf 1564735) (lf 8855419025868775440412) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 7896044233139708969014) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955257345633878072) (lf 17248583748) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12081004709) (lf 1144009971319816227) (lf 134148203626522) (lf 12081004709)) (node (lf 1630279) (lf 7379481348182792060968) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 9371864833728054919240) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099733975230) (lf 1108015261510713452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 91277957943850287122137102) (lf 5829873772398985314328) (lf 108864805060676) (lf 91277957943850287122137102)) (node (lf 59929625469003) (lf 8855274919476792344620) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846282987) (lf 9372081016405773746266) (lf 16846282987) (lf 16846282987)) (node (lf 3473693) (lf 7453376393276635529224) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 40133315338245) (lf 3457325) (lf 9395421196) (lf 40133315338245)) (node (lf 3288670225) (lf 8043564126041450856472) (lf 137452510462026) (lf 3288670225)) (node (lf 130306155323589) (lf 9298113870836938735660) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 88519813251080) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1187857) (lf 3391829) (lf 1071934784022134798) (lf 1187857)) (node (lf 12416639145) (lf 6862945485923151052828) (lf 12416639145) (lf 12416639145)) (node (lf 14027399313) (lf 9298276001523035996206) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 2105370) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12684861581) (lf 3342715) (lf 909834881834975254) (lf 12684861581)) (node (lf 516157) (lf 7896017198347805163550) (lf 516157) (lf 516157)) (node (lf 6376087579) (lf 8855401025763917086774) (lf 6376087579) (lf 6376087579)) (node (lf 140204713140459) (lf 108862456250418) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 89464347826477860678565896) (lf 1117024657037197347) (lf 129753378816036) (lf 89464347826477860678565896)) (node (lf 44535120437257) (lf 7600959370658021179432) (lf 44535120437257) (lf 44535120437257)) (node (lf 729121) (lf 8855419052257054507084) (lf 729121) (lf 729121)) (node (lf 3293443) (lf 7231763262812585050120) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812294652559497) (lf 3359031) (lf 747674507313201164) (lf 900812294652559497)) (node (lf 1378133375436873762) (lf 9150404799263056248856) (lf 891820483057057842) (lf 1378133375436873762)) (node (lf 52232104534087) (lf 8855247898978539700270) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735787) (lf 10805673996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1482905) (lf 3490145) (lf 9224416950041839468558) (lf 1482905)) (node (lf 11585104751533025091634) (lf 7600869292068403839004) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16443449557) (lf 7896107282434980642868) (lf 16443449557) (lf 16443449557)) (node (lf 1684415537923153974) (lf 1157532867380150308) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 122058542678175) (lf 711647908310794256) (lf 1108015258624950294) (lf 122058542678175)) (node (lf 1564833) (lf 8043618172535514284062) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 7896125300132025040954) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019261) (lf 1157560357318737988) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 59926672416805) (lf 7379409277394614468624) (lf 9224443983734231646244) (lf 59926672416805)) (node (lf 128107132035209) (lf 9371900844932887904296) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105553) (lf 9371909873022863589454) (lf 2105553) (lf 2105553)) (node (lf 3195149) (lf 9127018504) (lf 3195149) (lf 3195149)))) (node (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 78067070582798) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 9298086838244058185752) (lf 9076689904751377694788) (lf 1499191)) (node (lf 114912858267791) (lf 8855274920576303972398) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 1157536164438687758) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044239291973655) (lf 3309933) (lf 882795691481792534) (lf 10256777044239291973655)) (node (lf 4094009373) (lf 8043681221830785957916) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415303) (lf 9298113875234985246772) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371592886) (lf 1157559255793827878) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 29140078370853) (lf 927828389891694622) (lf 13153894426) (lf 29140078370853)) (node (lf 46734412128261) (lf 8855419026968287068190) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832803997) (lf 8855419042361449857082) (lf 14832803997) (lf 14832803997)) (node (lf 69827243663455) (lf 1157559258209747018) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1062952877965025420) (lf 8043681215233716191248) (lf 9224263840848648126502) (lf 1062952877965025420)) (node (lf 120410416455883) (lf 7896017206044386557996) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 9372081013107238862932) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408153) (lf 127552476479496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43432789794827) (lf 3195211) (lf 7231871352502177021966) (lf 43432789794827)) (node (lf 1107989974287311014) (lf 6346391615862070296604) (lf 9003083073541012045894) (lf 1107989974287311014)) (node (lf 7583965263) (lf 7896161322331974303790) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 2105366) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029725442059) (lf 3252619) (lf 13556596758) (lf 50029725442059)) (node (lf 8523341883) (lf 9372026939125384740892) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 7896107283534492270646) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238713) (lf 13557309514) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1324083581899038754) (lf 1144014369366392867) (lf 1044943972181000218) (lf 1324083581899038754)) (node (lf 179225630408775) (lf 8855220874082240544808) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587355) (lf 7896161336625625464904) (lf 17114587355) (lf 17114587355)) (node (lf 1056895) (lf 1108016361022341230) (lf 1056895) (lf 1056895))) (node (node (lf 131404458746023) (lf 8043483061248158040088) (lf 130855037943876) (lf 131404458746023)) (node (lf 44535388872717) (lf 7822320301741961707564) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 88520082333708) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 8707773004689676255240) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 9224434961141814099976) (lf 286725)) (node (lf 1071961176731410574) (lf 7822131139562495524888) (lf 127556637229126) (lf 1071961176731410574)) (node (lf 100344827939109294114947084) (lf 7896125292435443646508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441600868428) (lf 141303082745889) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 9961593105864873607183) (lf 3391821) (lf 111060204470286) (lf 9961593105864873607183)) (node (lf 1515577) (lf 7379409283991684235292) (lf 9003074068540780544074) (lf 1515577)) (node (lf 7583965257) (lf 9371900848231422787630) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 127554154201110) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738707979) (lf 3424633) (lf 16509747222) (lf 50031738707979)) (node (lf 8523341871) (lf 6420241643651337650206) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 9371864823832450269238) (lf 14564384921) (lf 14564384921)) (node (lf 9445854496202495295672) (lf 15839010924) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11678318759) (lf 1144024264971190307) (lf 1062960569982205978) (lf 11678318759)) (node (lf 13826064583) (lf 8043591156435308150824) (lf 13826064583) (lf 13826064583)) (node (lf 17114587343) (lf 9371927884122838220872) (lf 17114587343) (lf 17114587343)) (node (lf 2105597) (lf 1126035157578367094) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 1107962482066112524) (lf 40134926082057)) (node (lf 11879702673) (lf 7822230218754297856024) (lf 137454523727976) (lf 11879702673)) (node (lf 130305886822541) (lf 8855419034664868462636) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 1157552656710696968) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 82209907429036952849072136) (lf 3473751) (lf 8781532962685419290638) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 6862963500321660567580) (lf 16711622837) (lf 16711622837)) (node (lf 22683533396) (lf 7527091336166825705524) (lf 22683533396) (lf 22683533396)) (node (lf 1135043461982863572) (lf 134151224066074) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 34636696870935) (lf 3473789) (lf 1062958370958917654) (lf 34636696870935)) (node (lf 499769) (lf 7896026205547059920926) (lf 499769) (lf 499769)) (node (lf 8255135771) (lf 9371927874227233570870) (lf 8255135771) (lf 8255135771)) (node (lf 9372081034555501134042) (lf 135247849472033) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 101716168335497) (lf 6715299469142098378768) (lf 882795691481907236) (lf 101716168335497)) (node (lf 114912455614661) (lf 7600977385056530694184) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 9298276018015710412876) (lf 1827033) (lf 1827033)) (node (lf 3449251) (lf 9224011622776840503304) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1812062219) (lf 3391803) (lf 108861046964236) (lf 1812062219)) (node (lf 64324987412517) (lf 9371783742546483036184) (lf 1071965570347876402) (lf 64324987412517)) (node (lf 61028197556239) (lf 7379517380278345973806) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 1098966829160628236) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12147990681) (lf 3228003) (lf 213014) (lf 12147990681)) (node (lf 137451705696443) (lf 9371765730346996776988) (lf 137451705696443) (lf 137451705696443)) (node (lf 1098999269854716100) (lf 7822338320538517733428) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775538359) (lf 1107975676205760545) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 270365) (lf 900799095143424016) (lf 1108019656671526934) (lf 270365)) (node (lf 2105533) (lf 8043681222930297585694) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 8043708259921224646714) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 1062958374515998790) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 90673421238059478307602444) (lf 6862963493724590800912) (lf 127554489745446) (lf 90673421238059478307602444)) (node (lf 8560262138234951729288) (lf 9372026945722454507560) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1982698) (lf 9372026966613175435342) (lf 1982698) (lf 1982698)) (node (lf 3375377) (lf 1062924286098096136) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112711552966797) (lf 3162439) (lf 909805195020648462) (lf 112711552966797)) (node (lf 30239992635415) (lf 9371900836136794882072) (lf 9224281871739832057924) (lf 30239992635415)) (node (lf 122609439694991) (lf 8855337970971087274030) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991730552880) (lf 1157559254183215118) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10330573015638421454856) (lf 3408241) (lf 11140382742) (lf 10330573015638421454856)) (node (lf 16980091067) (lf 9371864809538799108124) (lf 16980091067) (lf 16980091067)) (node (lf 135254427492550) (lf 9150566944242804670516) (lf 135254427492550) (lf 135254427492550)) (node (lf 66528440393785) (lf 409633) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773132748219717271556) (lf 900814488306286627) (lf 15972810778) (lf 10773132748219717271556)) (node (lf 1459212463857246212) (lf 9372062969021915398174) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376087631) (lf 9372026955618059157562) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711701987074490430) (lf 1157555961688080488) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 61026184060943) (lf 9371873810140984098832) (lf 13556596786) (lf 61026184060943)) (node (lf 128656686547147) (lf 7822239236948668891180) (lf 128656686547147) (lf 128656686547147)) (node (lf 131957033337000) (lf 9298276023513268551766) (lf 131957033337000) (lf 131957033337000)) (node (lf 3244315) (lf 137448081276936) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 2483101701) (lf 3309863) (lf 7231763265011608305676) (lf 2483101701)) (node (lf 3288719405) (lf 9297870665461944008728) (lf 135253218738246) (lf 3288719405)) (node (lf 114912724082829) (lf 7822347323339725979692) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 137449759055994) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113811198713999) (lf 3457359) (lf 134149948997646) (lf 113811198713999)) (node (lf 3825639465) (lf 7895918118056491204636) (lf 9076897090125446414440) (lf 3825639465)) (node (lf 14027448521) (lf 8855419035764380090414) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768820) (lf 130852689133590) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10404369013426501148682) (lf 3539321) (lf 111055640870934) (lf 10404369013426501148682)) (node (lf 12819325087) (lf 9371720695450234617886) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 9150512902146787754038) (lf 14564270233) (lf 14564270233)) (node (lf 68727731871803) (lf 16375881844) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 22542605918217) (lf 1117005965339246627) (lf 1126034055449444378) (lf 22542605918217)) (node (lf 44535120453701) (lf 9371765736944066543656) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 8855365009061525962828) (lf 778329) (lf 778329)) (node (lf 3187075) (lf 630578716367486984) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187435657) (lf 3195187) (lf 909804095509053452) (lf 110511187435657)) (node (lf 16174686381) (lf 9371756720948718764056) (lf 137454792163436) (lf 16174686381)) (node (lf 8707800064226900869260) (lf 9372062976718496792620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 1098966828892192776) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697043081) (lf 3490139) (lf 8560181040999756775438) (lf 114908697043081)) (node (lf 1531963) (lf 9371720694350722990108) (lf 1531963) (lf 1531963)) (node (lf 7852466261) (lf 9371765743541136310324) (lf 7852466261) (lf 7852466261)) (node (lf 1135043461982617780) (lf 11006148641) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 52231030431771) (lf 3383707) (lf 1044946171204288534) (lf 52231030431771)) (node (lf 1056825) (lf 9297978755151535980574) (lf 1056825) (lf 1056825)) (node (lf 138003676356811) (lf 9372080996614564446262) (lf 138003676356811) (lf 138003676356811)) (node (lf 9298289549712696230074) (lf 1157533969039278148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6789194545579406164104) (lf 6346382602065745772560) (lf 1107975676205875236) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 9371864816135868874792) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810649) (lf 8855392031758801862734) (lf 1810649) (lf 1810649)) (node (lf 3383707) (lf 891787497707847688) (lf 3383707) (lf 3383707)))) (node (node (node (lf 15944059559941) (lf 3408193) (lf 130851279847436) (lf 15944059559941)) (node (lf 11363716799950966136868) (lf 9298059816646293913624) (lf 1071967769371164722) (lf 11363716799950966136868)) (node (lf 100949364644900102929465414) (lf 8855256906177794457646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773255855) (lf 1157516373229092878) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 116560313417880) (lf 3178857) (lf 130849265893398) (lf 116560313417880)) (node (lf 4094124085) (lf 7822257242551085383708) (lf 4094124085) (lf 4094124085)) (node (lf 6376054807) (lf 9371864822732938641460) (lf 6376054807) (lf 6376054807)) (node (lf 140204310421719) (lf 141298384650278) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319069) (lf 1143993478645309456) (lf 1098968476816801818) (lf 1319069)) (node (lf 1450145) (lf 8043708244528061857822) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 7896161328929044070458) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 1157559257941311558) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103915460010125) (lf 7896026197850478526480) (lf 135251071254566) (lf 103915460010125)) (node (lf 50033081294923) (lf 7527055302971760164908) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 9298122900026426048596) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490065) (lf 7453223270889304653832) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112161730035853) (lf 3293511) (lf 1098956382188781582) (lf 112161730035853)) (node (lf 93694038668630720082395158) (lf 9371909843336049639448) (lf 8560199086184591867974) (lf 93694038668630720082395158)) (node (lf 131405532684431) (lf 9371864819434403758126) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856689) (lf 1157562552718147598) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416393353) (lf 3506545) (lf 1071947978161569814) (lf 12416393353)) (node (lf 12684992669) (lf 8043735265026314502172) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 9372062981116543303732) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077753) (lf 13153894433) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 98967590600869) (lf 918829986595848227) (lf 107756703334426) (lf 98967590600869)) (node (lf 13691846853) (lf 7600833269868454576168) (lf 13691846853) (lf 13691846853)) (node (lf 8523604055) (lf 8855355999663247949896) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 1126027460996972648) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11142112670088899641358) (lf 9372026932528314974224) (lf 16375513138) (lf 11142112670088899641358)) (node (lf 59928820162635) (lf 7822257251347178405932) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 9372026973210245202010) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 1107960283043086344) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 4630814725) (lf 3506473) (lf 9224011624975863758860) (lf 4630814725)) (node (lf 3288703017) (lf 7822194189957278826520) (lf 130855440597066) (lf 3288703017)) (node (lf 130306960629963) (lf 9371873825534146887724) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639725) (lf 738678858701897736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113261375783055) (lf 3277139) (lf 891790796242960398) (lf 113261375783055)) (node (lf 8120639529) (lf 9297870667660967264284) (lf 8120639529) (lf 8120639529)) (node (lf 16174948557) (lf 9150666020136072118318) (lf 16174948557) (lf 16174948557)) (node (lf 136905641320661) (lf 137449758998550) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164998020239958042) (lf 3244411) (lf 135247849472022) (lf 10478164998020239958042)) (node (lf 12819226783) (lf 8043564129339985739806) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978075) (lf 8855392018564662329398) (lf 67626206978075) (lf 67626206978075)) (node (lf 1702428837122097210) (lf 16778272890) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 57727112224777) (lf 1144030862041055267) (lf 107763145932836) (lf 57727112224777)) (node (lf 48933166964745) (lf 9297996775047603634216) (lf 48933166964745) (lf 48933166964745)) (node (lf 761889) (lf 9298113888429124780108) (lf 761889) (lf 761889)) (node (lf 3252619) (lf 639585915353808904) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109961364504713) (lf 3391797) (lf 6125057699778824273932) (lf 109961364504713)) (node (lf 32439284441139) (lf 7896026202248525037592) (lf 135256305746036) (lf 32439284441139)) (node (lf 1695823) (lf 7822230230848925761582) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253550) (lf 725157614727577612) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674638256168252850312) (lf 3408225) (lf 9002920913168100835342) (lf 7674638256168252850312)) (node (lf 67624193450011) (lf 9371729701549977747484) (lf 67624193450011) (lf 67624193450011)) (node (lf 12544308438262711230532) (lf 7896044232040197341236) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440148023) (lf 90170758414372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550765582) (lf 3506559) (lf 1062977062656868374) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 7600896314765679738910) (lf 1564861) (lf 1564861)) (node (lf 1126021967399051466) (lf 9298059835337991585850) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727732084829) (lf 1157555959272161348) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8560118009301034123400) (lf 9371648630159615164432) (lf 9002920925262728740900) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 9371873823335123632168) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777873) (lf 8855401038958056620110) (lf 1777873) (lf 1777873)) (node (lf 3260681) (lf 1107960283042856968) (lf 3260681) (lf 3260681)))) (node (node (node (lf 42334217707533) (lf 3522881) (lf 7453367388276404027404) (lf 42334217707533)) (node (lf 134702859460773) (lf 9371864807339775852568) (lf 1126029657402867762) (lf 134702859460773)) (node (lf 131405666967755) (lf 7600896323561772761134) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788145326) (lf 17248141326) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47832447049751) (lf 3342697) (lf 747687700647411734) (lf 47832447049751)) (node (lf 4094074925) (lf 9150422815860589019164) (lf 4094074925) (lf 4094074925)) (node (lf 65427317907479) (lf 9371873829932193398836) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050661371822294) (lf 1157552658723962918) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 319523) (lf 783713199668355102) (lf 1107976775717404698) (lf 319523)) (node (lf 1613893) (lf 8855401012569777553438) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 8043744288718243676218) (lf 14832853149) (lf 14832853149)) (node (lf 9445872510601273245884) (lf 1157552661139882058) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 846773498580074636) (lf 8043618164838932889616) (lf 8707755006783841157158) (lf 846773498580074636)) (node (lf 1486230763086635018) (lf 7527082324569524437036) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1621357445551554600) (lf 9298239993616737894484) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293463) (lf 107761266884616) (lf 3293463) (lf 3293463)))) (node (node (node (lf 43432789811215) (lf 3490121) (lf 90169483231246) (lf 43432789811215)) (node (lf 135802102669479) (lf 9372062965723380514840) (lf 8781695123058330501190) (lf 135802102669479)) (node (lf 8781650092566125265038) (lf 9150512897748741242926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464106941382832) (lf 270358) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 32437673631771) (lf 3309941) (lf 409622) (lf 32437673631771)) (node (lf 4228341815) (lf 9150566931048665137180) (lf 4228341815) (lf 4228341815)) (node (lf 8120901717) (lf 8043618185729653817398) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 13288128545) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368103) (lf 1080962874132037667) (lf 137447141163034) (lf 1368103)) (node (lf 47834058006599) (lf 7527055300772736909352) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 8855365006862502707272) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 1157560360003092588) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 97318524477583) (lf 6715317487938654404632) (lf 111063828348996) (lf 97318524477583)) (node (lf 51132458688525) (lf 9297996777246626889772) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 9372063014101892137072) (lf 16040943819) (lf 16040943819)) (node (lf 3490077) (lf 8781541966586139164680) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 40133852209157) (lf 3506477) (lf 76969169567756) (lf 40133852209157)) (node (lf 7583703081) (lf 6715425574329711493144) (lf 129757942218856) (lf 7583703081)) (node (lf 114912724033677) (lf 9371900847131911159852) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 1157532865501102088) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9346855575561) (lf 3424597) (lf 1107963581577969678) (lf 9346855575561)) (node (lf 12416639129) (lf 7527028272577902870556) (lf 12416639129) (lf 12416639129)) (node (lf 16174948497) (lf 9372062977818008420398) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 111061479538714) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14832345229) (lf 3375485) (lf 1071964470836232214) (lf 14832345229)) (node (lf 516153) (lf 8043591150937750011934) (lf 516153) (lf 516153)) (node (lf 52232909840411) (lf 9150548930943806783542) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067229403) (lf 141300800766002) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 97318121824421) (lf 1144046255204073507) (lf 130852890460196) (lf 97318121824421)) (node (lf 57729259970569) (lf 7822320299542938452008) (lf 57729259970569) (lf 57729259970569)) (node (lf 1056849) (lf 9298140910026889052236) (lf 1056849) (lf 1056849)) (node (lf 3318163) (lf 7305550239107557474312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652559497) (lf 3424567) (lf 7453232280287582666764) (lf 900812294652559497)) (node (lf 1482805) (lf 9297978751853001097240) (lf 909834881834975282) (lf 1482805)) (node (lf 61028197556295) (lf 9150395804158429397038) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090831) (lf 17248124940) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1745049) (lf 3514795) (lf 9003074035555431710734) (lf 1745049)) (node (lf 11585104751533025091610) (lf 8043591149838238384156) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134705007206597) (lf 8043681235024925491252) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684412239320891446) (lf 1157533966891794468) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 999903581619609742) (lf 756683904920084496) (lf 1126029657402867734) (lf 999903581619609742)) (node (lf 2105535) (lf 8855274911780210950174) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 8043699252721969889338) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366109) (lf 1126007669787672644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 59927477723173) (lf 7526983229984559317008) (lf 11140481062) (lf 59927477723173)) (node (lf 128107668906121) (lf 8043744278822639026216) (lf 128107668906121) (lf 128107668906121)) (node (lf 1712289) (lf 9298140911126400680014) (lf 1712289) (lf 1712289)) (node (lf 3244301) (lf 74770146344968) (lf 3244301) (lf 3244301)))) (node (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 9529638926) (lf 81000834017446539126980612)) (node (lf 31339772796967) (lf 9371873814539030609944) (lf 8560199085085080240196) (lf 31339772796967)) (node (lf 122609439695047) (lf 9150422825756193669166) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856913457) (lf 1062938032275816462) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1252047979033067543) (lf 3211631) (lf 1071946878649925654) (lf 1252047979033067543)) (node (lf 8389107757) (lf 9371846795140289593372) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068487) (lf 9371900851529957670964) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280234678) (lf 1107976778603741222) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 29139809902597) (lf 1080950779503992862) (lf 13288128538) (lf 29139809902597)) (node (lf 1459212463857270853) (lf 9150566932148176764958) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353229) (lf 9150566947541339553850) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227999) (lf 1157560357721391178) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1062952877763625100) (lf 9371846788543219826704) (lf 8707773021182350671910) (lf 1062952877763625100)) (node (lf 129206509478091) (lf 8043591158634331406380) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789159081) (lf 9298140915524447191126) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424537) (lf 129751499767816) (lf 3424537) (lf 3424537)))) (node (node (node (lf 43433863667727) (lf 3244363) (lf 9224119712466432475150) (lf 43433863667727)) (node (lf 135252682408119) (lf 6420178592157042720796) (lf 9224471024023693590598) (lf 135252682408119)) (node (lf 5436465169) (lf 8043735274921919152174) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 17247387670) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738724379) (lf 3277175) (lf 15570108438) (lf 50031738724379)) (node (lf 4228309039) (lf 9372062967922403770396) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 8043681236124437119030) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360920) (lf 17248632906) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1324087979945549858) (lf 918844280247222307) (lf 1062958370958917658) (lf 1324087979945549858)) (node (lf 179226167279687) (lf 9150368779262130241576) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070879) (lf 9371900862525073948744) (lf 14967070879) (lf 14967070879)) (node (lf 1056893) (lf 1126030759531855982) (lf 1056893) (lf 1056893))) (node (node (lf 131403384938639) (lf 6420178589958019465240) (lf 134153572876356) (lf 131403384938639)) (node (lf 59929625468997) (lf 7896107278036934131756) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 88520216551438) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178789) (lf 8781559980984648679432) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286731) (lf 3211559) (lf 639588114645499916) (lf 286731)) (node (lf 8781505959783715618958) (lf 7895918115857467949080) (lf 129755660517446) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 8043699245025388494892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441600868396) (lf 141303216980001) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 9961593105864873598986) (lf 3457357) (lf 127552879132686) (lf 9961593105864873598986)) (node (lf 3825655861) (lf 7526983236581629083676) (lf 9224434997425697816650) (lf 3825655861)) (node (lf 5436416017) (lf 9150548926545760272430) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 141302814277654) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10404224882845128286218) (lf 3449251) (lf 16778215446) (lf 10404224882845128286218)) (node (lf 8523341855) (lf 6862963501421172195358) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 7822347328837284118582) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 17248911468) (lf 2056315) (lf 2056315))) (node (node (lf 12215189671) (lf 1080976068271767587) (lf 1099005860212703258) (lf 12215189671)) (node (lf 14362935495) (lf 9371756729744811786280) (lf 14362935495) (lf 14362935495)) (node (lf 14966972575) (lf 9372026963314640552008) (lf 14966972575) (lf 14966972575)) (node (lf 2105593) (lf 1157562559697469558) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205152083120300036) (lf 3506479) (lf 738667307118837772) (lf 9740205152083120300036)) (node (lf 16174686383) (lf 7896017195049270280216) (lf 130857722298476) (lf 16174686383)) (node (lf 130306960629901) (lf 9298140892434703007788) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930401964) (lf 1157554855733985288) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82209907429036952849055752) (lf 3490135) (lf 9002893891570336563214) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 7527046286976412385308) (lf 12416524441) (lf 12416524441)) (node (lf 22683533398) (lf 7600878312461798129716) (lf 22683533398) (lf 22683533398)) (node (lf 1135043461982863540) (lf 141303619682330) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 52228882915351) (lf 3506557) (lf 1071965570347876374) (lf 52228882915351)) (node (lf 499761) (lf 8043600158137004769310) (lf 499761) (lf 499761)) (node (lf 67626072629275) (lf 9372026953419035902006) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501134010) (lf 135250735710258) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 128104447402121) (lf 7895891089861657165840) (lf 909817289648783396) (lf 128104447402121)) (node (lf 119310502125765) (lf 7822338313941447966760) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 9372062994310682837068) (lf 1827025) (lf 1827025)) (node (lf 3482023) (lf 74768535699464) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033287691) (lf 3506491) (lf 111060070252556) (lf 5033287691)) (node (lf 11363464596172608782372) (lf 7822320290746845429784) (lf 1107994367903711282) (lf 11363464596172608782372)) (node (lf 52232104501263) (lf 7600878309163263246382) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773485263) (lf 1157559254048997388) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295474329) (lf 3260771) (lf 111055640674326) (lf 14295474329)) (node (lf 16778756283) (lf 7379535384781250838556) (lf 16778756283) (lf 16778756283)) (node (lf 1761367) (lf 7896125296833490157620) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 11140382753) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270361) (lf 927820693310300176) (lf 11006148634) (lf 270361)) (node (lf 1515697) (lf 7896125284738862252062) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 8855364999165921312826) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 1157554859894734918) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97318390243469) (lf 9371720687753653223440) (lf 129753513033766) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 9372062974519473537064) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 9372062995410194464846) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 1098953083653931016) (lf 3408145) (lf 3408145)))) (node (node (node (lf 94568470151309) (lf 3211591) (lf 1044913185855029262) (lf 94568470151309)) (node (lf 65424633258023) (lf 8043744270026546003992) (lf 8781695121958818873412) (lf 65424633258023)) (node (lf 131405532717199) (lf 9150485876150976970798) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279994892218925104) (lf 1107974028549603342) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10330573028833030774806) (lf 3441009) (lf 91262820859926) (lf 10330573028833030774806)) (node (lf 12685058221) (lf 8043708243428550230044) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568621101254) (lf 9298140896832749518900) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440295513) (lf 1318962) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10773132750418740527108) (lf 1080958476085461027) (lf 16375513114) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 9372080983420424912926) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604059) (lf 9298276008120105762874) (lf 8523604059) (lf 8523604059)) (node (lf 140204578889967) (lf 1157559260223012968) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 34637770711055) (lf 7896161305839299887120) (lf 15570108466) (lf 34637770711055)) (node (lf 128657491853515) (lf 8043600165833586163756) (lf 128657491853515) (lf 128657491853515)) (node (lf 136355079848104) (lf 9372062999808240975958) (lf 136355079848104) (lf 136355079848104)) (node (lf 3277083) (lf 882780298319118344) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 4630585349) (lf 3326247) (lf 7453124193896525578252) (lf 4630585349)) (node (lf 3288719401) (lf 6715371531134182948888) (lf 137452242026566) (lf 3288719401)) (node (lf 121509793849541) (lf 7896134299634698403884) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873101) (lf 725156514947497992) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113811198828687) (lf 3162451) (lf 135249460641806) (lf 113811198828687)) (node (lf 3825639449) (lf 8043492070646436053020) (lf 9224471044914414518380) (lf 3825639449)) (node (lf 16174948559) (lf 9150566940944269787182) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 134151224066070) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1286173) (lf 3187075) (lf 127550328553494) (lf 1286173)) (node (lf 12819292335) (lf 6715398556030482104350) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 9298086854736732602422) (lf 16711884953) (lf 16711884953)) (node (lf 69827243499579) (lf 17248977012) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727112241189) (lf 1135020364117164067) (lf 91270471270436) (lf 57727112241189)) (node (lf 57729259987013) (lf 7527109343968265453608) (lf 57729259987013) (lf 57729259987013)) (node (lf 778321) (lf 9371873843126332932172) (lf 778321) (lf 778321)) (node (lf 3195139) (lf 76974940848136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261177481) (lf 3277107) (lf 1044912086343434252) (lf 110512261177481)) (node (lf 11879653521) (lf 7379517368183718068248) (lf 134156391448686) (lf 11879653521)) (node (lf 8707854109071898132620) (lf 9372080991117006307372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 1157559253780561928) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6493974569610265067656) (lf 3539291) (lf 8781541969884674048014) (lf 6493974569610265067656)) (node (lf 33539064487963) (lf 6715398554930970476572) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241820741) (lf 7379535397975390371892) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 11007172644) (lf 2023543) (lf 2023543))) (node (node (lf 34636696838159) (lf 3408255) (lf 1071967769371164694) (lf 34636696838159)) (node (lf 401441) (lf 9371765731446508404766) (lf 401441) (lf 401441)) (node (lf 1126021967399051466) (lf 7527172404258653405242) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9372076526007534436538) (lf 1157536168062566468) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8560118009301034123428) (lf 6641530507245635469328) (lf 1125990074983792676) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 8043708250025619996712) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810641) (lf 9150539936938691559502) (lf 1810641) (lf 1810641)) (node (lf 3178761) (lf 1044909887320145928) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42332338626565) (lf 3440961) (lf 134149814779916) (lf 42332338626565)) (node (lf 12416622757) (lf 9371846792941266337816) (lf 1107996566926999602) (lf 12416622757)) (node (lf 100948774286038799349235726) (lf 9150404811357684154414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374734) (lf 9529729038) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 30238650343447) (lf 3211625) (lf 134148203429910) (lf 30238650343447)) (node (lf 4094124077) (lf 7896044218846057807900) (lf 4094124077) (lf 4094124077)) (node (lf 7986667591) (lf 7896134304032744914996) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421687) (lf 1157532867514368038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1319065) (lf 900803493189935128) (lf 1125990074983677978) (lf 1319065)) (node (lf 2105521) (lf 7896161313535881281566) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 8043735281518988918842) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345131196) (lf 1107994370789785670) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130304812884133) (lf 9371765723749927010320) (lf 137450094542886) (lf 130304812884133)) (node (lf 50033081278475) (lf 7600842279266732589100) (lf 50033081278475) (lf 50033081278475)) (node (lf 66527500509225) (lf 9371909876321398472788) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522833) (lf 91268592222216) (lf 3522833) (lf 3522833)))) (node (node (node (lf 918828892453732493) (lf 3342663) (lf 1107963581577740302) (lf 918828892453732493)) (node (lf 93696104730989123407855654) (lf 9298140881439586730008) (lf 8781560015069509140550) (lf 93696104730989123407855654)) (node (lf 8781650092566125297862) (lf 7822347324439237607470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107210014928) (lf 90170758299670) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563877001) (lf 3539313) (lf 1098969576328445974) (lf 14563877001)) (node (lf 16980091053) (lf 8043744272225569259548) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 9372080995515052818484) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 13154656324) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11544101029) (lf 927837185984806947) (lf 108856349179930) (lf 11544101029)) (node (lf 14228717765) (lf 7895981175048344272936) (lf 14228717765) (lf 14228717765)) (node (lf 6376054815) (lf 9150503904843137646664) (lf 6376054815) (lf 6376054815)) (node (lf 140204310257855) (lf 1157562558757945448) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11142328850567662002214) (lf 9372062961325334003728) (lf 16509747250) (lf 11142328850567662002214)) (node (lf 59928551710789) (lf 7896044227642150830124) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 9298276025712291807322) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 7453367386077380771848) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1122313) (lf 3522857) (lf 76967558955020) (lf 1122313)) (node (lf 3288702993) (lf 7895981166252251250712) (lf 134153975529546) (lf 3288702993)) (node (lf 121509793849485) (lf 7896161321232462676012) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307900154029) (lf 9127075848) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927837191354318991) (lf 3293523) (lf 909805195020877838) (lf 927837191354318991)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 14027432081) (lf 9298239972726016966702) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 141304022384662) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736280076) (lf 3277179) (lf 137447141163030) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 6715425577628246376478) (lf 17114325167) (lf 17114325167)) (node (lf 6376087627) (lf 9371900852629469298742) (lf 6376087627) (lf 6376087627)) (node (lf 1702429936633724986) (lf 17249026170) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 89462576903014139050622984) (lf 1080981565829988387) (lf 108862657576996) (lf 89462576903014139050622984)) (node (lf 57729259986953) (lf 9371783751342576058408) (lf 57729259986953) (lf 57729259986953)) (node (lf 729169) (lf 9371900864724097204300) (lf 729169) (lf 729169)) (node (lf 3260675) (lf 78074452492296) (lf 3260675) (lf 3260675)))) (node (node (node (lf 109962438246537) (lf 3424565) (lf 90169349013516) (lf 109962438246537)) (node (lf 1378131176279400482) (lf 8043600154838469885976) (lf 137455329034356) (lf 1378131176279400482)) (node (lf 44535523139655) (lf 7896017207143898185774) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648379043718479918) (lf 738678858970333196) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252833928) (lf 3440993) (lf 8781695092272004923406) (lf 7674638256168252833928)) (node (lf 67623924949019) (lf 6862999529118679597084) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704738771141) (lf 8043618184630142189620) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 90168610930724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 104464343359630) (lf 3539327) (lf 1071986461069115414) (lf 104464343359630)) (node (lf 1564857) (lf 7822257243650597011486) (lf 1564857) (lf 1564857)) (node (lf 137453719216330) (lf 9371846811632964010042) (lf 137453719216330) (lf 137453719216330)) (node (lf 68727732084797) (lf 1157559257807093828) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8560118009301034107016) (lf 6420178585559972954128) (lf 9076707901557701165092) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 7896161319033439420456) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105561) (lf 9150548944137946316878) (lf 2105561) (lf 2105561)) (node (lf 3293449) (lf 1125974681820774408) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42333143932933) (lf 3547567) (lf 8560199054298754662412) (lf 42333143932933)) (node (lf 16443154597) (lf 7822347312344609701912) (lf 7453376426261984362564) (lf 16443154597)) (node (lf 114912858300559) (lf 7822257252446690033710) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696787118) (lf 141296774037518) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1252030385236410391) (lf 3178861) (lf 11006148630) (lf 1252030385236410391)) (node (lf 4094074909) (lf 9297996768450533867548) (lf 4094074909) (lf 4094074909)) (node (lf 65426780905495) (lf 7896161325630509187124) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371822262) (lf 1157554857747251238) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 417827) (lf 900806791724818462) (lf 1125991174495322138) (lf 417827)) (node (lf 46734412161093) (lf 9298122870339612098590) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 9298122885732774887482) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 1157554860163170378) (lf 2089087) (lf 2089087))) (node (node (lf 1062952877965025444) (lf 9371783738148436525072) (lf 9002902911963730853926) (lf 1062952877965025444)) (node (lf 1486237360156401674) (lf 7600869300864496861228) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1621361843598065704) (lf 9372026969911710318676) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326231) (lf 108860778528776) (lf 3326231) (lf 3326231)))) (node (node (node (lf 43433863553039) (lf 3539273) (lf 738668407570071566) (lf 43433863553039)) (node (lf 135802505322663) (lf 9372080980121890029592) (lf 9076843028238220197958) (lf 135802505322663)) (node (lf 5436465229) (lf 9298086850338686091310) (lf 5436465229) (lf 5436465229)) (node (lf 9445818463007429755056) (lf 1318934) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50029859676187) (lf 3162487) (lf 13153894422) (lf 50029859676187)) (node (lf 4228341807) (lf 9298140883638609985564) (lf 4228341807) (lf 4228341807)) (node (lf 5973385241) (lf 9297996782744185028662) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554777) (lf 13288874054) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30239724216359) (lf 900819985864507427) (lf 909834881834975258) (lf 30239724216359)) (node (lf 1468220762757857351) (lf 7600842277067709333544) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 9150512912042392404040) (lf 14967070935) (lf 14967070935)) (node (lf 9445881518900173848766) (lf 1126029660020228204) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 131403519221927) (lf 6862891440528599253016) (lf 127556503011396) (lf 131403519221927)) (node (lf 59928551710733) (lf 9371783753541599313964) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 9372081028500401651824) (lf 16846250187) (lf 16846250187)) (node (lf 3359007) (lf 9076689871766028861448) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 22541666230281) (lf 3522861) (lf 1044912086343401484) (lf 22541666230281)) (node (lf 7583703057) (lf 6862999526919656341528) (lf 130857453863016) (lf 7583703057)) (node (lf 130306155323533) (lf 8043744281021662281772) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 1157533965012746248) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 3539285) (lf 7305793436785970806798) (lf 26939175854089)) (node (lf 16711622839) (lf 7600815248872875294748) (lf 16711622839) (lf 16711622839)) (node (lf 6107619413) (lf 9372080992216517935150) (lf 6107619413) (lf 6107619413)) (node (lf 139104933028021) (lf 141300800765978) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 990895282853224588) (lf 3391869) (lf 1107993268392067094) (lf 990895282853224588)) (node (lf 516145) (lf 9371756724247253647390) (lf 516145) (lf 516145)) (node (lf 67626341195803) (lf 9298122883533751631926) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067229371) (lf 141302814277682) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 101716168335525) (lf 1144050653250650147) (lf 134151425392676) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 7896107275837910876200) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 663585) (lf 9371927886321861476428) (lf 663585) (lf 663585)) (node (lf 3326211) (lf 7453124191697502322696) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006739467) (lf 3506487) (lf 9224119711366920847372) (lf 1006739467)) (node (lf 31339638579237) (lf 9371765728147973521432) (lf 1071964470836232242) (lf 31339638579237)) (node (lf 43435743043599) (lf 9297969756748374245422) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090799) (lf 1157554856002420748) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1482909) (lf 3539297) (lf 9076870019049658892302) (lf 1482909)) (node (lf 12752224443) (lf 6863008536317934354460) (lf 12752224443) (lf 12752224443)) (node (lf 14832804037) (lf 9298059832039456702516) (lf 14832804037) (lf 14832804037)) (node (lf 1684415537855774774) (lf 1157554857613033508) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 999903581619609742) (lf 774698303698001936) (lf 1099009158747635734) (lf 999903581619609742)) (node (lf 1548473) (lf 9150422816960100646942) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 8855355991966666555450) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 1157562556342026308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 59926403915789) (lf 7895918111459421437968) (lf 107763280150566) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 9371909852132142661672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9445732885817342951584) (lf 9371927887421373104206) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162383) (lf 891787497707880456) (lf 3162383) (lf 3162383)))) (node (node (node (lf 95118293082253) (lf 3260741) (lf 78068681195534) (lf 95118293082253)) (node (lf 31339772698647) (lf 7896161310237346398232) (lf 8781560013969997512772) (lf 31339772698647)) (node (lf 131405532717255) (lf 9297996778346138517550) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 1071945231530573838) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1252047979033116695) (lf 3244399) (lf 1098968476816801814) (lf 1252047979033116695)) (node (lf 8389107741) (lf 7600977378459460927516) (lf 8389107741) (lf 8389107741)) (node (lf 1108007568621101254) (lf 8043744285419708792884) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2039929) (lf 1157560355305472038) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 900812289282998307) (lf 13556596762) (lf 88253503491431971867082756)) (node (lf 11953868503918762827780) (lf 9298140884738121613342) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14832738461) (lf 9298140900131284402234) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634747966) (lf 1157562556744679498) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8707709976289488437388) (lf 8043699229632225706000) (lf 9224281855247157641254) (lf 8707709976289488437388)) (node (lf 129207314800843) (lf 9371756731943835041836) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835670185) (lf 9371927891819419615318) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473689) (lf 130851011411976) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9961448981879765196810) (lf 3260747) (lf 9529868302) (lf 9961448981879765196810)) (node (lf 135252279746726) (lf 6641539521041959993372) (lf 8707908148962381332554) (lf 135252279746726)) (node (lf 5436448841) (lf 8855392014166615818286) (lf 5436448841) (lf 5436448841)) (node (lf 137455464251635) (lf 141300398063638) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 32437673615371) (lf 3309943) (lf 15838576662) (lf 32437673615371)) (node (lf 4228309023) (lf 9372080982320913285148) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 9298059833138968330294) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360888) (lf 15570108449) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1324087980348203042) (lf 927851479636181027) (lf 1098987168514752538) (lf 1324087980348203042)) (node (lf 179226167328839) (lf 9371729708147047514152) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038159) (lf 9298122893429356281928) (lf 14967038159) (lf 14967038159)) (node (lf 1056889) (lf 1108019656671526945) (lf 1056889) (lf 1056889))) (node (node (lf 855780697969049742) (lf 6641539518842936737816) (lf 135253084520516) (lf 855780697969049742)) (node (lf 59928551661581) (lf 8043681230626878980140) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 2105377) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195173) (lf 9076842994153359736840) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 141839281766404) (lf 3227943) (lf 6051171644292049518604) (lf 141839281766404)) (node (lf 1071961176664227982) (lf 8043492068447412797464) (lf 130855172161606) (lf 1071961176664227982)) (node (lf 114912724082885) (lf 9298077842039919706156) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 141303619682337) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 96217938927759) (lf 3490125) (lf 129751902421006) (lf 96217938927759)) (node (lf 3825655833) (lf 7600770212876601507868) (lf 9003083075740035301450) (lf 3825655833)) (node (lf 7583965201) (lf 9298122879135705120814) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 129753177489430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10404368998033204142090) (lf 3473785) (lf 107756703334422) (lf 10404368998033204142090)) (node (lf 12819325111) (lf 7895981169550786134046) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 7896134305132256542774) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979483) (lf 15973228654) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12215238823) (lf 1144026463994478627) (lf 1126027458379579418) (lf 12215238823)) (node (lf 14362984647) (lf 6863008542915004121128) (lf 14362984647) (lf 14362984647)) (node (lf 17114587295) (lf 9372062992111659581512) (lf 17114587295) (lf 17114587295)) (node (lf 2105585) (lf 5239505895649074839560) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740205152083657170948) (lf 3522863) (lf 747674506507796492) (lf 9740205152083657170948)) (node (lf 11879686313) (lf 8043591147639215128600) (lf 134156257230956) (lf 11879686313)) (node (lf 8707854109071898132676) (lf 9371927868729675431980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399170220) (lf 1071945231127920648) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 79724190736521) (lf 3359067) (lf 9076680867865308987406) (lf 79724190736521)) (node (lf 16711622825) (lf 8043555121041219354652) (lf 16711622825) (lf 16711622825)) (node (lf 1744981) (lf 7896026217641687826484) (lf 1744981) (lf 1744981)) (node (lf 1117027414004367540) (lf 141304022384666) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 34636696870927) (lf 3539325) (lf 1098987168514752534) (lf 34636696870927)) (node (lf 499745) (lf 8855256897381701435422) (lf 499745) (lf 499745)) (node (lf 104576584825608357357895706) (lf 9298276005921082507318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034555501002938) (lf 141303753916466) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 101716168319113) (lf 5829873768000938803216) (lf 1071946878650040356) (lf 101716168319113)) (node (lf 128106595147973) (lf 7896125290236420390952) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105567) (lf 9372081008709192351820) (lf 2105567) (lf 2105567)) (node (lf 3514795) (lf 9126985736) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033385995) (lf 3350935) (lf 127552744914956) (lf 5033385995)) (node (lf 11363716799950966136882) (lf 7896107267041817853976) (lf 1044946171204288562) (lf 11363716799950966136882)) (node (lf 61028197523471) (lf 7822239238048180518958) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 1107974028415385612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295670937) (lf 3309923) (lf 127550328356886) (lf 14295670937)) (node (lf 16778772667) (lf 7527109337371195686940) (lf 16778772667) (lf 16778772667)) (node (lf 5973401671) (lf 8043699249423435006004) (lf 5973401671) (lf 5973401671)) (node (lf 140204444672183) (lf 11141390374) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270353) (lf 1080943082922598416) (lf 909817289648668698) (lf 270353)) (node (lf 1515681) (lf 8043699237328807100446) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 9298086856935755857978) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792886373586534460) (lf 1157555959406379078) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 130304007577765) (lf 8043591143241168617488) (lf 130853024677926) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 9372080988917983051816) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 9372081009808703979598) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 1125974681820807176) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112160656195725) (lf 3227975) (lf 1062927584632946702) (lf 112160656195725)) (node (lf 65424633258007) (lf 8855401009271242670104) (lf 9076843027138708570180) (lf 65424633258007)) (node (lf 131406606491847) (lf 9298059828740921819182) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192107241) (lf 1157560353694859278) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107210760) (lf 3457393) (lf 891803990382395414) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9371873816738053865500) (lf 12685058205) (lf 12685058205)) (node (lf 135254830145734) (lf 9371927873127721943092) (lf 135254830145734) (lf 135254830145734)) (node (lf 66528440295481) (lf 1056818) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99517413531813) (lf 1135001672419213347) (lf 16509747226) (lf 99517413531813)) (node (lf 116561924391109) (lf 6862963506918730334248) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376087583) (lf 9372062984415078187066) (lf 6376087583) (lf 6376087583)) (node (lf 140204578693311) (lf 1108013062487457896) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 61026049777679) (lf 9371900831738748370960) (lf 15838576690) (lf 61026049777679)) (node (lf 128657491869899) (lf 9371765739143089799212) (lf 128657491869899) (lf 128657491869899)) (node (lf 1117024664621220008) (lf 9372081014206750490710) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3293467) (lf 891787497708077064) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 2483134469) (lf 3424553) (lf 8559928838321111941132) (lf 2483134469)) (node (lf 3288719377) (lf 7895963151853741735960) (lf 127556905664586) (lf 3288719377)) (node (lf 130305886871749) (lf 8043708252224643252268) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 1157502079175065608) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95668115996815) (lf 3195219) (lf 137448483930126) (lf 95668115996815)) (node (lf 8120639541) (lf 8855148809891132719132) (lf 8120639541) (lf 8120639541)) (node (lf 14027448465) (lf 9298140893534214635566) (lf 14027448465) (lf 14027448465)) (node (lf 1675407238955171892) (lf 141303619682326) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 33537051025421) (lf 3195259) (lf 129749620244502) (lf 33537051025421)) (node (lf 12819292319) (lf 6862972508620426952734) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 9371873831031705026614) (lf 1794139) (lf 1794139)) (node (lf 1702429936701104218) (lf 17248993398) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 57727112241161) (lf 1144027563506122787) (lf 8560036937906308562980) (lf 57727112241161)) (node (lf 40136939708425) (lf 7600896320263237877800) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 7896161338824648720460) (lf 761945) (lf 761945)) (node (lf 3219847) (lf 630578717978099720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261243017) (lf 3309875) (lf 1098955282677186572) (lf 110512261243017)) (node (lf 16174686377) (lf 7600878297068635340824) (lf 135255903092846) (lf 16174686377)) (node (lf 8707854107422429315212) (lf 6862999539014284247086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 1107974028146950152) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674566190327676371080) (lf 3318163) (lf 9076689875064563744782) (lf 7674566190327676371080)) (node (lf 67624059232307) (lf 6862972507520915324956) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852499029) (lf 7527109350565335220276) (lf 7852499029) (lf 7852499029)) (node (lf 69827109511255) (lf 17248321572) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52231030431767) (lf 3441023) (lf 1098989367538040854) (lf 52231030431767)) (node (lf 1056817) (lf 7379535385880762466334) (lf 1056817) (lf 1056817)) (node (lf 122060556427466) (lf 7896107285733515526202) (lf 122060556427466) (lf 122060556427466)) (node (lf 2072701) (lf 1157552660737228868) (lf 2072701) (lf 2072701))) (node (node (lf 8560081976655523119240) (lf 6862891436130552741904) (lf 8560199067492894195748) (lf 8560081976655523119240)) (node (lf 119310502125705) (lf 8855364989270316662824) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 9371900865823608832078) (lf 2105565) (lf 2105565)) (node (lf 3211529) (lf 1062924286098063368) (lf 3211529) (lf 3211529)))) (node (node (node (lf 24740957921293) (lf 3473729) (lf 135249326424076) (lf 24740957921293)) (node (lf 134702591025317) (lf 8043699234030272217112) (lf 1126010965704917042) (lf 134702591025317)) (node (lf 100949364644900102929432590) (lf 9297978763947629002798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374702) (lf 10805690382) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47830836387863) (lf 3228009) (lf 135247849275414) (lf 47830836387863)) (node (lf 4094124061) (lf 8043618171436002656284) (lf 4094124061) (lf 4094124061)) (node (lf 5839052823) (lf 8043708256622689763380) (lf 5839052823) (lf 5839052823)) (node (lf 135805995245751) (lf 891803996489564198) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1319057) (lf 1080949679992365084) (lf 11140382746) (lf 1319057)) (node (lf 2105505) (lf 8043735266125826129950) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 9298113878533520130106) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345000124) (lf 1157560357452955718) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130303739076749) (lf 7527109330774125920272) (lf 8560172046994641551398) (lf 130303739076749)) (node (lf 1486237360290627659) (lf 9371729710346070769708) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098120) (lf 9298140914424935563348) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3211543) (lf 9224119709167897591816) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171471) (lf 3408201) (lf 738668406630465550) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 9371927857734559154200) (lf 9002920943954426413126) (lf 93696104730989123407855638)) (node (lf 8191291231262545068174) (lf 7896134300734210031662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014896) (lf 141298250317846) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878685320454280) (lf 3178869) (lf 1107976775717404694) (lf 972878685320454280)) (node (lf 16980091037) (lf 9371909845535072895004) (lf 16980091037) (lf 16980091037)) (node (lf 5973401625) (lf 7822257256844736544822) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 13154394180) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12080971941) (lf 1080959575597105187) (lf 127550328553498) (lf 12080971941)) (node (lf 14228750533) (lf 8043555127638289121320) (lf 14228750533) (lf 14228750533)) (node (lf 8523604047) (lf 9298077857433082495048) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106334) (lf 1157559260491448428) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11142328850567662002190) (lf 9372080975723843518480) (lf 16778215474) (lf 11142328850567662002190)) (node (lf 42336231399437) (lf 8043618180232095678508) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 9372063002007264231514) (lf 15906726091) (lf 15906726091)) (node (lf 3440925) (lf 8560172030501967134728) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13745036271621) (lf 3391789) (lf 747674506507763724) (lf 13745036271621)) (node (lf 7583703085) (lf 7895990173451506008088) (lf 135253487173706) (lf 7583703085)) (node (lf 130305886871693) (lf 8043735273822407524396) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 17248092168) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113261375897743) (lf 3342675) (lf 1044913185855258638) (lf 113261375897743)) (node (lf 12416639157) (lf 6346436651858344083484) (lf 12416639157) (lf 12416639157)) (node (lf 16174948553) (lf 9372026949020989390894) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 1318938) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020239958028) (lf 3309947) (lf 891820483057057814) (lf 10478164998020239958028)) (node (lf 17114325151) (lf 6862999530218191224862) (lf 17114325151) (lf 17114325151)) (node (lf 8255168603) (lf 8043744286519220420662) (lf 8255168603) (lf 8255168603)) (node (lf 140204713140467) (lf 141300398063666) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 89464347826477860678582280) (lf 1135026961187029027) (lf 111061680865316) (lf 89464347826477860678582280)) (node (lf 57729796874309) (lf 7527172394363048755240) (lf 57729796874309) (lf 57729796874309)) (node (lf 1056857) (lf 9298122895628379537484) (lf 1056857) (lf 1056857)) (node (lf 3285391) (lf 639585917232857096) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109962438312073) (lf 3506485) (lf 91268860657676) (lf 109962438312073)) (node (lf 1378133375302656034) (lf 8855256894083166552088) (lf 137455463252086) (lf 1378133375302656034)) (node (lf 44535523106831) (lf 8043591159733843034158) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740299874350) (lf 1157516373094875148) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1286297) (lf 3473761) (lf 9076842997451894620174) (lf 1286297)) (node (lf 11584834534455804051482) (lf 7527082315773431414812) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368581) (lf 7527172400960118521908) (lf 14564368581) (lf 14564368581)) (node (lf 1684415537923154006) (lf 141298250432548) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 122056529404046) (lf 684626310546522128) (lf 1099008059235991574) (lf 122056529404046)) (node (lf 1564849) (lf 7896044219945569435678) (lf 1564849) (lf 1564849)) (node (lf 137453853434058) (lf 7600977394952135344186) (lf 137453853434058) (lf 137453853434058)) (node (lf 68727732019293) (lf 1107993268392067105) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1417261) (lf 6862900443329807499280) (lf 9224281854147646013476) (lf 1417261)) (node (lf 128106595131529) (lf 8043735271623384268840) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777825) (lf 9298122896727891165262) (lf 1777825) (lf 1777825)) (node (lf 3326217) (lf 738665108095582216) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217805837) (lf 3178821) (lf 9224416948942327840780) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 7896134288639582126104) (lf 8781541999571487998020) (lf 1098981675520925860)) (node (lf 131405666967751) (lf 8043618181331607306286) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 891801246435426318) (lf 1974385) (lf 1974385))) (node (node (lf 1252047977422454807) (lf 3244397) (lf 90163309215766) (lf 1252047977422454807)) (node (lf 8389107765) (lf 9371783744745506291740) (lf 8389107765) (lf 8389107765)) (node (lf 103367511432038939215052822) (lf 8043735278220454035508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117028513516011702) (lf 1157555957258895398) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1351717) (lf 918821190502735902) (lf 409626) (lf 1351717)) (node (lf 46734143692805) (lf 9371909846634584522782) (lf 46734143692805) (lf 46734143692805)) (node (lf 16980353237) (lf 9371909862027747311674) (lf 16980353237) (lf 16980353237)) (node (lf 69827243729007) (lf 1157555959674814538) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1062946280693858444) (lf 7822320286348798918672) (lf 9076689888258703278118) (lf 1062946280693858444)) (node (lf 1486237360290619402) (lf 7822230229749414133804) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 136905372803273) (lf 9372062998708729348180) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375385) (lf 111059801817096) (lf 3375385) (lf 3375385)))) (node (node (node (lf 25840603750411) (lf 3162443) (lf 91268994875406) (lf 25840603750411)) (node (lf 104465954168998) (lf 6198817663272125448220) (lf 9076861042636729712710) (lf 104465954168998)) (node (lf 5436465225) (lf 9371873826633658515502) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 1056790) (lf 16577896691) (lf 16577896691))) (node (node (lf 32437539397643) (lf 3211639) (lf 13288128534) (lf 32437539397643)) (node (lf 4228341791) (lf 9371927859933582409756) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 7822320307239519846454) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 17248600134) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10846928735012546469922) (lf 1080963973643681827) (lf 1126007667169984538) (lf 10846928735012546469922)) (node (lf 1468220762757857351) (lf 8043564134837543878696) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 9371873840927309676616) (lf 14967070927) (lf 14967070927)) (node (lf 2105473) (lf 1157559260625666158) (lf 2105473) (lf 2105473))) (node (node (lf 105015105872015) (lf 7895909108658213191704) (lf 129755526299716) (lf 105015105872015)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 1126030764565946570) (lf 9372081032898448162936) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3490079) (lf 8560199052099731406856) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 40133852274697) (lf 3359023) (lf 1062926485121318924) (lf 40133852274697)) (node (lf 11879702701) (lf 7379508360984463310872) (lf 134155988795496) (lf 11879702701)) (node (lf 130306960629957) (lf 9298122878036193493036) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399416012) (lf 1157536164036034568) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 26939175837705) (lf 3359063) (lf 7453367389375915655182) (lf 26939175837705)) (node (lf 12416622761) (lf 8043537106642709839900) (lf 12416622761) (lf 12416622761)) (node (lf 185823505596500) (lf 6863008549512073887796) (lf 185823505596500) (lf 185823505596500)) (node (lf 136905641074869) (lf 141303082745882) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 3416479) (lf 909835981346619414) (lf 1302559)) (node (lf 516129) (lf 6863008537417445982238) (lf 516129) (lf 516129)) (node (lf 8255135819) (lf 9371909859828724056118) (lf 8255135819) (lf 8255135819)) (node (lf 139105067163835) (lf 141303082745906) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 92919941079177) (lf 1144052852273938467) (lf 135250937036836) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 8043681228427855724584) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 9298239989218691383372) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3350935) (lf 8559928836122088685576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3522871) (lf 9395650572) (lf 1812045835)) (node (lf 64325255864371) (lf 7896044216647034552344) (lf 1107993268392067122) (lf 64325255864371)) (node (lf 61029271330891) (lf 9371756733043346669614) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203907735759) (lf 1071945231396356108) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1745053) (lf 3162467) (lf 90162369609750) (lf 1745053)) (node (lf 137451705696443) (lf 7896026204447548293148) (lf 137451705696443) (lf 137451705696443)) (node (lf 16443482325) (lf 9371846808334429126708) (lf 16443482325) (lf 16443482325)) (node (lf 140204444672243) (lf 1098968479837356068) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1318945) (lf 783705503086960656) (lf 1108016358136594454) (lf 1318945)) (node (lf 1548465) (lf 9297996769550045495326) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 9298077849736501100602) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419804) (lf 1157536168196784198) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11068316686594672459788) (lf 8043492064049366286352) (lf 108862791794726) (lf 11068316686594672459788)) (node (lf 7969930299079227113608) (lf 9298140890235679752232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2900002) (lf 9150666037728258162766) (lf 2900002) (lf 2900002)) (node (lf 3211535) (lf 909801896485797896) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112710479126669) (lf 3293509) (lf 882783596853772302) (lf 112710479126669)) (node (lf 65424767508503) (lf 8043735262827291246616) (lf 9002920942854914785348) (lf 65424767508503)) (node (lf 113813078204559) (lf 9371783754641110941742) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184944) (lf 1157555955648282638) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1253401) (lf 3285391) (lf 1107975676205760534) (lf 1253401)) (node (lf 12685107373) (lf 7822338307344378200092) (lf 12685107373) (lf 12685107373)) (node (lf 122060287959238) (lf 9298122882434240004148) (lf 122060287959238) (lf 122060287959238)) (node (lf 66528440393833) (lf 1125991177113255974) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10773132750418941878306) (lf 927833887449874467) (lf 15570108442) (lf 10773132750418941878306)) (node (lf 1459208065542299652) (lf 9371927861033094037534) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16980353181) (lf 9371927876426256826426) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634616894) (lf 1157554862176436328) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1433647) (lf 9371864802941729341456) (lf 13153894450) (lf 1433647)) (node (lf 1053962173398221003) (lf 6863008545114027376684) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136355549880520) (lf 9150666042126304673878) (lf 136355549880520) (lf 136355549880520)) (node (lf 3490073) (lf 134149546344456) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9961593097067841052682) (lf 3293515) (lf 107761669537806) (lf 9961593097067841052682)) (node (lf 1107989974287311014) (lf 6715326497336932417564) (lf 8781695125257353756746) (lf 1107989974287311014)) (node (lf 7583965261) (lf 9150539919346505515054) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 141300532297750) (lf 2007157) (lf 2007157))) (node (node (lf 50029859659787) (lf 3375481) (lf 15972810774) (lf 50029859659787)) (node (lf 8523341879) (lf 6862945487022662680606) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 9371846809433940754486) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 15570575464) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100617059377319) (lf 1080973869248479267) (lf 1107994367903711258) (lf 100617059377319)) (node (lf 118211393167559) (lf 7379508369780556333096) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 9371909869724328706120) (lf 17114587351) (lf 17114587351)) (node (lf 1056881) (lf 1157560360539963508) (lf 1056881) (lf 1056881))) (node (node (lf 1071961176731410598) (lf 6862900447727854010392) (lf 137452107808836) (lf 1071961176731410598)) (node (lf 59929625468941) (lf 7600977387255553949740) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722466349) (lf 141300532297761) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309861) (lf 9224416946743304585224) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p40088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1469485c719fe17245c585c50b6a16bc2d3834d0692103c1b286a30d56345433b867902ce14b40da8d23075213749f2c49d1a3d4f767b6851f1ea5070e2fc87810f0a34a43c18d2b0eee4f740ab81c3195605c434182d7051e18541258d03106a151c3d189210e8d070e9ee93e3038617bc3c087851a521e1c69287831a5616e478686811a2a4f949d0862702ce2e2c2f093e78b923c029f2c7810f0a34a43c38d2519fe177c2e38f00a7c717049f0c7850f06095435253dd8b821e043c28d290f0634ac9ee8cab0d4a4f7e3418f0ca7bb17043c2878306920d0c06086a304ad4f6e07d8ea78e163a9a9ecc7810f0a34a43c18d2b0d021a0c68a93d7818232aa40ccd0f0ae22cb20e1c0490bf21e043c28d290f0e34943c18d2b02ae073c5f38171042e0b6c0e188190f4a1fc478686811a2a031c0648a3d158605149eac54b022d4f4e009835f27a316fc42b93cf921a22fa9e6c5af069e0d0c08e53cb9d1e1e042da85a71e96137c2678d1ea793398c3c085b9069e0d3471680b3013627329e3c04507a54f163c387830bd6187a970c4a51127001c44988df0f291eb648687ac901b2034970837aa7871e042c185bca783176438153bf844e059c0d54aa9a77e0b441668aa8a77f2a8c16d8ad4a77b1df427685610b3d4eee276877d05120bec35983310dde4ee69c3884ca74f12449d353b7a70a045a9dac33b0b4e04ea9c0c59f270212ca9d8c59f27621d7a9d9c59f26764ec69b988b0a74b052c2a993a4a75f20cc12553ada6f24cf2494c9291256246a170c14b05c20c1c1a853ab8cf2170a9d4c21f03b14e9e1b283bea74b15dc2de53a3891615dc9ce93910b7a0f64282836e8ceb1e1c24b8674a7430d942aa8428a73f1e1c33a539d8a9a153c1b7539b87b211ba9ccc84b06614e5e32c8634a723122c9c885bca6f34de4198539582ce06d29c9c6770da904de0a48136a7230e94237538f8cf61b4a9c6c7a911794e2e0bf8276a71318a410153878f46240a9c2c59f0fda247c45941bf866206fc4258817923e205a122c2f304894e0e0a5855d00c604729c0c8b326ff247c44c48b98f4e22e42cf537d8b4611ba443c8bb110d4dee14286b506624cec9bcc84926e724ac49447cf92221f3a122c2cb050a08cc198937304894dde48f8832a6eb0cc49b9c833123e212a9b8c5090e014dbe08588910fc723e43f1536d856a477a9b5c4f309654da62608256a6cf177438153658bda188a9b1c22705ca059c0e953618bea109a9afc14d269a16d41a8535d822e092c3f7935b920a20d29acc67b0b854d5e0b382e504ad04d60a48134a6ab17b42e153539dd23b941a84ec79d8e3b241a85351849a4d3e0ce816ea5634ac43e740ef829a142c077534d829a03ba402d2b110094d2e43d8890a693000408587130fce4d1e4578916a68b4d04433534385ba4ce2403c807268323e43e047638ef215ac3b148419256210299fc7650db54cf63bc856f0ec54cee3bc8762a6731dec2a58331022e212c99bc91f0fd94cd63bf866326670cc447388e9109d4cc63bd877f0c094cbe448932d91f2244a995c3a70701227e495889e911324ac4445329912a1a3c3cd88f291ab243446a532784aa05c2992d2f502f1230646085bea64720243e8c8df0fa14c863c387830f02371c3168dc0a63f079c729531d8b5e169c298531b8b720d3c1a68061016121ae457886aa5874b0c1eb47918f22001a6efc7870f0a377a98cc0070f331e6c3cc531790f20de23cfc79f10194c56406837d25c31e7c436478f8f1e21941be47bf92221efa0bec15325c205f2989c1530f0e1e142ef85e1071206241bc8179262321ac457880aa61f13341be4ddf8b9617346ef530d8f0e1e04326530b899a4c261be9307894a4c1643292b19222223a43dc8f910f51e5e3c1878106860cec9588797057a1ca2981c3632603215c3c587898f12001a96cc15325b120063cf88008f2f1e5c77452f38f0e1e0c97952ff88220dba97ed2ab11194a9600392a502c93426318862d1a114ba60a992e8a5f71a0c340823725f34bac25152f7915e2252462c8c50b7d4bc634392e78b7e128c462c8c51a4f237c4494797a5e219e433d8796905b0e9c2ef47979e1a4b9c0b9833b069209e40a9850f105a1e5c96b482d8f0a1e0c4168893046a349c25152f58b7e201448888c0a5e7103c30f52f1a5624bbe3c1878106860cec15e8724a5db129411c92eb912a22bc41752e983ce05f2973c26525b54b960c6817aa5c7054c13292c98b7e4b2411c4d8b887619646c54d278d0a1a1c69352e1900a1e3c4158238a5bf4a6441552dd846a20ac3c7880502f54b6e1318e90a5b3099411c52d7918a16fa96ac82925a724343fd52d1a59a4b3e96485bea59b090c11b529ba53621ea965c5bf046e4b2646292c791be20b2962c3d52587001c43d92c191f21e4295fc0a701254af635a8c9aa5771acc6e252b9a5660f5a95bc8af10fd4ad61ea92b38f2621ea958c7830f0217042fa92a70e4e4abe2d785a70a5d21e69508878a55b21dc955c90d10ad4aa61b28426a54f0d0c19d82bca54b1fec4868788a5472304950c91110c91e4e3c9929f918616fa618c7850f0630c4639868318e94a762ff86011bd14a6e47c88c2a5332444402529782a63b2294acf01031a3aba949c15302f94a460aa8234a51f16e42da837f0779) (ReplayFast.packedGroup 6 0x70c3c087851a521e1c69287831a5616e42da85af0bfa50245f393ef139a134c21883c70092018c2e28ac311ea3454731865f251f1a0c9eb4e638f021e1469484fb017628f232fc7830f0234ac16e854b0f0e3494243821d028e1e146948777069e197a47ac7830f0234ac16e854b0f0e3494243821d028e1e146948777069e1a04279865f8de2240448187a10f461fb43e388b5022a02842cf812900de4ed459644d38f021e0c69594090f0a34a43bb835306ca345434084f30a86134c2e286f112021e8444c84b289a71e0c3c08d2b06ca34542a187851a5213cc34087871a4a10fc00a85fd17ce4fbc4e68487028e070c3bb834f069a0d241a181b50366059c0c38cab0d560b5c7b286591eee07ec0ec8e632792018c5618ea5276a4edc0948b2c887f070c3c087851a521e1c69287831a5616e42da834d0692197c2e285c9171610fc71283c7036a17f42fd8be71a06059c1b28cab0d561a0c716443f8f021e1c69287851a52197c2e48b8b0b8a070c3c18d2b0eee50049fe802f005a28f44e6814509f6121c47a8d030a8e17ec9fc8049014a1f143e387c90f961e843d187a50f4e220c3ed88b711d6101420180e70b3e19841a9843f1a1e4a3c68f86d909a63dca9fcc7810f0e34943c18d2b0bf6070c1a683431c7a014c0ec8be691eb1e043c38d250f0a34a432f85c9171600b44e6802f147a4ff4a0081c30b7216bc9fc843106ca502c47a8be7009e4f3456148f58f021e1c69287851a5217245c581c30f060d341a181dd11ea059c355540b8f061e0469587851a52345434081c30f0e34941a683431c7a39142fe86ab17ce059c0ee53f98f021e1c69284870f0a34a427d814500924fc605287c70f461f6c074412f8f061e0469587770b4e0d3c19d854b05ba167c198812f02722cb232fc1c30f021e1c69287831a5616e42d7865f0bfa17ec5f38d0328124fc49fc84310092018403189cd1586051c10e854b05ba0e743e287a10fda045aa04c7810f0a34a42da8349052a4ff4a03d34d14794fc63c087851a52345427987831a561a043c38d250cbe17ec68185fd17ce070c3bb834d06861bc448187a30f8e4fc471193ef1c5a273410e86ab073a07740b385e0a7e31e043c28d291a2a13cc3c18d2b0d021ddc37889070f4a204448187a30f8e1e1c692865f0bf6340c2fe8be7038616e42d7834d068650041ce843103ba0edc0ab8f6503321aac0b38b8a873b012403089cd028e0e7232fc1c30f021e1469487871a4a1e0c69587771c4a3d7c1d883b72802197c47287a312064ff49f88d150d0213cc37853f18f021e1469481c31c4a4ff47af83b1076e1e1c69294010cbe23943d1880f1e623d141c484a727e213b427d8a3d005e2e2c0cc801306f650161b09403a556218a9fec293052a2e2c0178a3ca7e3070c7128f5f07620edc3c087871a4a500432f88e50f46240c3ed8e030f0a34a43c18d2b0eee1bc4377868327fa32ac07393f08cbf070c3c087871a4a1ddc2dc85af0b4e199432f847f08f2121c3148d031a1e273421880a708e5500610d821d171600b44e653fd8d5a070c3c085b50b4e3d7c1d88f4509ca135468f53f983861e043c38d250f0634ac1b28d030bf638941db8f5e873b121c05241c383861e043c28d290f0e1e0c2da85af0b4e187c1ce84ed09e613dc27d8d1f1a2a33fc51e83650986031c352886f8cee1382264c21d0cc90e763c387830386187c26485f90f021e146948d2b0eee16d42d785a727f219fc34086831a2a32ac26180c701920d4c2078365147a2b0c67f81450a960b741ce87a10fda247408987450a5e148c691439d8f021e1c69284830f0a34a414a81450eee16d42d387d910de2404072839d0dde135435684e11a3d4fe626485f90f021e1469487871a4a1e0c69587770b720d3c1a693f91586050c2a582dd27ee1d1c1948293052a24744928b8b147a1e843d388e30fe6199408b8483090e012467f89cd005e02d29fcc7870f06070c30f8621099217e43c087851a5234943bb93f90de2240448189090f421e8c3d3891d11ca1f7c9fe8a3d028a03a400a93ef139a4ffe10e84870cc94ff63c187811a561ddc06280c31a2a32ac2a193fb85ae1d1a9fcc295051e28f40618caaa7ef0b742a586f10e8e4fd648093f3923e24729f8c0c714794fbe2dc834f069a018405a53ed8f0a1e1c2f053eb86b6004c430880102c94fa63ff93cb915e217a9c4c66100de4e2247ac7830f0234ac3c28d291a2a1a043c38d250b8e33fc1d493ca8fc31ea43f044c989921e043c38d250f0a34a42e38cff0b922e2c0e185f90f0634ac3bb83490c42187c9ab8cab0d060b5c47a835306ca345427985430e8e24843d1889b096523d63c087851a521e1c69285c719fe17245c585c50b7216d42d784c3078e00bc0658063279913263c381c30bf21e0c30f83e927d2170c3c087851a521e1c69285c719fe17245c585b90b8a16d41e3802f147a13ec14a802d139a121c10e8147002a19fc3c18d2b0eee16bc1a7834309921a6465582d701d21f643ed87a10f4624743e38747014a152c024811d158513263c087851a5213ec14a87871a4a121c10e81470cfe171c3c18d2b0eee34542a180e90fb21f6c3ef87a10f461e9c44c87c7116a242425980a50b3e1bb4008835f09921af442b890d11e94fa63c387830386187c31087811a4a)) (q (ReplayFast.packedGroup 6 0x1e1c6d08871199633fc6928167117e302457185fd1ede03243408d949a4b086c1a6834303b205b267fc78110e2095466548bf8f0221c466588bf04361e0c6d387871b4216e41a7834d02ce06a460480b5073a277a635c7870f0a2f9e0d085e090e322fc10d87850f0236943c18da70f0e0d2419d823b0d0621c47b786a51e3e19dc2f08f7303422e2e5618ed490e31e043c18da704361e1c6d0834d068621c2561c279139b099404348bf8686086c1a687810f0e36843c18da71ebe21c62fe81d91811205645f85be8b2b16fc94d83d284371e143c08da50f0e36843c18627043616549b185e127ce2eaa2cac7830f021e146d28da7199623d49ef421b8f0e1e043c28da51b42012410d801510e220542ca8ccb051e23d47b28e070b8e17246b88bab005a00bc4ef8a53043a121c27d93f091eb1e1c3c287830d4a170430f459580921e0c3c3821b002a21c42fc87810f0a23d430f85c10bda17bc351859512f3032457148f58f061e1c31381cf10eb0d241a1825690e31e143c08da50f06369c34186811996365406480c715c6294c0a1854b05ba045c27d829501d2197e3f6891f0fb1086e3c287811b4a1e0c6d3821b0d06197c665421b8f061e1c31381cf0f0a1e046d28da1069a0d2440a81b5175617247b2861f0b82086c35248158f061e1c31380490bf21e046d087770b72169c1a6833b0b8a187c9e285ed0bde1654571805d13be051c10e84870cca23ac3d387cb014201bc101847118d601d46c645958f021e0c6d387770b5e169c1a1833b0286152c16e8747124a1e9c3f98115058614cc6a080fb1b39086e3c187870c4e17e43c287811b4a369c6d087770526086c2e4881500ba2b8c2a582dd27ee1d1c2ca89230cca20663d288e6902b1e143c08da50f0e36842e4821b052617e43bb89df00ce121c33288e50f46240c37884f30192365232fc7830f021e146d28da70d0203046ca45e9869a0d0c0e9443f869a0d0c0ea439d821a06dc2fe804f00da38f210bc7870f0a178401785de8387387470d838d1c4504be0e78620810f1e043c38d25010e33fc24187851a52171c3c18d2b073a2f9c2fe8777042e199447387a5116e213c47287a30fb620640e18f6f0d0632ac32f8a3d052a051421f84f7019203940978ac2873b1e043c38d250f0a34a40438cff0b8e070c3c18d2b069a0d0c438868319560e7468185fb1ebe07543c3878502ce17a21cec7810f0a34a432f8a3d052a05140438cff09ee1e1c692848311ea205403180611586273410e839d0f8e1f243d187a50fb6213c45b812f01cd205647a87810f0a34a43c18d2b10e21a0c655865f147a0a543c38d25010e33fc2e384f70906070c2dc85af069a0d0c21881dd06a6055c0b383a1171621d410d81990f522052438c7810f0a34a432f8a3d052a20643c38d25010e33fc2e384f70906070c3c18d2b0eee16e42d78f6f0de217ec4838d030f4a21c447a83a112f20d4c21848f58f02197c51e808719fe005400f93ef1399197e21f87810f0e34943c28d29010e33fc2e384f703861e0c6958777069a0d0c70188f5018e03146558ac305ae0a3c378865f120207743d08157275d23d621f87810f0a34a43c188f51a55380e40c843f0f021e1c69287851a52070c3c18d2b17ce17f47b788f58d0623d240cc7870f0a021c2ef881892f301243c087871a4a1e14694808719fe171c27b84830eee0a5437889030f46197c0a287c7158601744e6821d0149197e02487810f0e34943c28d29010e33fc2e384f70f0634ac3bb93f70cbe17ec4e680611a05206633f843f0f021e1c69287851a52021c67f85c709ee070c3c18d2b0b7216bc7af85fd0bf62f9c6818819086201240308063139a2b0c32f8295051e28f447ac0c719552066260843f810e0db43c08d15010e134c2d785b903861e043c18d2b0f0e34940438cff087e340c21880490f0a34a42e38f5f0bfa2f9c0308063139a2b0c47a8295051e28f405c8caa89a71e1c3c285de887f17ec1aa8f30810f070c3c089790f0a34a43c38d250f0634ac2dc85b5087e00542698d030bf6021c68a86811ede0dbc1e38f310bc20034355818904763c7c11a882904aa1e2c75e87fb02c5021e2dc843f002a16d4043928f0789021e9e4835303861e043c38d250f0634ac2698d030bf6380c23f8547087e00543c28d290eee0d341a4833b074e3d7c2e48b8b0366061c9eb8049080a398c44187a10f8a22cc471859f010e273410e93890141021e3c085b9069e0d34059808b010e20629ebc78109a6340c21f80150b720d3c1a680b527f227329e4c43f002a16d42dc83c7251f17143c087871a4a1e0c69584d31a0617ec3c28d29251e4f22269c43f002a1e1c3c285b90b6a134c9eb83650bc20f1a9ebc7810f0e34942698b8b087e00543c18d2b0b6a0d249eb85fd17ce4fbc4e6801d280d4f5e3c187811a561e146948d150d021e1c69284d3171617241f481c31ebe50047b744d3887e00540e187850f0616e42da834d0692134c9ec8f6f27ae17141e381b506ca095435553d789a6070c9ec8f6f07d23d7c9eb9401887e0e240e1878112f21e143c185b50b4e1aac351823b0cee3dcc78f823510521e2c42b93fd1e620e9c7a284dd099a347a9fec00d06bd4f5e26993d927931e043c28d290f0634ac3bb8e63018202fc6558ac3051e4fda269c43f002a) (q (ReplayFast.packedGroup 6 0x24ac3fa53898b6a169c26f4c2b8f0a1e0421a87871be63b5420785430eee16e42d38c2b27124f5c9e4859ea7af3b5420784350f0a1e042d785a727ae14bc6f753d78f0a1e042d3834f0676159c09c8b62a79311e42438dc513da11b4237808b275f17ac32753898a861e143c087770b5e169c45987a1123a1d14382852d1bde4b76291851f1d3930ae3c2878106860b7416d8afb270630aa21ac4a706da0e2476a8423081e0d4c1f485430f0e1e143c18777069a0d0c34084f30966226444d87a10f4622cc4908747064e10d435586a304aa17040e98620886b1ddc7a58f591c8a010421a8f5fa62e0f4a21ac4350872167a76ac4a706de05743c187870c4e25e43c287810b72169c30f93c50bde11b478686810d0e37146758f5f1daa3cac799843b1e593d7e3c3878506924d5c2f04ed58f0a1e042dc85b506a60d541de8d869b1b03a432f811691ef20ac21fc91111ed05760ae87830f0a1e1c35185c10cee187c47a87870f0605743c286a30b82187c35582551b1a25e20aed3c912f23b544f7815d27c210fa75bc2b5259121be0a881551d6d05764bc8d2502ba21bc76a89ef0d3210fc7a2c19f02dd3b562538f1f11ea3a260aa87850f061e0433b86d30daa1a9426282590476128497582348f2b1e5400348f59d123c7c1a4833b04f63dcc133808690df25e43c387831c06021c43785c10cee187c5c585b50b4e138447a8d9c90df380c04389790b6a169c74084e11b3a23d44378b8a9d031e143c086d49c070d2419d8276978f054c96e48f58f0e1e143c08ed490df030447a415d92f21e1c3c287830f0216e42da85af0b4e0d341a4815d077e34a45e38da51b0a361c43788f50c3e17b42f78255036a2e8429685c927ba360a437c5b50b720efc4378d290f0a1e0c1a683491ebe06d412a86a50cee380a6d2c1c307363692701c5a70b6a13743c0886f1afe3d142668f72978f057469485b50b720efc4bc87870f0a1e041a683491c363cac79783951b0a361c43785c91e622e849c488f490df1e1c3c187811b1217ec6c2415d92f21e1c3c2878306920cec43785e10bbe06241c493af27ae05745e386a50cee3ce47018c6b04f227347664e039e62363621f89ee978f25e443787870f0a17842ef8389275e06249eb815d1e622f1c4f7c7870f061e046c68e031be905760aa834d031225e43c287830f0216e41a78e810d4a1a8c731823b04aa129c21f806b016a27bc75e8e3d02ba015c02989b29d0325e42e086770cf23a0478249ef869a0d0c0ee8d8d13dd3a061f685af0b4e0d2419d853104f60f940438f5b04ce3a029ebc9790f0a1e0c2d785a71e3e3c5c1f693d71e363adc12a93e30d4a0f9433c8530a7af05444bc87870f061e0400993d7094e0d8442f879b0ffe058478f85ff0c0237d29ebc7850f0616bc2d386a30b8219e478f83ed1e364f5629883e4a75f06243c387850f06189c47a861f036e08ec12a85c10d46129c9d78eb71e2e05440ae53af82aa3bc4757815d802605749f4836097173c7c7b9834906762e2a5e3c255087d21be4bc93c9178e21ba7afc5b90b6a0f1c3c387850f024ebc7af8df31b0a36862e68bc2978f0d3419d834306924d7a437c5b90b6a0f1c3c287830b4e0d341a48bc7036a0954352886f07092f1e2dc85b5078e1e143c187810bce4ebc2fd8df71b1229d45e385c71b414f263c387850f0623d430f85c101821a8a9d7c5b90b6a0f1c3c287811ebe3cc4712839b26ba361a9c4c25503694da679c83ed1eb54d762e48ba0818b1e143c180c501861aaa96dc0211c454a6e26f86d29dab3b542fd8df3251f1acc6f04ed58f0a1e0c3c08df70d66379a731c7850f061a9406486a29c0717fc61649ef8f061e043c38df50b720d3c1a68343016a07744f78c2d00a617fc71e4d8d8f0e1e046c64da5871e3d022f3c7870f0a179c3c08df314e22f0c6c285cd1b43008c7114d9d9e4e4b6c76e4d8d8bf618046144d718f0a1e0c05f80bd0d5534a63c387850b7216d41df85de9a4b13041b74cff86920d0c9b44b49876e0daa3e6c7870f0a06942f0439d8f521f32096c34d025a1e0410d87831b4e1e1c6d0834303ba0e724bcc12d12f2086c21f497984361e043c18da70f0e36841cecc090bfa3c121bac375027b4a8c2df412d8f0a1e046d287871b4204b45d585c91e021e143c385e1025b0e743c087851b4a1e0c6d3812d0d061a046658d9502ce0324035412d873a01240ab87850f0236943c18da7025a277c09e8ae300d6152c16e816719960a3c438c14326b904f61ce821b0f021e0c6d387871b420174438412d84361e043c18da70f0e36840968167181217f412a8f6e825b1e1c3c08da1090e08740a3839d0092055c3c28da50f06369c3bb8ccb05ae0a3c0968a53049620cc41a87a10f461f1442587ef01420cc409e93d515c504f603787850f061e041a780c5276a1aac5a481271d4904b63c287811b4a13ec14787831b4e0b5c3c38da1090e08740a3839d0092055c3bb85a7069e0cec12588330f421f143ec884b01420394198806f025a04f45a4439d84360d341a181d9073a1e043c38da104361e0c6d38871981217f49938f6e873b1e043c28da50f0e368443885c71ae217245d588bf13be086c3c18da70d061a046658d9502ce30241ce8978917f16e41a7834d005a02d2438c21b0f0a1e046d287831b4e) (ReplayFast.packedGroup 6 0x33a43558af916c2150c34082d71c0e13b475287f301ea1e9c6f58925080314c43828742822b050c07a8567270a0452196c7770b7216bc3f6891d09da1d1c02485f90861086e14a86ed01d2242410bc8bb0fbd030e7788ef7071a3c02010c7870f0a16e42da8021077e177c2da85b900420efc10b80c30f0216bc0e184c31af500863c387850f0216e42da85a7069e0d341a4821b078a0dac1b6840f084602d40108df31b0e27b41968bc503661e6c2648e1d080238a42f5847908de1932200c7850f0216e42d38629080211b46e244c98f0a1e04264479b869a1e143c085b90b6a0f146c3834f016a27b471184c9803e02ec539432d8b964b6a010c5b90b6a086c1e2836d06d6108c20787870f06169c010846f08da17ac3108349069a11e40d9832c88f31e1c3c081fb0c9d0cb61a6834303a603040b740218f0e1e0401082898bd61932010c217043616e42da83c506da0d341a7836b084602d4144840f0f0e1e143c18781069200840da81b3065a13246c289db028e087423c862f18d205fc425843b1e961a0c36f8cbf0f363d3a425c7870f0a1e0c3c08f590d061b7c65f8f5b0f37059c5b186d488f31e043c38d8508f21ddc7bb8f471eae198434186e90872239c65f87a5019222dc56d854b0b3d13263c387810b8e27ac2648395080238a2264c7870f023d2c70e8683003e33a40638a7088030e5421d8e1e865b3d047a9843b1ec50a263c387811aee370c4f185c71c463d9400f868314b6031c66940218b7216d41e2878109063d047118f531ec610ec6bb8bb30042278a10dc7870f0a177c06187870f0a1e0c3c085b90b6a16bc2d3821b1bae4e9c4bc861f278a17b42f7846d0a5a37146f783cb1eba148c74e421b8b8a030c3c387810eee16e42da834f069a0d24144832d0436108c9d380b51baa37344f38487043a199447287a3120613243cd829508011e6e3bb85b50b4e1bbc35684e489931e042da834909f610069a68a62865b17141a982170f0e1e143c185b90b5e169c1a7834d07d2189c1b7861f278a17b42f7846d0bc214b442b84010f42238c196879b016a4d8c9ef87870f021ddc4e484c919d11e6e2a387810eee16d42d38049080a22143d287f1124610d427684df19c2032457744ed85ba045a196c5b90b4e11b43c387810eee0cb46ff8e011c0a199421d8dc28513030c2e283530f0e1e143c187810eee16e42da85af0b4e0d3c1a6833b0f364e9c4bc86270c3e4f142a385ed0bde11b42f0852d10ae10043d088b311c613b405a8049080a22143d280c1124604e421a8ce7163a050414444ed89da1e1c3c08777109615a42cf8147065a19944f5484b9b7a278c0a382888803215c2a387810eee220c48e843510961014200804907964d8c66948578f0e1e0423f84751b85212e3c387811bd6339c23f9363009210123cdc7870f021ddc2dc85af0b4e0d3c1a68dd506de103c21180b513ce051c243821d0cca239c3d288b7051214bc6e844358d064fea144c53d2779085e06187870f0a1e0c3c087770b7216d42d785a7069e0d340ae82170982103c211836d1baa375c35180b5078a19dc33c89e70b8a13742968147090e08743328dcd1ba2239c29e87a5116e4ef210bc7850f0216e42da83bf1a52070c10b8d86838736940e18f2b072a3cba10bcd290b6a16e41df815d0cfe030c3c387810eee0d341a483430676361410b81b50366055c12a93e102e232fc33c93ef051e0b5c12582bf13b620cc69a8147043a1e84122884b010e0cc40bf82f518d1085e3c085b50b720efc694815d07d219fc3bb848317423d047978e23052600341ae88570f16223425084ed099a4fdc7b48adb0cee398a061c7850f061e042dc85b50b4e129c21a80c30d02085c1df8f0d0d561a8c6948c2b0cee038c26e84831e823cbc7118f69071e13346bf4217818613cc34084351daa129c2dc85b5042e0ef478687850f061aac6158289017200cc98d80a726c50a2605c8036842f00543c287830f021ddc2da85a706920cec2e287cd0f361a8c33b821704f2137404382891b3a1bc4359890914d6217e3d381450fbe03a23cdc3e91e6a3d2c3e68ed902a6381c2e287870f0a177c2f08389031206a4760801306be215c42f878b0f36200c43187ff02f605e41bd816302c2082c16b93ba98571e1c3c287830d462d8e2e0862089071e1c3c084830b8e3682241c7870f024d746c240e3869a0d249ca40c3886a30ac06140c58fea22c2061c0c30f021e143c38df31daa150c2dc85a7090600540718417018a11e42438dc513da029c23740e38f021e1453984f50f0e37cc2dc85af08524e240718de508f237141ec849d1bdd038e3c287810eee169c1a7833b271204e46f28b63019e15b40718ceb8b3e2bee3ed89051169120e3c0878514e61e1c6f985b90b6a0d3c1a683bf1b0e120c06280b513da007c69481c2818b1e143c08ed50092105c57d80bd1ae233ac34380c495f71e043c28a7309ea030c2a187770b5e169c57d82dd27124edc2978de50ac237ba615c7850f0230ac34380b919d51f263d287c89857129c05c87850f061aac062cf4b0f0a1e049c48e8f099e3792061c7850f02050c0a28afb14e603140618e070d0e33aa21aced5094e1e143c085b9069e0d34211836d086a30ac0a2814714e627b401580b498571e143c08435185613ac9c48de48feb)))) (q (q (ReplayFast.packedGroup 6 0xb742a58143022a1ddc2dc85af02261fbc3f987a30f4e226c49284b30e8e0d4c214897902ba0ff4722464982860a54200c0e90cbe044a1fcc34306760afa010c5f9004100ae1e487870f0200ac6f587810f0e0cec2d3834f02722d842b380f50f0637d416e854b02860d0c08987eb0f56229c29387050e1627b2015c7830f021e1c6fa82dd0a96050c01583f914e220fc0898ea50fe61e9c492840087f31e043c3833b0b4e086c1a7813916c21e0c2da85af019e03346f0808707f214c427085f50d9e1c921fcc6490f021e1c19d85a704360d3c09c8b610b6a033c0668de1010e13dc270412d85ba152c3a193f50dd900ae3c087870676169c10d834f02722d840798d63024a1e0c6fa82dd0a961e146f987770b6a0d0c16087050056375406080bb19d229c4341828f09f6033c3a18de1123a13843d086ad12021bb2015c7830f021e1c6fa82dd0a96050c08a87851be61ddc2dc834f069a1a042798743123a248449287a10f461e9c3ec88b311361fcc2cf84b309da0fe409683d91b8611ec23b89eb1b0a02d445f802b002a2f0c538829301d119261a1833b0bea0b0a27bc6cf0b85100616e854b0eee16bc2d3867f0801086e3c187810f0e37d42a5821b0f4213dc3bb87851be6247432485f9086a33a416e87470cfe21d2324c21b0f421fb43248f050f021e1c08a8343069a13dc0ee8c29037a3aba27bc7870f021e0c6fa87851be60b7410d87a1123a152c3bb84f70bf21d1c3408dd5086a1e9227bc4f704361e8444c87830f021e1c6fa854b022a1e146f985b90b5e1f7c218835306ca3754340936a8fbf1e043c387831bea086c3d089790fda152c0a18115069a0d0c276805703b230a227bc21b0f42247444c87830f021e1c6fa82dd0a9604543c28df30eee16e42d78d8509ee1f7c6ea86810e8e17e41b6843112f20d542594811885a27bc4bc47df82ae086c3d088330f061e043c38df505ba1e146f986990f4b030467446998d060a3c125403b818e00ea324c7810f0e1e0c6fa84c985ba120e2a5832d8286045a10dc7810f0e050c3c28df30fb2086c53884fb052a039210dc7810f0e086c05c8ce884371e043c287871be61f6410d8a710f061e043c38df50f0a37cc341823b1d1e02ec355421b851e050c27d80e4822b1e0c3c087871bea1e146f98049099229c40a284fb052a086c577821b0f061e043c38df50f0a37cc08a8ce90d0635c4747421b8f061e043c38df50f0a37cc08a8ce90d0629cc5b084c914e20a5427d80490eee0d2419d80cd010e09ec35686ed12021e843f6823504362be211ac1450a9613b210dc7810f0a1e1c6f984c914e20a5427d87770f0637d408a8ce90d0629cc5b080cd010e0d2419d827b0d5a1bb448087a1123a20cc16b8343048e35c405f8ea51baa150c3a18705056a27b20dfc0f51d4d04563c38785037e17843c08787037e29cc5b084c914e21e146f983490686045412b816d046a0cb208ac9e30f0e1e040df85b9090616d408a83c5030a086c5398b610f0a37cc2648a71052a13ec0a287831bea1ddc1a4833b0cfe09ec35686770da61bb4351837f12060d946e187a312f215c423a88b51391179e4748810822b086c0df84c9002a00c42f380a7178a06fc3c0878702da017498d8af912f20dbc34c87830f021e1c6fa82dd0a9629cc5b089e30f0a37cc2648a7109f601243bb85af0b4e0d3419d81830b86080c2f985f10c9214b442b81151bd5086e0df848313c616e42da83c7002a06142f3867f04351e2e0a28d8c84371e043c287871be6132453884fb028a1ddc1a4833b163a086a2f3c7810f0e06fc5e18a7316c2278c0b987851be61324538829509f605141a4834304ae055c074832d0fba08d43d28c291022084c0ca4483899200dc2f3423593c61e1c3c086ad18d62f0c3c28df3099229c427d81450f0637d43bb85b90b6a03046ea86811eca086c2418015003a0f1c4f5806106dd06fe3c08787069208d49ab8c290686095c0ab8a7316c2132453887831bea03046ea8543109606fc4f3432d86920cec13d8087019a3a3c74286df1d2108d60c4823b0f021e1c5398b610f0a37cc2648a71052a13ec0a287831bea1ddc1a4833b0cfe09540ae8bc5046a0334043827b0d5a19dc37689010f42398c57c854b05ba0cb211ac7810f0a1e1c6f9829509f605144cd877701ca39ec7378e7d0fbe004c3d3816312121fec376878b0d5a20a45b18234978b1e043c38a7316c2132453887850f060d2419d8cff0d4619dc13d8087019a2d8a5d0c7850f024e4a5b1c7810f0a1e1c6f985b50b4e3a44270928e837f1e0c3c087871bea0b6c5398b6113c61e146f984c914e20a540a280490eee05fc64b8301041606fa58ec6ad04f5213619880e7109a1f6e48287da95df2be42a584ed0cbe039256dc84d066129ce2d3834f067604e24f6c2c11ac5278e3c08787099229c473c87870f02169c1a78349067604e44f149e7819a021a4f1cb61019a09dc04349dba7720cc24e4c5470b3d239e0a293f091cb1f6c48287c690971e043c287871be61324538829509f6051402487831bea3a3c07286810d061f646ea8ce90f4203243f684ed15f120fe3c187810f0e37d43c28df30d021a0c6ea80c719d120e63d4883e8f3724ac41c44c980920d3c3c187810f0e37d43c28df30eee16bc2d3833b017602e405b81391baa) (q (ReplayFast.packedGroup 6 0xd0c19d879705852de66de8dbb1e8d2dc65bc8c6516f6171c5b84dd59d92079c7844dc3899a3bda6dec443088e3cfa6ddc43d1ead08e60aa82388ff716fc9e787fa9b6b1e143c0802b1bde17245e04db18b5e169c2994ce999d239aa614cc29178a1e0c0438c290e1234826d2c7870f0600ac6f487091ab1368631a88dd10cd36763988d998b7e1c4c99688c29b1b4c549494ad78f0e1e0456b4d878f061e046db8db90e0e36c2616c7830f0230b45e28d570e0e355246ec8f911b93616290930a985b1e0c3c08c2d1aa535fe38a87938f26244a6b8c523192d35a60aa92c896f31e1c3c28b788f33001c3cc880a9ac73ca41318e949a93055475b417d8e1205f269fc5bf000e1e644634cff990a34fc7a74c85899a33fa637c7870f0232146374d079a0e1ac46da4d3f89a239fa644cc891ce236741338eca99ff133c7484cf58e2a4cbc2524c658b92172c6324b7999262de42e68c6299d30cec1a482791cbe392c7338e550eae273264ecb0b0f0e1e046a2862d1a9121961be800710ca24443c64c97918a1292644cd9d04ca09a473d4bb1a5ea05ea561cf0f069a0cec1a483431d8e2b0c9a94b99975e2ec42e38b988c6f1d5c31b49ef8f0a1e044f74c618f0e1e146398c710b8e3182642cdb90c5a36ca4f7c9ef190a1ac43578c48990b1e043c289ef010e1acc64448db9222236a0aec349067609e40ae8086985b376c3848ddc919323242df4c2b8d6a1c52614c783010e33cc3838cf4978b1c34385834e97872d8c6de87091b752d8e3c187811a8635243838d4696c31e0c4bc8d3f0e0e34ea58ecbef0e123092585c6310c5e00aa57ec15326492bee039807516252be66cd8d990bfa3012577c5bf25460de256bcc611aee18b46b947c18242021400392c10f812aae0a1829101d12a5600f8215009e239a539c6950b8529c611480b093df313495e8c848d7318cc2e486b88787126c11880b287830f042d983c293db0bbc3a849eb89124e6a4f3c4910a9e16f2331c77f0cc5278e24c80b093ab1a842ab874e93931e0c151869d0dfd271616e8744936719ec9aa499f89fe15f424585bc923b17ac32a40c58b3e031409949038c3a0dba08bc14700a2152408b490182860b64027811691331dec2a186870e8d1f7e14a84fb0b3e2bec072434f8f061e041a785af0b4e0d0c19d82bd027235a45b287eb113219ec39287df0e4d23d633d8724901b20340bd421ba55e086a416c7870f0a20b244dc1d30852189a43ac2930331215e20880668f9722ec3e547f3843a121c05047ab9e82133c74247a789820db20dfc67f022a01243c187810eee16bc2d3834f06860cec6b881390f56215c6168aab05ba050c2a581170fe61e9c49287430e0a0b0429881be90af0cec2d3834f027200ac3c1878110ae17f457e8b65113219dc43a48998f061e043c28df70b6a169c1a4833b09c209ec6f380870d66034c74848758f061e0419d85a7069e04e401585fd16ca1e144cf86d50da609642628ee91d3203d407992ec8f571e143c18c2b0f5603042e086a490af1e143c188f51e3e20fe33b883e906b152c27688350e8d212e1d4836a907f3a2425386a2906b2494419c8bb0fe5204633b85c2822b4a9c08a47a18f422bdc56b810115291e863d08b4101ea357a3fcc15127d504562d785a7022a14c408a85af0f061e042d386790e4a1f7e2fa852e822b04543c187810cf21c9a08ac5af06860d3c08e87810b720d3419d87df0fd6357c3fc80b1276a27545a080f51c9201cc0388d490d32080c22e81148ff304543c287830b7216bc22f83e107ce17042f783830d461fb61b284308fd73a6478a82b51dd11f7e3c1878115fa2bdc56b870b1e29086e3c1878104351ea63d487f8837f1e0c3c08c2d1616309c0df8bf48f571e1c3c186208f4b4ccc33247a380561e143c08d670b922e523d0c0fb01e62d7a34cc78115661e0c3c08c9d19224f6c62f46498c9226cc02b89c48c9301440298aaa82bb3b4c7b482651e3904563c287830b7216bc1a6834302ba10b421484c10d5630ac12a81d280571e1c3c0811500564f3457c4401875200ca10dc5ed0e5100ae08a87830f021e1c6fa87851be616e41a7834d06920d0c19d8649016a4d7c4f58a71005625e40288e0f003a2f0c0ae8e450d0633a49b1862713de38f2015c7810f0a1e1c6f9834d06760d0c1a4864926be29c414a84fb0b720d3c08a80b513d600ac3c18df505ba152c10d86811baa1eac9d08d85003e100210dc21b0b72045401585af085a17e43c087850f0e37cc1a6833b06860d24324935f14e20a5427d834f016a27ac08687831bea1ddc71693f71c8a007c00e85c5009e36145e18c292742038c065421b8b72045401585af085a17e43c087850f0e37cc1a6833b06860d2410d864926be29c414a84fb0f0637d416e854b0eee16d42d3867f0e8e24743d089010dda1ab427084d11bc119263c187810f0e37d416e854b0f0a37cc00a87a51baa1eac34c8a7109f61922200c14308011a663d5802b0f061e043c38df505ba152c0a181150f0a37cc3bb85b90b5e0d341a1883f018e33a408987ef0fe61e8c3d38835124a1a643a381570bf2077440847ab80561e1c3c085af0b4e0d3c19d87aa8f4b00ac3c087870b5e169c1a7833b0f4a1eae09c8b6101ea14bc6f547a58f021e143c38df309e61e0c6fa86810056) (ReplayFast.packedGroup 6 0x397a13ec281066a09f2724ce4906f1506e1338d68a833063c0bd54178712397aa0ac8d5102902a60548064a8271284448888d10f64aac1e98ea706b550461c48382a81f4c041af540d90d60df2a05c23b252150260068790a80f1234338540187ae4ffe9a584a2a7fb21ac1bd53db86d60db41f493daa7b34f641e953fb8e5e18129fcc6590ba53d062908f40a7ef099c9bd53f586de4fc625384a2a7df09a406e52ad87a64ab41af53eb87520db29f3c29510a54f8e1d183828e530e9c1c147278e5217043934f7783163dda9efc13d279d4f6e1e984a727b321f49ebcd2709414f3e21d837ca79310ec1bb53c180164c629dfc00d1a7d4ef61349292a7771f3c06e4e918486002c74853b99a4e12929dbc7f706614ed643c83d6a57710cc95d4e599cb223f29d3c7f710894e861d38384a73704f41bd5393848605929c6c3e9094e0dba9c5c3ed0b294e269e892c8a70b0db41b584fd0aaa16f29c1c50f09494dee1219290a6e30e249b5c4a706d94d9e35d85cd02f54d7e1c492fb06d94d7635d86b70ef20bfc9abce670ec14d3e0538034a68f0e541bd5343831205b299cc19f02d14cce72c85bea64b0dac1b783892643129c98dc37b260a128298ac00d26314bee25384a0a5e70a6413d424f849e4d3a976c49501654b961288170a5b71c5c2e141f583ea4b560cd8182a59b10841b752c987da4ff2960c4a7257b08ec35352a3891a4a8a95dc7550ca9397e72f8382a54708bc9cf49138eaa244a947c1931eef002c0b04f6384b2061a7acc18902bd3d3e1eb8f4b898a10cc1c34f478a420e0c1c28433098a3d061eb934b15293ca60c481829dc307ec0c14ed587120d7a764c2ed0ea53b062508eb7a5d64a42753c3891d4b10cc1c14e9d83be195c3284e95813600243c887bb00b53a469488e7fa5aa059273ec18903be060a73dc00f02c139c64608e6f887e1aea735c5f12755399e45c89329cc7208c3ce4e5f88660f4a72cd2f70941395643c83d29c930f4c722c38907d20daa71ed34b07a9388e25092fd06c5387e1fa83d296f30f4c956835a955710cc1eb4a958a4212924e2c43d06f924ae330891f903222ca488c54f0a61243617f937a920b050c9db48f9890a2a52096c77b02591f7e0a287de906b050c41a487185aa21c2478c77b27ed23be0a1933891d3055497d48df8c522de246bc1432685233627a8aaa91771dec4e244358efa10d2276c14309d90086010834e915f1e149e048ab85324e2a42ac78526cd1bc63be86f08ddf1df437741138286044a3afc7790ebd1d863bc87608ebb1de43ae46ed8efa1bb23a0c77b0e8105860a8816082cb05440b2416382a2058a0afc15102bd02960a380a48143051c05046658efe1992074c14501d103960a280e481c3051407040e7828a039a3a1c77b0e851d1e3bd87468e7f1dec39f47458ef61d12330c77f0cc1209e42a8826903b215440e48a5917622aa439c8bb1149211e45d88728fef22ec3fb4007908e001a418c84710611fa642387e88fab211c3ea47b7908e1eda3f3c8af0fcd1f4e45787d28f6b22bc3da488b91d2222a442c8e91109208e474882291432414450483b920a20ea454c91f1151220e48f88829087247c42148a79256229a465c8df11e11f9646f87e4918f23e446b47bb91f21eea45ec91111991ebe48887ae916f243447748b5921a232a2dfc8c70b7d167e45e859e916722dc2cf48b1916a167a428c8b30b3d213e458859e86632144198479d909e0cc2003c79d000d1e363c680068263050409840a3828e028a70ec155259908de0aa823682f7054c0bd417782a605da0bcc15302f104ce0a0813293d715dc4f549d58f062752707c78526e127b63c189ec94e3053c53849e3829e278a44cc2d711311fce0a387f29c0f1dfc9ff4e058a0a4e9a700c29f277d37fe24893a09bef0a7c9ab4df596164c8205ac14f016902be0a780ae815b053c05640b3829e02ca058c14f016104760a5811c8273052409c46738f0e19ca338c7870ce119be3c3866e8cdb1e1c3364df38bde4bca3a9c7830ea51c0e3c287028eeb1e043ba47018f0a1c0237fc7850dfd1bf63c286fc8df71e1437d413b829204ea3b9c7810ee51dc63c087708edf1e043b747518f061d423a7c7830e9d1d363c1874c8787053c1e14deb85d64e0a407c905101d214e198859f271a214a424c84906613796198885510a5378623583869857029c03449138cae193a461c15325c922562df92c9118e230c45788f9112a244c61584a49a17029c0474207899a342a100c201066e081a3e0c0430f81377602383ed256934a63e68d28903f24ac40f4dc588220772406c153101935fe0aa92ec9a17147c9844c659a161e143c08c649aef1e143c0802b1b8a171c6bb487f8e2a4d1c43f4b7996f210ec72c4bc38eae35fa47ac7830f0223d25b1cb63178a2f0a6a2c02b0f0e1e0c6a24bc38f061e045e14d459a8a1c246e04dbd8eae00aa6c6c7850f021b543698259098a36326ddc4d506f936e63c1878118a631dc63a8c450e12358e6b18ee09a171e143c08d0b2576021a685c6af0d6a342a6bac6df0d752e663c38b991aea17342e48d729aeb1e1c3c28dbf0b9635d2683c681190531c61be86bb10d223ee46f88fa922b237c48a4b758f0e1e145ba8c730b9231c2632cd071b712dc63c28b7097331e1c3c28b9896f7))) (q (ReplayFast.packedGroup 6 0x30fa34cc7870f0618ac64a92f1187113ce3c38781295e317a096c34306760afc3c2878307b24f3434c87eb18ae30bc62a8c5d18b62abc147868509e61c1c0964c4186860cec15f87870f0a1e0c1c286cf279a1fac6288c2f18aa316462e8c5b155e3104142868509e2171c4784b7186860cec15f88bf0f061e1c2e0861f00c633a40d593ed0cfa060c98e838507062dc436783d91da63db478e8e8504c630a298ec1830f0a1e042d383490676244472582770db1392e2e0837f07cd36b61318d68917f1e0c3c385c10c3e018c20b8353294618840d58dad117e16e42da834d0686074c98f819f18d6061c1e38db3870a1b3c6d94dd58026058245fc45f012622fc1c14dada9462c2c0318ce903564ebc9f68183263a19ec6ea87970b5e0d4c2da84c30f0a3b4c76e8ed91c961b7c258845f1b594c760c1931d00c53a5601e8e94a63b528c2e081ab263e117c98e83e698671a0c619531f869a0d241a1833b263e3b1aa55cf150eae3c3a031d3af03560d4c3c187870b82187c2dc85af0852188403080632946169c1a1833b295619ec29682bf295a11c41c386cf0fd6061c64e8db90d3252be3158c58a95b169c19d94aca9570d4c9d781ab0f061e1c2e0861f0b7216bc214862100c216d42d3833b295552b609c808e99d30d4c3c387830b82188430f81ab275e16e42da85af0b4e0cec33b8ce908520184a55c4e102720e1c047847099d319dc33c94a303564ebca548c8919d152a61a4833b1a1309ec0c34ce986860cec15f87831c06021c6748c41189e1c2478a4ce9810e1e1c6ea8d0908be33a2a4ccf0f1e021d5c6358ac2a91b4dcc99d53638f0a1e041a78def0d061a0497c92909eff1e143c187811922323464788e98e1223a26d9c349067609ea3fec7fd253205ea6a2c8bd0ba906ae9d781ab1e112b5e3cc817a83572b5c3c387850bbe0e246a281ab18d63bdc6bbc43b11bf3abc0a88aee83572b5c3c387850bbe52640d588df076e35141c4929718c63bdc1bc8e171c7621b40048041000d2d8e1a6834906860cec9898ec691bf1e143c385e10bbe16e42da83bf0352226a0d5c7850f0e2b5c2f085df293216e49d785a708da2d8c0d581a9257e35dc98f88df1ded35de5b1949a83571e1c3c185b90b6a0d341a483bf0356108c0e7862696c735143c38ad7275e52643c18d290846187c1b785ed1dee16e42d3846d08762d8a632cc651e1d2d8e2d38343067652341618b631e293516a4c8efa91bf1e143c385e1069a0d240b9931303564afc46f4ad7a9323bec9d78ad71e1131be40c893095af2b5c631c43b1ded2b5e2dc85b5275e169ca4c846d15ae17b42e1867b09ba33fc6374c61833e060a56bcad70b724ebc2d3949908da318477b8f150f02318c4c78aee98c70d0c19d862d1a8930c63e38b758fb603a256bcad70b724ebc2d3949908da3c045ba8c3118c63c5263bc85f0661318e3c18c750f0231dc1a1833b0e120b0c6294c318b724ebc2d3949908da1e1c3c185ed0c3e18849d58f0d08464d8c6184c61a93216e49d785a708da0e2477b843b18c631847804c639e0216e49d785a7293211b46fa8ef708760e2456b83430676318c6bb862d1b663c546a2c2c31a8936ce3c287871b7e1e0c2da85a70bda187c31093ab0b86108c33d936309ba33446d986830d5e3dfaa53cb0b0f0e1e143c08c930c56326aa52c5ed27553d4e7a98f3f071a3cb256bd4a30b6a16e41de93af0b4e52642368ad6a9474ebc784489b8f0e1e0c2dc85af069a0d0c44d54a18bde105c1f15499a93e52642da85b91be60ef49d78f0915af030c56b4c6396e22c2c5cc4ad78f0e1e0456b8b0b18c618ac634549d8b7e4f2c77880c32939527e6f985ef0f0e1e143c185b90b6a0d341a185df0c42187c2f083bf082e06a40e954998f0e1e0c2f7861f082e37cca4c84331dee030ca4f8ef1002238eaa4fc37910c64aac1af8ef0a93b00441af540386be500c1bc549b869a0d241a1833b1d8d52662f787870f060fa430f53af8f0e1e049d75497816e019aa4ac5ef07c5524e3258774a9230a74380548f828e22cc45887c90fb6028c19480e8a91b1534299548b844a19c2a44c201040608840c25487862604eaa42c659282a181aa41c6df0ba152061c485e2a8ff025c048947d844602d27b1c1df1ec551ee1e385a509c151e621d83d2a8ef0684a1f818502de0a5c186827aa8eb0e241c24e839d0a3a0c1a854738e8651c69f99398a8df1344250546d84b20612a17c1a9076250bc0b683830456501aa35c26502f52296134817a908b22944225469843e05b2a33c36f094e1a3a9a1c1b72685519611381d8a8c7099c11c5461854e383aa2fc139012d5176172821f06a1516e36f85d4a8b309940bb545784ca4a42a2ac6df0d15514e249939ea8a30ea40d9544f845619c2a26c23b02dd512e132940b82f60624a05816ea8931cf429e8852a88f06dc0b653ef89a24fbaa22c4cd06f5510e2468382a8831604270543f8342060a9bcd3790ec150f61cd92c8a87721ec1ea5439898a0e02a1bcf4b152950d62628386a86712545385431898a1282a17c1a90762178aa16c4a128570e242628384a8530fa41b75427876e0db2a12c791281e21eca0b5423a58e1e52a10c45727c5507e29c8362a83b0ba43a953e9853a1bfa72fc35f27d20582724c43d1c910a0642583a907d2) (q (ReplayFast.packedGroup 6 0x2642636c4d11cf126462f687870f06187c1f48991084638ec0208ee902aa4ad42908e9893233c343c285b50b5e130c77884b106b626449e84087810e3c52144c7870f020a22634c5e91df52efe0c4944c92c317ac2e147a392c21e8a5c9c0630f0e1e041a6833b03fe07f42f5846b0c991e8e3d18bc51b6925863c387850f0625845e287071ac235942e48b9292c31e0c6d286370b922efc3848b908c6f1e143c18ded0e12356a043c7050bd2018c0ef8781069a0cec77d8f0f18d207fc78494ab005631b46d883f918de30b41c384330c6e237463985c90d664a7c043817f12c131ce3c287811bde2f146b34c6f8b6a169c2704c6d8e0a16e42da85af0b4e3bdc236843b0a5a13746e18d8698d317a477d87870f0217ac326843318d2081c77b4c69a78a0fa43c085eb0f0e193421985e91df60d341a48343067611ac72993c710f64d4c0aa929e98cf05547744c5b86f23bda097c7870f0604ba62cc5e90f0e1e0c2dc85af0852187a62ad4ab1e11314e3c187811a62360c3848d8098a331bc3304c4f8f0e1e041a6833b03fe07f4232864c989b0d0c19d82bd11e917a66f985e9293e17bc3c38783069a0d241a1833b0c3e0fa420b8e3b293a05549a94c4b8dbe1ada623c121010917a603185ef188237cc2dc85b50b4e0d3419d85e90b86080c0ff845f18d60e0c1c383c7033e0614622c6cf09c117a63c387830bde188430f84170bd1310e1218eb698831e1c3c0845d0c9930f64358378939b17bc2e1485da7722172031c9cd0bde018c2e14c3b922a1c5261cc1e702f130ce0219318985f4bdc9e584b1164e2df6a158360964f12c424f49cd8f021e0c4e685ed00c64abc39149cd9e2a4ebc4e68f08918b1e0c6d2862d118a315a585d3f310a128de2ef8f00939b1c141a4833b139a52ac6848ac2939b0cec1a18349069a4d4c77d8705057e018c3c287830f0216bc2d38e810da614b412c84c50a3e36946bf84a5112e20c4948823b118a4d8c3528f0c918b18b44624277a85617520d5c51f094905f628f8c96825b18ac64a411591f64b5a031d4a30f061e1c2e0861f00c605f40d58183022a06240c3812d1dd205544168259139a18b44f78815116a09dc2e88f0084ef1e1c3c186830d0a09dc6e949ef82aa27ba4e6c15504b227344f7d2cf252127361a787850f021a0c3438dd704ef0d946d9406380c63bc20bec0631de21e0c3c385c10c3e108c20794a3025a2c2c1f4817d1c6e3b2c13b8ed082fb1e0c3c385c10c3e103c0be8efa84ef01040aa859482fb1e0c3c385c10c3e108ca51812d16160fa40a985bf256e0f4c0208e3a822b3c340318ef1035619dc33c94a30f0e1e0c2e0861f084652ac08a415d82a64a7a096c7870f061704310861f03561e143c0812d030605742118277069e326c08a817d1e1909de13b85c129463c349d58677295509de0ae81ab025a060c0c387870f061704310861f0f0a19fc4f786cf1bee0e141b28277193230f43428c8084ef09dc4e649efa95204b24e6cc3318fd09de3408a3682bb06ac096818704b2060c03194a30f0e1e0c2e08621036e187c3c285b50b5e057413b8f3513de3ce44e68c99098637dc63f8a378d0e30ea4f7cf350f0616d42d7867b0d9e130c79e8f17070e27bc1ec8f7f0e0e321c24e8c80939b09dc79a87870f0a1b7c79785df18d60ec478b8eb91d22386a13bc6790cee3cf43ab8f3882bb04b40c1818700c61e1c3c185c10c420d2419d815d04f505f633f86831bee30fa0aec7850f02326c1a786771bee30bc79a412d80c61e0c3c385c10c3e1e143c085b50b5e04b41a78c9b02fa057433b89cd03561e042d785a7081e20b42968c9127ba20b43c28781193600ac1a68349146d05763c28781025a326c015806303560d341a4815d1e7220b451b8f6882bb1e143c0812d193600ac03181ab069a0d2413b882d02ba28de2e485c716fa514463449cd9e6a130c68342779d9a0d2419d8279139a3c5a0bec12d00c60d2419d867b04ee09e47668f17139a3ce2096c06329461e1c3c287830b6a16bc1a4833b02fa19e433d827904ee3b3478b8f3909863cd4132812d189a1a0462742778f061e1c2e0861f084606ac416840f0cf619e4a5183e91e1a1e5c7658e371dba3b4c76881550dbe0104a53859482fb0d2419d827702f927be2d785a71e5a14b428f8f7e918b1c24647417d80c6528c3c187870b82187c0d587850f0216bc2d3817d0cee1b6451b8b271ac6231464a8c930e0e27bc6458f17081e14b2462cd63098a1e1c3c287830c56231464c8c7506fe177c63385c71da63a141318f1c918b18ac3c285af0b4e1c1c4628c8d18e62dc61ec852c964f3c8474782631db12316383868113de3b2c24f8153118928de3c387850f0631346258c4f0c5631141bf85df1886171c7b68f651e3a27be38388e882fb1e0c2da85a71912313c0be84e113dd05f66448f851e4e05f476e4699946e033c593412d9a2618b462340638f0e1e0c2e0861f0f020d0c19d8063025a1a641ec88bf857a1c9a34cc8bf19d2528c2d783530b6a130c5b8869889e713cc6294b7189623c3234cc7870f02320c63e862b18d904b645f87830f0e170430f8063082e33a41a994a30c4206ac2fc87810b6a16bc1a1833b057e2dc46fb867d0d5a130c620812d070e1b3c0c38db9252e392ca53850f1e1a1a641a78c2f8d06) (ReplayFast.packedGroup 6 0x1bae3ab8cf48d6f134464b46378e623c32279cb37163e03444ff44dd8e0e2d021f8cc9d09e50fae20883e286eb0754032420d8e7a214a09ec0870b8a1e1c3c08efb077e18dc26e820d06ea3bdc1f8864d0be21adc1f483eb1e2a1e0c3988e53087a0de44c6813c8d6f1adc72986e9887a4c5c9e346b78f021e1c32685f10ca6077c2e281fb252e0d341a4834306763c547638731253e2bf44638189252a511c30443f19dee0dd431b8efb010e17142dc85a7086611bc1f583e91ebe001457743eb8b7216d41b7836b078a029c05f806686eb083426e83bf1df6021c01085b90b5e10b41ba84331dee0fac71d80411ebd0dd63c387810ca619340ef85f106ea0fae1fa8e3a86eb17142dc85b506ea0f141f587311e290fae1a68343004207643c387850f060d2419d8da3180e367c2e48b9916c62bf4763420d8b72169c23684dd0c6e3bec1df80870d6e3bdc78483f107d600843c387850f061ddc1a683430cb210ec01589891b7e370437586e90c021a0c39e8c1119a24a7c46081d502ce23749508baf272e4f2410683030ad637f442946b78f0e1adc77b8d8b1e111ade77b87870f0a1e0c7848659087636fc6e08d730d020d946d544dd89ba3c3231bc087077e16e42d78021084e16d42e283bd09ba3bec78686b706eb00843c387850f060d341a18d6b1ade35b426986830b922fdc1ba8cb689bb021c77b87850f06137439186a319fe4c8226ec5b50b5e169c1a1833b0cee19e426e8cff1e2a14b415f8c2c89a71e1c3c18d6b0bfa35ba1bac1d3172d0a063578374810f1e1c3c085b90b4e021c47a82810be2193c32681df08de11e497792970b6a169c1a6834906860cec33d88c109ba4a6467f93531e1e3b1c6ef94588503021c31b85b90b4e11b47848021071217143c3878505023d547a98f3f1e3619641b681551b7e129c96b837327ad0a0663180210f0e1e146df86591e09021e2698f15071231bc2f88385098a4c342358433077e0d341a4834306763bec9a98e5302aa011494f8087271621ec1408ef0810f01141c493db010d31ce0238f4698df3c241df863707121e143c3865913323a9494f88c111ba22f49cb85d103be06240c18797293531962f885c298b3099c7384b938d5a1d7a31bc6370a1e134c5c94b999e0a3abc0de8e3a97270d0c3c1878106760af43938f1491eb134c78a489b833e00da31bc3bf071218dc1f4836b1df61ade1f68ef08c6f3bec2e383890b8a18dc96b85bf1a4e4adc1e784330d6e0e0c06146b7a7e20db231bc0210f0e16e42d78005130a0f54213836d10fa129c69384a289a718dc269802b0e0e1c142d785a706860cec29982c31b4918de26987050f0e1e0c2d785a70a5a4b746f445e9898a1292269c4d30b8e17a4383870506860cec15f87050b5e169c29686368bd31c142d785a706860cec15f852d18e516563ab86b689a73bec2e387050f0a1e0c2d785a70a5a147c6f643bf80423c12144d4150c11074e0b381d4804317a477d81d3051210cc010846b1ca601149e283e918ce165210dc67b09c1018e00983628043018c010838906d6108c1f481d3070a1314144843306da38ec253804127b104be0c68178810f3bc41cd8e1680c7086c04385c10bda018a043c12f18b1018e0e98b9300c6021c0bf802107120e142d387850f0216d436a84e0810f0fe42f48db1010e134a10dc349010e0d341df81b5010e17a42d785a706860cec29782bd0436134e63f8f00877f074c5c9806300420e241c282890b7217a42d384710116021c2da85af069a0d241a1833b006a00cc0cf889b016e14bc27082bd00ca019c10d86150fd63c0447a93528513504401041d39dee074c1df828918de134a5b1c19f02d9134e0e983bf010e00841c480c31e020dac211839507d238ec70b80411732067c75781510b290efe2f485b90b4e11b423785eb08f1074e04380210712018c1a6833b03fe07f4144808b01863c0477b83951c2e0db405d8032810f00841c484d28043018c0ef87870f060d341a1833b077e021c41680210c42187c21181d318d607fc144843316c63bda010c087077e1e1c3c285df076e17842f4882d00c61e041a6833b0b8217ac2f681ff02fe1b546328f5b1eba3d5c3ab802098cb0efc043882d0bd6319477b8c6f88763c22632c7850f0217043c383bf010e1784031834d105a0cec2f581ff02fe1b542f485b90b4e11b463287850f021b542da85a709c9021e0438f00877f021c780806303be1e1c3c287830b7216d41a6833b0bc2177c0c48c6f1a520efc0ff81a90bd60a249e2862108660fa40db8c8918fa3aa49898eba991334a479593131d9931be63783e91de22e4c6358eaf02a24f4a63ec0131cbd31be3c287870bc22e4c63581890f06189c0db8ef11d5e05443fd8dd493234bf425040878bd23bec043899118de31f464488f5a54e23d439187870f06188478a87a31bee3c343c287830a3e23a46ad86831ab923a63c287830f02338c67288e919cd32260438991254e23d43f54c7f8f463c5263ec08713224a9c47a85e91b6131be1a6834906860cec9a94991810e17a403187850f0216bc2d3834d06860cec2e085eb0bda1b540ff817f057e3c5429687a28e471e143c186770d46129c7448ee8810f17a43c187810b5e169c04385ed132219e4297872298d34be411b499198d2021c7878f0d0dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x16e409685c1010e0d2462083bd0f020d0c19d82bf018634d21a4cf0918ce23242df880125ee0efc3d58637069e00ac3c287830cb217f41a484a70d5608ec09686771e2a1e1c3c294991e023abc7ac85e0869318dc015834f0bfa19641a1833b025a1eac15f86771e2a00843c0834d293207542518bf50a1e0d223d5cf0d1e2a18dc1a78021182118de0108f050f5604b462a86770c6e3c523f5c3e908660f8a3d5c7eb1e120d0c19d812d18aa0afc04387870f0a1e0c1a68d610c5a18ac32c8c5d1a8e07fc101845f11e61b3c0bf8d550bc21eaa479c7850f0216d42d384df0db122566378b5c907f055444a47f981ea2b523e6c03d263104b6010812d1e091c8e62e8c5f0e0e315a1a4c781178a1c2461341bfa5ee23ca096c12d13ee170a096cf15037e04b43988707005623d44bc86590bfa1e1c3c287831e1a3c0435186a50bbe129c11d838906ca3bc43fc93e11d5d04b678a81bf178a1e1c3c1834306760d3c096862d057e3582096c629069e31543c387850f060d3419d872303fe04b464a84330cb20d2451b47238c520d3c3918c5486931e043c286d30c520d341a48343067607fc763812d1b1a0dfc77b47239e2a06fc5e287870f0a1e0c3c0834306761b5412c82bf18ba35840bf86590bc235a478e412d9bea04b20dfcf15069a0d241a1833b037e4d4c0aa87eb1b3906fe1a186291e2a00843c387850f060d343918f0d0d4631547878979158620fc78094990bbe1f340ea81bf1c091c8e3918f0c93ef021c2f98f0893e7174c9a18606932f067c0c248e9831205ba46fc573060a4ec2462c3050ec120b646e88ce8ff7265c1b14797918222f49fc4777951603344fb45e994fe033c4f94533a6e61d8212bcae1168e03cc69d413d94f22c2407d8b04810f021c2d783430f061e042d3833b0a5e22fa089c0a70065021e0438f1481c720cc08940878e0a16bc2d385331df6008446280870a4a3a7a043c021027a021c41688c51e621e1c3c285df0762389400680e3071217840c483490686237c6358ebd0bd23dcc78f879704ae3dba2f4c5e900421e143c187810eae16fc40a834f1bde4f2c96987fb06c2058c3bb8f6e91bf008446280e311be3dcc3ab8b8a91bf231401088df0f2e3c7a462c0e30c5216e42d78021027a021c4168427069a1c1477d85a7067625e4474852d0a3e07fc1fc88c492f323d44bc48e9810e31ac2dc85af004204f441684270e0a169c1a6834325ba075429687870f062be46028c250bf6308a12bc257048623a257cc1b70f0e1e0c94e8af881c72d840718efb077e0fb42dc85af004204f4043882d084e1c143c185a718512d86043813d105a3bc24cbc15127a1038e04380e3069a04f477d83bf07da16e42d78021105a109c4bc87070e0a169c1a181d50a5a2be2071c3bf027a021c41687870f0a177c1c483b11df631ac4cb8ba116c2038c61687311c5a2dec76c4c2d8b7216bc010813d010e20b42138efb07da25e435687850f060d2419d8da30d6209fc68040e38f0a1e1c04385e10312177c09e882d0f061e0479a8ecd0e62054c1a788c115fa4a640ef817b0ca61ad435880e296c3265c0438c6b077e16e42d78021027a20b421387870f0a177c1d885e10e0a3bec3c185b50b4e2d8479a87310a5a130c28f8d9b1bd237b46e785ff0d0a30947008ce496c33bec04385c5027a20b43c387850bbe17840c483890b7216bc0108427077e265c1f68b610b7216bc010813d010e20b421387870f0a177c1d887051df61e0c2d38e2d0e6230a6296851f1b352d861f6800d259221643d78027004a18dc3c387850f06367c5b08da297433ccc7148ed716f7054c9c44b61852a13ec243821d0dde198c40c8906932f265c1df4aef82a62ec24cbc5af0e0a3bec2d3852d0a3e04f40438c6b1c062e842dc85af004220b42138efb132e2d8461483ed26d23b341328f16932f1c141fc48df9df6008428f85af0e0a169c296813d010e20b479887830f0216d47b784c3096237446e7870907f2353241fc6591b791e8e0c7817881c70dfc6f140879e02008478280870b5e1c142d3852d1df604f401087850f061e042dc851f07f21e8c6d28c53107e1cc42fd85fd1e1a2d8421383a906ca1aac0718b1d184d20fe09e8efb0f06265c97384a707e20fa41f6836f1de10fc694f887b25ae349c1f883ce8f2f1e143c1883e8bd300840aa8f1e88f32aac1c3446f87ae0fc621985e9070d04f609e8f0108de1e1c3c285e103120fc40ef8afc87e311e42d3846f16f616e43cb862908da1fac1f847978f0e1e043cb84330ca63c223cbcefb08f21e1c3c285df07123bdc78a8e9906f2011c29293b488f31e5c237c5b90b4e237c237846d293611e42e085f11e2a3bdc1fc8db10b6a169c26f8aef190a30b246fc13d1e020d341a4834306763b1c3c387850bbe0e2477d878118d631fc32981fb1dee394c21e88de98ff31ac3c387850bbe0e2477d8ef71aee3c2263ec263252131d633d8c6498df35740798af4988f010c6234c638f7e02025b0c78312f2366c3848b6095f31e1c3c18af898231cc478247fb82a21a0c3fd8162980f14842514bf7808e0f5a5d7d2b3079d2e5e009835e96834e1c458459589620d8208ac1150b292bbe3c287810b6a169c94d412d869e1e1c3c1812d18e9263608f81df012d23d601585fb069d1dde11d84a70d55) (q (ReplayFast.packedGroup 6 0xe0c1c384ff133210643138499016a108c1e349938bde0f8c31084090ce510660aa8c2d039a47945d08153237625dc7e88433067e10642d984ff09fa19cc1c1836d0c4e47848ef83e917e11066262815523ca30b40e691e908660cfc20c88d110d64adc1bd91e10706264c4ccc4970ce5264e00281551331106661681cd174210cc53c81550006174c2ea86570c56188431385ef07d2478c1af843b23be47842118419083e0e0c0b8903f1bfe04b412982e712a215fc8f5868113252e86002815510b2216c45e887b0ba6195c4ccc6210c4e17bc2f683e923c647bc1ea852522ad26560aa8153237630b44bb863318aa479a4bbc19f18cd18ce2fc815502a646ec5fa91e9105a0cf419f8c2d00063f446338189034231ac8f2866f27f2196446888cf12ee25fc3da92f7118e2374012802708f6061c0ef86330eaa15bc17f8c4f132a13fc4cc825302e206dc17581cb0c0e253c028903e933325dc14381551dce3b8c0a991eb0e0626645d084fb04da20f445c84af0941313e3aa8155098a1ad48f686db0db219dc284870297eb07ec0c34967985a05541f483fd207e072c034495782aa47948ef8fd10736479c219833f06660014001907d0406255c8f18967207e0f8c1f383e90816143c1af80b310b2216c03287af0fc60434012915700e6041a4b3c00307fa026c1af8bf50049255e0aa907d23ca477c7e8839b23ce10cc001843d07da50f48f0885907060e1c3d7867509fe009432683c700e615fc248948712ad25464b38951009e2522416c15502a646ec0c2815518be479c6168c6b189e20b481f81cb18d920b60aa8c2d02a646ec0cf8fd10312077c41691e903f641f404d87bc98db4b946164c6b82aa054c8dd8c2d034247940cf8fd114f20e241ca839b23c2477c1c1838506d60db424484fd0afa15540964c6782da0b940b74c5f985a07349724c5d985a0734002815510ce21ec62a86210c4e17bc1f48c5b87a6478a62acc2d039a314e1748170989f05540a981872375313636f91ea988306840c2442f891211c2215c42f0b5a10aa616c151185305548c84c238daa1b6c28087029823160c3b94bf58f6e21823dec0050006020401287ad0f792fce2078dc497e3000c1c7835e978b160ca494ba192ee266c358899891eb1b7c47a85d4867713fc19d4b99a69612925c5d49116f71b0c2e14b61a5920fb442d887b278d2c2620683a502592c162c285870ca92be6001886b0f6a0de401284330132024a16fc22705be030a416c155031206848f29397105a4fe256bc1a10bc925964a7804f12c92b0e0a7814d033e00c253cc1551dc928de04d894293ef4bf425149eb899e4c224f3c14f029a00c24cfc2e90c2e27541b749798c42188c174855b0e9d243e2468643044a19ca47ac86b11a123ce24b866c917f160409b47b981ba0df43ea886c8af7193c32a92a30305016e02d80250f5e1ee2185c30b0af604e2437c52507ad215694c92a106f61acc0bd478782a6098c56b4785a7d21b0c9aa47838d924fa23c0c5010e0116662c785970b321c2417c94728cbf0a9c42a463d85e60a149cc4637902e07022dec28f0d061bb22dcc57f06221b443b845b5881e52522d7c2ed0c3a1d422d3c2310169134e307863d0ce10fe633883bf8ea217c41a8d3ab0ea50d3e32f80e4869b1434381434988460daa114c06b00ce08a40594021804251721a1c02127090cee01089e685c300844cf42c780424e8a162c02127490afe01082e0838700849c8412d804216f2061c02106a103061628333058d021e2668376804300843c1878106860cec043850f117d021e63380871e1e16fc97b8c6d0949021e04380210bea3132010c0871e2a04b42e0834918824c342198021178a3bdc984812d0b82021c1a48c411dee133c73c402ba58e3872010cc6706860cec46092a1057e3c541df80c10056021c09685c10f0e1e041a4864f189e4c3462080210f060d341a18d610e0e35641ec8d3d0c022fc40ea834f18d6169c06140c1818221bc3c387850386177c1c488c125420d3e0438349025a170498684331882316a0e1c0c1010e0d2409685c1261a10cc62080211e023abc77b81511182205495092d306f20e2406185cb06d610445cc8e7b1c7503060108f05010e04b42e087870f020d243278c4f18d631042dc85b5069e06dc2fe85ff01820ef41fc84d316c6070a060c087025a17043c387810692193c6278c6b188216e42da8b6302e20f14060836c869f0d3c09685c1010e00843c1834d06860cec31b85af0b4e143c1f2841103b20afc5f945af810e04b42e087870f020d243278c4f18d64c342198c411e2a0fe41f2850f0e26243c9508ef701860de21fcc5b50b72021c09685c10f0e1e041a4864f189e31ac62083bd00421e0c2d784310f56070c1fc8d328f572d8c0cf8061006918de1a78f15010e04b42e087870f020d243278c4f18d64c342328c410b7216d41a1833b0e0e17ec39885a7077a3c3415f863713d6030c698463786860cec09682bf0b6a16e404385c10f0e1e041a4864f189e31ac62083bd04aa3d140e18d2c8b4f021c09685c10b5e169c9ea8087069204b42e0930d08ca310478a80210f060d341a1833b13d610440ec82bf16390d3e043812d0b821e1c3c083490c9e313c6358021069a0d0c19d834f12f217f431b841103b20afc5fa46378b6a) (ReplayFast.packedGroup 6 0x1304993825512061aaa4a7cc2d02aa24dc0b6816f038e24e614b9352926f266c6168155033606749a946e98b060c443b993590ee90a4e0aa8fd1133602048f08c2d14f22fd40fd81f5030650fc0c4819d23ca0e5414988d10ba6175432b86e923ce17ac328864f08660c441bc8c5d01851ba60aa8c2d133602040fd943f23ca2fd42fc86e90b8615ec328858306221b348f687710dbe1eae9d591ea8dd305548f08c2d133602040fd943f23ca0e5400285f10be647bc8f186e908660de4433887b10de455a374c99b010207ec5fa8653012e0c442c381388bff07ec0494293985a05548f0899b010207eca1f91e5072a060c0c48af883d317cc23283e2818f09440614081933602046168a79018e067c5b18c61030a05bc0fc8936818f30b4063808102aa41f48f0899b14f23f440f4816d02e2066c0d091e5072a0a4c2ff83c10dd2478c2f98411146e0faa374c6e907d201b4319c0c906dd17fe0f4899b185a05b40cd81551fa206848f2839505260624319907d12c61eac1bc8863255622d42e986571136478c37483e90bfe479c2f5862291370554001806907d210441af91de8f57266c616819b02aa3f440d091e5072a0a4c4a1818920fa29e42198073087a01d44aa91e312d20c4c2f994a101860fac4ab429382aa41f41e180b30932125424781e312fe25ec4b1843d0bfe478ca5091e683d305547e8907d133630b453c81c503d20a4c03080b323ca1264247839512fa10f48f185f307c507a60aa8fd102aa266c61681cb038a07a49a981f921e6000c0c18187031231ac1878275127247b42198dbb10c61eac3dcc7ad00491eae0aa899b03f2061c12c830f04ea254c8f684d5190a1ee2150c4cf0941031e0408c2d1336031c63381e903ea05544cd808126a607e40c141e993364d4461640c782aa478483e903f185a266c0408a79032a07a406383891fa2026c00280030312066c0ce81a1004a47941e087b10f6a1eb443d88d110c6174c1bc8e490cae10cc8f185f30ca207e44ad41e983ea02b20cac19f16c631840fa816f03f2226c010408182aa41f48f0899b185a47a422382a1010206540f18a7116c602ba0f1c499091e25f20cac99b185a29e40aa8389032a47940d089970786178a0cac389133630b40aa8395071a3f448ef8b6328660daa040c99b185a29e40aa829323ca02041c48395071a3f448ef87ab06d5020653c8c2d13360a4c04c815520fa47a4223800500060de443188670f5a22d446a93410102078c0f48195039e2d8c0b68fd103120092149c1a1132e05b41e181c50bc61264059419582aa479c61691e91dce3b8c0a8815323ca19649fc89f30b9e06241f4829302da06dc0e2805d0c0a19bc4a7897f05ba126456d8229101e00540ca42a182aa266c61689e31fa22d8c0aa907d23c247a4223899b13c63f4461682a1033e00d41c4837910ce237453c899723ca073c0e291e70cde24ec32c9397128e122c0ef8473127f161449f49e3854205548f089e31912266c616815507120e541c791e523be06842f1834906d6124ca454c8983be055483e91e9088e00141bc8867268202140aa90f3190b04848ab49e38542055483e91e123d2111c4f1815523ca0e541bc8863116a47a44cd8c8523ce3ca49fc4c8590c622d4616899b02aa073c0c186330312066c2e985d50cae31749a9932723d61b7c8f68275030d24ee0aa91e523d2479c479893a93c730b4a1f899a8543055483e91e123d2111c4cd8c2d000a40fc063838906f2219c9a082a11fa2026c4a28081091611cc0ef85a3287e0f12150cc2d1336067c018816f16c60a840c18a79185a266c0cf8021061a06124cbc19f287e05bc5b1896f830a0c3449bc2970041031e4cd8c2d02aa031c7e8819f0069031e4cd8c2d02aa026c4a18395071e47948ef81a106da05bc06389369137226c14dc29b0309226e01889e3113525b61e3838492b705fc20c80c292b315443a8493b8cb22622126d339052e265a0b4c24d02d124de04d89371286008c49d493f92de01c44ad4939927e25644a98938927f25b449f807b128925b6038895312d931fe0d0829d0309266e0aa81532375263e001940292e34c9c3a7463192e2263c4b786311311263e316862b12d925c64c7899b0c5e25c2636c5090a0e0db262fc7270e5a19e43a94c5586221dc2627c64d0caa2fc6112939e974315d409684ff09fa0db2170c2e10afa0db427e812c946f0dbc1f2836b0a0a15dc2a6848b025926561c18387067715d419d495380ea01cc4a949518a3e50024a4cb0b0e8520b60028003255918ce0b8829f02d910664168433067e30b40aa8153237625dc7e8841920fa18cc8f38c6d036e0bb40e5903f015a026c4a48951030a250c00280030312068402d86750bf6251a4a8c155185a054c8dd89771fa20e241c191e1072a47940d08c66927b05548f3907d1fa240fc056809b12a224f44a185fd0cea251a319cc55105a055420c907d0c6630b40a991bb039a31048f289771fa210cc31086250cae0f0c249899523c20e5421e91e32942103c81f83c1146d26560aa8153237647947e8800307060e1c0c2838909fe06242e983c711a2108c3da903f1327026c012463382aa17ac2f791e90886478a20cc155185a054c8dd8977105a10cc19f8bf523d218cc8f381cd188206140c48c6b132a264c8f1843b23c2))) (q (ReplayFast.packedGroup 6 0x478c8ef899b18d630b40cf8fd1033a066c0c480050006078c18b81b7039e073481f935307de016c0fb882d0132061c219830f01290c5e0f181550422478c8ef899b010231ac0e191e9185a06848f2819f03120a4c0018317207e0fbc416835f086621641c183c1117a169424885d30c4618ac31785ed130e25ac0fb8772862f055410891e323be266c0408c6b185a067c0d0831707d21074416843307810c5e6168171049302f403541e382aa08448f191df133631ac0e191e9185a067c0cd829320fa110c41683e907de40fc0e7849702e2189c2f682e90492078c059424980da157c4b8421182aa477c4cd808118d630b40cf8fd10342062414980030422479c2f782490c460fa4204841706be0f0481f885908be1ebc4c9907c8493055410891e7038647a44cd8c2d033a066c1498081036e073c0e6816726a60bc4124845f03ee0c5a124c155207e266c63581c323d230b40cf8fd1034247940cd818905263b9c7718151000a000c83e80ad0136251c01289410cb61ec43d787b50f762164468805906c2175416a828f0d0a4dd412443f388be0f8a108c99b18d605540e191e9185a067c7e881a123ca06740c48293000619649fc897f11a2233c3da93cb118e00941af836101320ff4253903f113606dc0b3860512e61cbc34391eb0d561aa433b8e0e838702044cd83f3030e0a4c0aa847f0422479c235907d08ba478c2338433185a067c7e88a7918d610845b091df06d60dbc25e81c2884302044cd829307e6061c23f846714f211ac0aa843320fa30b40cf8fd108ba478c10891e718d62d848ef845705c20e140e181a103360624002800307d210842ae855b207e24f404d81b700b50b861bf82e106d615541b6447f870e194432985f10b710fce4cd81f908310846616899b010217ac2e18c6b02aa067c7e881a123ca066c0c482931dce3b8c002800308661174235845723c641f40598497207e026c4a387bd004a077c10887b10f6a061c327934110f62344366831100fe4f1c1eb85d523da24dc180856708fe0fcc37386e50592214a24bcc2d052605540e7862307d2108c41691de8527266c0408c2d0526066c0d085a7092e17fe4cc94430ce5169e33a9443273d125e0aa8c2d13360a4c0cf8fd118d6195c0c481a123ca174c46880030f6a009404c92b70cd2125c2d38633207e026c2ff907c8c67073c211806d0c6605c22d3c099010230b453c815508661174235846712ae41f41b5836f0136070c81f8559039e01b224bcc2d0102266c0cf81a1000a05541e0843308ba478c1eb852122ad0f061c1838709fe0f1a149c99b03060894126c99b030606141868c2d02aa319c49c816e83d70894487899907050206616899b03d6020412681f718c109ae3a48724849b093461681eb1336067c4bb894f03090936616899b03d60204135824d03e63182126cc2d133607ac0cf8081049a07dc0c1426b985a266c4bb81ea849b30b44cd81eb033e02040aa9353049a0764053829b006107ae4cd8081185a29e41e081a1287e07dc0f981eb0bc231fc43141eb9336020461683c1287e07cc0fb81df02aa3f4413581eb052647a48f08657092e169c8f1843b1b420de224bc99b185a29e40aa91e72916126c24b849315ae25ec1b58c7f23be259c06145a7933630b40d085ef07c6186c0b643c182aa3f4413581eb052647a404091e10dd20f04410897d0876478c2f794a107c6102433985a7044a024a410c3c10dd20a4c4cd8c2d13320cdc19f819b044a253c0c043c18dd205548f28fd104d607ac14991e9133602048f08821062e478c21d897d06f2219c1e0886911f6254c0c3486798ba0de2410c081133630b453c81f703e61064410886398ce030a410c99b010207dc20c81f30dd205548f28fd104d607ac14991e923c230b441091e3087626244af85c913160a8c0b748218bde52842da83e3078210244bf895d016a17244a18981003a0aa44a646e982aa3f4413581eb052647a44cd808123c230b437488f3127610ec8f1831703ee07cc20c8c6702de4d4c2c3c297030910664cd893702fe106218bc631012e0c5c2c387730eea1eb62fa93588dd305548f2829323d2479c32c8fd104d607ac040897f0cde0894118809283d705540f591e708660a4c8f4808123c20de44318867116a23744cd8c2d02aa1ba48f281a1287e05b40b78c67030a07dc10f89388dd3266c9fc8e7d272d07ae2198155052647a47e8899b23c230b40f58657091a09ac1bc886711ba18d40ef943f25aa19ca135c99b010205548f08c2d14f20e241ca8c6b23ca2b5c633896283d705547e891e103d60e241ca8c6b0bc647920f5c43302aa47841bc886310ce31743d6887b12b61ba44cd8c2d17ce055414991e91fa20204037899b0006054c8f283c112fe260432d85c912ba009c49b829505e207dc4b4862d03d6260c4108311062e20ec4ba8955019a09aa374c15523c210cc8ef898f06f2218c45a8c2d052647a44cd808114f21b744b191e5078217542e7818902da05bc0e781c7054640fc06183ef03ee478c4b481810bde18b4374898292c70684a1f8c7f02da07dc10f80c292b730b4219899b010229e44ab836b06de122c28283c5034250fc2f0816f03ee31fc010816c92af00140aa83e9081e316a4a9cc2d1336055412c894f04ea47b487984d51aea31c48f586dd1207) (q (ReplayFast.packedGroup 6 0x2d643208b12932718a40a78149131e03cc4df84e308f62d6431f8b4a931f18a40a7814b1362138c23d8af10c7e2b9239bc5b106821c143a881490296262c57a87371e05262e079854b16b926260a4814b029a281c07989f8930b1df414a84fb16821bba391c629029e052409f814b029a2ce44e98d5d159e29046ad877b0a960a5427d86ef120e242440c84e31ab218fc6a1857108f622e2140c5b106821c143a8814f0292052c2dd834b029a1e843bc897f12fa2ce44e98d5d159e29042b9854b130a0a0410a821d0432083c58e8d5917221c8ca27939f0bb2176c3218d5b1a62350c27d801f090a01cca47428182962b3c2d883410e0a1d446ae854b05ba052459c8573060a0534520814f13a61de409f85bb069626241988de5126a242c99d86ad131635649cf85c50502356c2eb8d31090a13e4429428182962b3c2d883410e0a1d446ae854b02922ce42b9814d1482053c4e9877914f204fc35784fb1aa622e4378848508f61cc469882811a860dfc7a1498b827e3794476814d1482053c4e985b7068e121c27188530b8a13ec3808d5a9313052459c8573060a0534520814f13a61de42db8347027e0a441438295051a2e446798d5b196a261c6ac848713121c044b186ad0d92353499d8d5309d6399a4c4c5c50bba198c69888eb09f222e24c3c5bb069617649cf49858b620d0438287510292052c3d0897f12fa2b3c6ae82dd167215cc182814f13a61de42dd834b0c5219c46ac862d043a121c391814d1482053c4e98149167204fc1a5833903fe080c037898119e605fc5c8801d0522260e05187c90f3926060668287276e04ca4bfc14902961c34384889492fb05240a587070ff31fe459f497b88220fac1f283f3058e0daa43fc047056a1494437875710fd25d621d836d06de0e241f48e5527910dd61a583410296053c1ba40ad87060e1c1c484c5015925b64aa896c92e705140a084cf01ad25c63f1810692d70e349cd49699e46090c76149678ee239ac3ba49658b0204e24b1c2a30d3e1c0a25dc043000d12d625a84bb0259257e20783e492bb225c252495b82a6001a4abc0471e8125561c2848b070d254e09080d4929f19ec2f6872c929b17b433c87490e55252e2468672928f073c31784230c46267c312494587520e124a1c4432585250644083d68a9f153c1b68491174124fe20883e0927b0e941b6493b8be60f9a49cc4a3265e1c4a49bc5b50aee0f92075c0eb006123ce94f88dd272d216617b82bb274e04c2374c5b10b521ba429746e58b7616c421386e48f1f1e3c44747bd837a39ea374c7bd0dd210cc2879309099e39d23decef50dd20f641ee83f30dca2162374c7bd0dd123960a7814d00651ba63748e4e919f12c40408b26913705240a68d1916a6033453348678292053468f8b57019a29aa431c4d11afd216671c803d1c9d20b626782631afd20861c481890bc91ef60a7814901211ed60a781490e4b117c04846e980863a5a372c14f0296019a34acef9008e3a5a33ac7310511196e07287db15b50d3e18c831b069e0cb2329c2dd0e8518cea1182388c63129c0654587853e161a172c5c105ca0ba4312462f839e05c22dcc5230949154e1d8838283b726f406689a483af075c19f81da852f0a5c0b744e7806e00c427f84990259138e10e84870cc5125e14a84fb01ce2394051442189ce168c271441980e20c0409943df853208840bf81b2862f0a5437642e78a46128a170c50509fa0e12149c5a10b5a11c2126c3e508a2116c11485530a6108460e681c70185070e0e281cb018500164cd8005030630b4a34824c815b1284040d2fd06c10016149899b010229e40aa81c323d2001405682e7030e084417083870c620c442bf86d10ee90b8622c846905c204b41d2838484230844002841f06de155c18b42e7815a0b9c4cd4317800a30b41b580ad042205540e191e9133606848f2819d03360a4c30f86270b8217b40e6816723de4d4c0fb818704ea0c448f68e0f0eae1a94626899c815b055453c8c2d0102266c149800504220c5c8f181c323d2067c7e8819b20fa110c20c903f015a026c1ef441982aa29e4616808105260014108831723c631ac0e78423092e05c4313836f0bda102617489d487bf055483e81c323d229e4616808113360a4c0028211062e478c2218c6b033e3f440c48943128e1ef44a283a30c5a11c42c1894a862f103c2f7836b06de170c30f8623074a0e8c2ab8695039a04b43a7845b0e360f7a108cc2d000a266c6358155038647a40cf8fd1034247940c4800323ce4fe446887b5004a026410891e3062e41f404d903f10ae02fc97f431782aa08448f180030312266c0408c6b185a067c7e881c323d206848f291e727f223443da80250132117c04982e783ee1062108c0030312266c0408c6b02aa30b40cf8fd1038647a40d091e523ce4fe446887b5004a026446788c7000a0a4c32c897f07460f2410882e7207e0fd44c28607085a06dc2ae896485cf30b44cd81e3126e072c0b882e700c908461e480030312266c0408c6b02aa30b40cf8fd1038647a40d091e523ce4fe446887b5004a233c46e8005052619644bf83a320fa110c49d939708e2077c49f41e383ee023c1878186800b266c6358155038647a4616819f1fa206848f2818923be08448f1800523ce4fe4a1e805ba7962342002c1550422) (ReplayFast.packedGroup 6 0x190433840f783de03cc318814f029226fc137813f02960d042dd85b1069603dc10a820f043a04f45898b5909a619c44ea86290c8619045a18b4b0f42317c242856f0ea21d844c58e6681ef07bc0798631029e05244df82cf131209bc2db813f1bca2b6c49387db134a2d0c1ae8b1b01ee2d6c32f867f0d3a262c341c74316b903de0f780f302920d7458d8989029e26fc09f8631059e2b6c3ed8331134a2d0c4ea8b591066379444e892701ee29e41a085b10d061d4c33f86a1169e15144f1435d827e07bc0798631059e2b6c3ed898906ba03a24f1c0e9022e12cc00b940e8d0707bc16780f304de05240a583410696262c5ae88bb0e861a0c2fe8b1b03a604f24eac5bb0696176c9cf49a5803e03a2318c1490efe1df45ac898716b50d760a481ef01e60d042dd85b106960d743bf877b16b20fe45ae435d83de05240798a791312053c4df80f7002e001c430801f168608ec167826f0b6e04fc0a585bb0b620cc4419811704ae18c45a7835d06ca3cec21385f52756130a318c14b029a18c218bc4cf094907be0a583410b6205340f78af50ea60c5c4cec69d0d36032a4c7c01d043231da18bc5b10682052c0f78af50ea21d4c18b8719275523fe00a83c4862f052c1a585bb03de2bd44c48af3052a13ec18b939f15e216c41a087510ea619e439685f10d033c1c77f86591e050c5e0a58af30efa16c41a087510ea619fc0a48a8d05ee053c4d8813f0b760d2c2e28e6b0de219c44858af1043a379416682cb154e2aec0e985e0850316a419c87191022259a0f7c14902962a3417b814f136226242dd872f05a20a04579829509f623fc39383170b8a07bc10a820f043a2a9c5588af10c82513a0f7c72f0e4e13ec14a877b0296053c4d88149151a16a409f83391bca212448588ed103e1bbc35687750c52263c99a8af10c7e19045728ab100e607ba18bc72f052a13ec47f87270ef6052c0a789b10b5204fc2dd834b06724e7c578821d090e3794198890b042e0c5c37793350d5a18a43ba4317924e052c1a585bb273e2bc4397872704de05242d885c715b20c5c3a087450dbe1a042a38f7115d6095c33d836526c21caa18bc14b069616ec9cf8af10b8e2b64485814f1362121c27d82950ef60524546813f0bf6095c18b859f0e770494072431789f616dc2d4814b0b7616c419c873b0a860c5c57586ad06ca1dd421383bd08ba24ea47fc77b0296053c4d88149151a09bc2d4813f0b760d2c19c8f7511fe1dc43d08573133a17149cf8af1043a19649bc499d8292052c54685730ef6053c4d8813f133a2bc410e84871bca214c485873b0de126760a4814b151a15cc3bd814f136204fc2dd834b0ce218a43b0892f126624d49c38de50de2083c39d8ab11172190c23d8ae491ff1dec0a5814f136209bc0a4813f0b761ab44ce85c50dde23fc48593731bca0854107821d154e2ac4578944f0c8218a43ae87a0933b1ab41378f750ef6052c0a789b1027e16ec1a5939f1ed62bc410e85c90bfa379454f8aa712161bb42de867f1bee2aea140c2d10ef61cbc0a4814b151a0bdc0a789b1131209bc2db8347027e16ec1a582810e4e1e847ba899d273e1c043818f6b15e21ab433f8659043a1d74496893527e637943a1828d0a862aec4cfc69f15d52676137814b029e26c439a8e31003e007456c85dd153d1cd60a7814d11ca177401847238072007471842818e5e16dc2d4834706720a043ba87710dfe17c433c872a850305240a58a8d13121b1c56080cd1ce909be2d4814b06721c14140877104de1b1c36285230e46262439a80f315da2b040698e748e6b05245928b5101a239d2391c149029a16c41a087050ea2053c09f814b0b760d2c59c89d31aba2b3c5208d5319e61dec2a582dd01a613bc2b6828705fa3a1c3988e8d0de64e7c6ac821d090e214a289c14902961c8a137c2810b620d0438287510292052c13785130e47040407d870b1525144e38285a906721dc43568773029e052c4cd87230a26264c07a89af090e11ec568863f1591144e39b84fb052a16c41a087050ea21fe43bd851d0a26053c09f814b0b760d2c4c288b90b8a24249cf86ed0e6a214c4cb80f5135e08745684997829e05244db821d16751c8e2d883410e0a1d443fc87370b520ce43b986290ee21ab44cb8722933705240a58b3d01ea2b4a3fcc14902961fe24cbc14f0296264c07a8301135e2abc243864115a1264e0a78149136e121c23d8b3b0c7e2cca39bc149029605344fa80f513fd1c8e18e831b064214742898149027e052c2dd834b09f6261445c85c5121223ac9cf86ed0e62198459d80f515a109be38285a906720a043b986290ee21ab42d883410ea2053c0a4813f0b760d2c0a6826f273e241c39b8b3913a635745208d5b1ab21dec16e829509f6087424387230fc2379409180e48e6f053c0a4813f05620acc4c480f316b62d744df873716b1241e0a7813f029605345678af515e626c44fc8af105620acc39bc77b052a13ec10e84871bca1c8e48588ed0dda1cc4330426f8e0a16a419c82810ee21ab43b985b106821d440a4814b0b8a1c8c15a82b105661cdc137879b95e603cc5ad426f93121ab40a7813f02961df414a84fb0dde23fc483890b0f3620646f28993130a265c07985710ada04944d88ae515da09bc107864b0da22ab24cbc629029e05244df84e3041e)))) (q (q (ReplayFast.packedGroup 6 0x7456285dd153105de0a7814b01ee03d44d780c515a2121c10e8149012a1e843bc81270ace1cdc13785b7068e04fc1a085b10c521d8449889331032198c2e281d30ea21fe429e88b909f6266c0bb870283a70d042d885f118bd05de33f892d27e624cc09f814b0a7a1d0c45c82d709ea2ad434f8aca818b05240a580950f421de4093814f01ee03d44d785670e6e09bc2dd834b029a19c49cf86290b8a0efc3b087f90e4e24bc49989350a7a3dd49c380c51336261c2eb8723153103160a7814b135e04fc14a84fb0de222e439e847b1bca2b241078643155d0256093814f029603dc07a89af0ace09bc2db8347029204fc2dd834b018a2b44338835d0c7e18e41df8aaf159202541a887f9041e01c423d8e5b1cd21dec3b28e6b1cca1bfc730899b0dc21b8c10640c5824e052c07b80f50e6e09bc2db85a9068e0ce4062817703a6266c3638abd019a3a4c3b2887483a718a40a7814b01ea26bc5578071090e08743bf80ff0ace1cdc53c813f09f6074c45c884f0b3e209447587f5073a07c4331841901461724066817b002e1e620e9c14b068216c429e8ad509a61d420bbc0f701ea052c09385a9067205da062c12701ee03d42d4814b067203140bbc7750ee61ab40bb899b03a614f456a84d38e320d420e9c0f70e6e13ec14a814f029603d44d78487043a1dfc0938567027e0d042d8834b130a214c45c85c912122a64376867f0ea61fe455482d703a62ad20bbc5a906721dd40a7814b01ea26bc243821d0efe159c39b8347027e0d042d8834b0d8e1b1455e8acd019a0a1c74384ef1d16196474186f30ea63a34a2487f8818b053c0a580f5135e121c3bf85670e6e04fc31486470c962b24039835102ee266c36386c5157a2b3406684ef018905de27d817686a3052c1a085b10a7a14e456a8acb03df29cc3a94177829e052c4d78487043a1dfc2db813f0b7622e4427859f11d622241ce8663089e028c2e285c706e200541e28ac4824f053c0a580f701ea26bc07f873704de29e40a4831d060a049c091830105fa1e845578abd06ba1b1c568899b090e125c00e801726322a64405817f02ee134c76f8765140d03de0a4814b01ee2ce439d8d5903de0c1418087a106ba315a0f7c14b01ee2b3c0a48b390b760d2c39d8d590ce20efc63782dd0a9618a40a68a4103de356c27d829506a2053c4e9826f027e23343d085730ec224cc49a88b91bca11ec1078d430c86315a466c5bb069619c40a789d302922ce409f835d0c7e315c6a1820f0ae211ec42948c58ae623121dfc3410b620efa39dc14d01ee29040f78d5b09f60a541a8814b159e053c4e98149167204fc1a085b106960874243865b18de1d443a9873b02560b5416c810f196a2fbc473801d03a62e4239dc1491672052c18282810f4104ae0958487043a214c19881110f96085c3f9812101c904ae10e812a8cb7087427d829505ba1cec095c12b024a196a39dc2dd0a96121c10e84fb052a214c09187de83df0d4407b814d1482052c567814f13a6052459c826f0b6e0d1c09f83410b6227d40f78291050e0a345c88cf3196a261c3638d590f42121c2b9873b0ea61bfc32f8c6f0d5a34c42a584f911bd1cee0a68a4102962b3c0a48b39027e19fc34f869d1a9a31bc2a284f512910d4607b8149167209bc0a583410b621de43bd8e0b0f4231bc38c835083df03dc53889f503de0534520814b159e053c4e98149167209bc2db8347027e0d042d8834b06624e6456d87cb042e299c9f9880f1a621cec5c8801d119a35344c187530e0631bc2e285d70a9622ec0cc8d5902ae121c2fe80a517de01240ee473b81ee29c44fa81ef029e274c13789870e76121c6ac4a7182922ce40a5830505fa1e843638cf293eb052c07b8acf02922ce41a085b105aa0b7465a89f518dd1cee0a68a4102962b3c0a789d302922ce42db813f06624e6410b93f314ce34c432f89831a9a151427a873b10a5299e10b84f91349260e33f869b18de152c3a141ef829e274c10c821d1722261c6ac40f784de053c0a4813f029626240f780f3059e26fc07b858b0b2e163c27a84ef09f213ec5a78b5116862d6c31886c50f421a0c4b38de50432087458089d516b1259e2db814905220a345808b1b0d3e197a341c5b7068e052449a89270ebe1ab437f867f0d361a0a362c5b70b520d1c19c86c510eb259c37f46318292052c17982f9164a179e36387a081ef05240f780f3029e26fc1678989027e052c07b8b01003a086414886310f42260c5ac877f090e263c1798b250d8e2d6c2e488e70522086400e814902960d041a58049009e04f407481dd0fba055c2f38874931f0a444c74983829e05244df813f0b760d2c338863f06ba2d2c04a8b1308f62bec17a8dfb130518c64c48291029e052407989bf059e04fc3bc82f9131d03de0a481ef01e6053c4df898904de04fc0a583410b6218c407b831b050e0a541468b2516b62c6c4c38b59090e1b1c3d0875b0d5a1b245a8856b0ebe24cc45c898b13eb1a743a9475b8292052c07986c70f42053c4df8487059e16dc1a3813f13921c049f4898b16ba1c9c2e2867f1f061d0c4918925103222e43ad84e28d8f16dc2d483390d8e259c9f440f783de03cc0a4826f029603dc17a82f305f22c4c59287a102fe134c4fa8a07868e0ce413c49f58eca3c42269c34b067207fa1aec5bb0696) (q (ReplayFast.packedGroup 6 0x24b449893730a7a0b449f98819109e1d0c33184fb0cfe17143818a9083df049c314820d029603dc04a8101029e052407d89a7018a2a3c243877f027e0d042d881dd03de138c47588b90a7a14e45498a890ea21d4c38c8a7283df03dc04a810101f60774093820d0296053c0a489a7018a2a3c243877f020609bc2db8347027e0d042d885c503de1ab43b287511eea2a4c29e82d10bfa2144458813d27e64e1c3a1867f0e062a442e485bd14ee37dc53e41ef8b8a052c0a4814d13e216dc2d48347068216c419c87710e0217c4548829506a20efc29e8539152607bc54443bf83ba052c0a78149134e121c3bf814d13e204fc1aecb7511610d460a5814f0292269c0a689f102ef29e41404127841a052c07b80950202053c0a480fb134e03145478487043a1dfc0a689f104de16dc1a383410b7616c40938753152614f416881770f421c9c17c8f751ef617ec3158a85150e0d4427a84ef09f213ec5448a8b15062a441b286ff0d82109c1ed85c286a305240a6814b13e216dc09f884f10a64dcc14382950ebe29fc54886ad27d105de0a580f7012a04040a480fb02ee29f42d883410ea62a4c168853d041a053c4d380c5151e121c10e877f029a27c413785a9027e16ec1a583390eea1dcc0ee867b0e56214445985f527e61f243a285fb0bfa2a1409e842d03aa01240b380a5003a29da0bbc095029203dc08080fb029616c41a0875315260b4429e820d029e269c0628a8f090e08743bf814d13e216a409f8339051a05dc3ba86ad03ba22c4429938705e616f453f86c7152107760a58149029a27c427784fb15161b14548417781ee02540808149029a052c07d89f1051a16c41a0875315260b4429e820d029e269c0628a8f090e08743bf826f14f204fc3d0872705f23e04429868709de4cca093c20d029603dc04a8101029e052407d89a7018a2a3c243821d0efe05344f8826f027e19fc0938a930a7a0b443a18925117213d427784fb15122a2c548869f0d8a29f43d0828d0b31049e33f820d029603dc04a8101029e052407d89a7018a2a3c243877f029a27c409f81270d3a1a845488a89052a13ec29c88b1270e1bc42e28680824f16c41a08751041a052c07b80950202053c0a480fb134e0314547821d0efe05344f8826f027e16ec1a5833914fa0b2c14681270f42317c17c85f5066237943e589350ec218b453d820300de1fcc024842d03b22a14029813c824f052c2d883410ea2053438c8a730195031607b809501f604040a4814b0b760d2c33880c50aca158c3d0863f150d031607b8095020203ec0bb80c50292052c2dd834b0ce20efc54982d10a7a1dec0a789a7029a27c413785b7068e04fc45c859f124a1f843a1867f024e2a0c00f81dd1522261c37f80391c621d9439341dd829205340a589f1052a03a2093c1770292052c0a789a7029a27c409389d5152229dc14a801d01d105de0a4814d029627c427c84fb1506049c54840c5812a052407b810101f6052c2dd834b0ce20efc54982d10ef618a40a789a7029a27c4137813f0b1a11ec2428a87150605dc32181270f4229ec54882f9041e0a549bc409581ee09bc0a78149027e052c1a085bb0b620d2c39b8095150226dc0ee80c513360a541a8858d090e11ec59d8b330ce205dc32183f90c521e8458787f90606083c16e937886a3077407b8737018a266c27d814902960254540853f027e08342cf829501f2053c4db8a79046a0a0600b8d3e846b1f84074420d8a3203da0ccc14906fe117459785c71ea105de2dd834b0c7e19c2062c1dd0292025407b814b02ee066406285610aca2cdc36287a083bb052404a826f02960d042d887790ef6382c3d08b3f05021d4a0ccc149012a052c54080f70e6e16dc1a384f509de13e459a8b37165e1b143d08127132e06640ee87010e06258c364869b162e2c7c3fc82d7051a0bfc47741dd824e265c0a48b3b02ee053c4db834b067217142ee8aff003a0a4405287c70f96203c47581970cc605cc314862d03fe2c3a0ccc149029e26dc0a58a810b7616c402480510fda2cc2093c5bb0696049a0bbc149029e26dc2dd834b090e121459d8b2f024f175c9cf40c581ee05240a58095150214fc0a789b70e6e04fc2dd834b117221442cf892510264cdc9bf87e1018a2cec9cf89870bae2bfc59782911349031607b81490296025454080f90a7e053c4db873704de16dc1a383410b7616c432b821d018a19fc3a987030ff2171445d85fb0bfa2cc409e8127166a05dc58b828d046a269402487ed165d05de0a4814b15020b740bb8049090505de1a085bb0b620d2c0ee843102ce0d942f141278292053c4db814b15020d041a5868709da2c5c02481dd02ae059c57f801d05220662062c149029e26dc0a58a8114f20d042d88653167e1d4c34d869d166a2c5c14682d5134a278a04ac0f702960d042d8814d024e1d4c04a899d133502560a580f701ea03145688567029202543d087790b620d0409387530cfe1d4462f85f50e6e0a5427d820d02ee1a02106c6dd029e052c4d78ad1090e04fc2dd85b10b8a177c3788909117214ec29c8ac725522b2a093c177029e052c07b80f5135e03145688487043a052404a87a10ef2049c2b3873704de04fc3fc87270a7a3dd47bd86591ed608344cd829509f6214c45c873d12121bc2106c14f029626bc39a8e31003e) (ReplayFast.packedGroup 6 0x15cc0958d59069e171433986290bd6196c6a1890f18ae204410780710f3a260441184d303e205cc13c465b827e3a5c0a48b39029e274c0a68a41065613743be84fb02be03c40a58095021e25342ef87a1060a04ac6ac8573065a17e423d8073022208545f786190b32152c45c89250e8d04463ce88530f920444050410f829a290419584dd09f61df40af80f1029e274c0a48b391d2e025409f814b068216c40878d590cb604ac6ae83050e9e194e20c87a0821f052459c8e97012a16a40a58339021e0c1418087a118ae19042cbc77313661dd2087c14d14820cac26e84fb0efa057c19680f1029e274c04a85f9027e052c2dd834b069e1714339810f1bca198c4938bef009e390c03686170b32130e2a58746821f0534520832b09ba13ec3be832d01e2053c4e9814916723a5c04a85f9027e052c10a820f17de315c087861b0c82166469d87a10a961d1c240857316150d3e3be85f911e21bc46ae890b0c32379410a8bee8657057c19680f1029e274c0a68a411d2e02542fc85b7068e04fc538832b1c121c0c2e2873d1ab222bc2eb8b9100720074715432b9d2e29c40af832d01e2053c4e9814d1482052459c80950bf204fc0a5894d0bbe1e843bc832b1ab208740958de50b1e13d44938d4d0e8e1a6c6ae432b8292052c74b8095129a177c32987a082bf0cb4078814f13a60534520814916723a5c04a85f9027e052c1958287052a0a3426984dd196a1b1c3d0857302be1a7434f85991a9a152c27a8747106a2494027805111722fbc12b84870c3635620afc14d14820a5426e828709a60a445c88329012a16dc1a383410b6222bc3c28d590e9e057c2cc432d829a290404a85b7068216c433f834f1aba1d3c1968287052a134c3c284dc865b053c4e9832d17de0854078814d14823a5c09f84c30b2e163c27d890109ba20cc5388330898716c433f814f13a60cb45f7814d14823a5c2db8149029623e469887430a92151412b8d4d06ca130a3a1c14f13a60534520832d17de23e4698804f042a19fc078814916723a5c2db813f12021e2c3f78833003a1f6c5c880e50cbe048c26e877d06610d3e0a789d3065a2fbc0278215029a29040a48b391d2e152c3a184dd09f60a5446b8123069d1d0e33f814f13a60cb45f7821502be35643bd80f1029a290474b85b7068e04fc3818a71115e175c5c88d310522299c198432d8cfe03c40a789d3029a29040a48b391d2e02542db8347021e16643bd854b0cc60ca410c821d17223564457861b09ba34ec27d848100a20cb448287ef024a1f6c0724663821e16642a5814f13a6052459c80950bf216a42dd815f1ab2186c69d848100a2198c3e488850142100c037807100e60f2462b8d430c8611c2331c14f13a60254087859902be356430d8d3b01e21fc408b415f8a961dec078814f13a60534520814916723a5c04a85f90b6e0d1c09f814b0cb6121c26e870314e2171470388eb11da20643e58de50cc60a1c5c884d30cbe1b1c69887a109f215cc459410f81e2053c4e980950c3218746ac8d3b00a2152408787f10659043e0a789d3090e087404a85f90b5216ec3e4888510321fcc201866100de110c1e4862908e2350a078ce9702922ce4078814f13a60534520809506460c9416c810f05aa0b745f78cb51aba18646ac8743003a057c5c8867f1bed1d0e0a789d3090e053452080950bf216dc05288e70f9613d427d88eb1a9a137433285c512c5057e5f780950c2632d40a789d3029a290453c801d002e2e4498c81670ffe057c2e186971d7d1cfe3a3848116151cf610e84870f491cee0a5814f13622b3c74b8095042a087455386190d411cd630b897c8e5b121c48f8e068e47120402888511106100a323ce970e1602544a6867f0bf205240a5814d0bbe1e844ce814902962a041828567029e26bc39b85b7068e05343fc897d0a7a1cfc48d892326e620643af87610d5a18a438085c51c0e2b442ec85d70c8e2a62385c095129a19fc74b85f90b6e0d1c0a781490296053407d8101134e27c42ef87a10e1a159417c86e315260b443a0891b12464dcc40c875f0ec21ab431487010b8a381c54785d90bae191c53b46e3829a052c4ce46e18292052c74b8095129a177c3d08a8d05ee262433f813f056225fc15a869d15760a349cc9377048d1a860a4814b15e203cc5ac45fd8292052c74b85a906721dc43d085b7068e1c044c48095029e053433385d90bae00e434085fd003a008c4ec46818292052c54f80f31601194e2fd86528cc7007414880a5021e3792329c5b7068e1c040a789d3029a290404a86670bb2175c5c88647807200742fece311c5e1d5c71345fb8b760d2c33b86f312c219ca2efc5a906721dcc3b885bd8bd6204226ece9709ba356a2ccce970292052c44a44ed85f21d7a271d2df02f513760a4814b0f35134e74b8149029633cc58f80f51579120e1219329094110b604a85ed0e561cb420cc5ed25b50fe639587270cf62f121edc43325710efe10e866086a30874243892a84df13ec9f3420d8eae1af20f7c5ef082e0f9204ac0951d2d074e0d4816c824f1bcc2ef40f797320f52071c0e30e161c245af40e389ba2ce2062c0e3066102562db8347029e052409f814b068216c40a6826f01ee025408080fb13e2269c0628a8f0efe0874243820d024e18a40f787a103a60be43a887611526))) (q (ReplayFast.packedGroup 6 0x29e409f83410b62049438282b10e9e177c3d087790dc2137414a879d0f920a040514125829a052c07889f9029e26c40928acf1d2e05245468a7901fa005c137d31914f216fa092c13304f2052c0788acf02922a3417b814f136202542db8347027e028c3e5812504de137437f82571392253455d8e0b05960cc2137c14b029e03c44d8827902922a340a689f9068e0ce424b80cd04f62b02092c14b029e03c44d8827901461f0c9b987cb159e052454682f7029a27e474b86ad04de137424b80cd019e04945608aed0ebe1b443d0426f8266052c0788acf02922a3417b8095027e095c1378331059a0b2c5538abb0c260cac088426f82963a5c04a81490ef2194c7054257829a052c07889f9050e0a345608abb0d8e0442099c279029603c45678e9702922a3407e82f7029e26c42cc826f0b12151c2a1825715d60acc09987a10e4e0cb421680a30f86100c9b98b92885b05340a589f9029e26c453c801f002e2b64a0783651e75100e13782b3029603c4567859905a21dec0a48a8d05ee05344fc80950bf216dc1a3813f0f8a1f2c9f983310e820a5433f86ff09b90cb60a4814b01e22a340a789b106960ce403780711562080c078814b02922a340a789b100e62b940388ab11d2e04cc3d0826f056609e456780950bf218a432188c518a21a82099c14b029203c4546814f136216a419c832d15ca04cc0388ab10c962f143b9867b085904ce078814b065a2b942cc826f0a862bac0a48e970a8e095c2c48acf05a21dec13c8a8d05ee05344fc814f136204fc4c08ac10d8e137414a879d06621f243fb80a30266005400f80cf15b22bb41bf8e04865b052c078859904de150c57581491d2e151c12b8589159e0b443bd8279151a0bdc0a689f9029e26c409f807313022b0436384dd052a1e743e4888b0146028400a801f00922b646ff8e0507920dc422642b38b3205240a580f1159e3a5c04a85a906721c1438487330f421dcc3b885eb10223c2a137c14b01e22b3c2cc82d10ef609e40a48a8d05ee05344fc814f13623a5c09f82b30e121e8408b8ae500e615c44c0826f15821b1c26e41178e0a16a419c814902963a5c2cc80f1159e1c243d087710d5a1dcc31481170c8a241c195c6bf0b850ace0a580f1159e0b443bd827902922a3417b814d13f23a5c04a85f90b6e0d1c09f87451236249449393731bca0a1c14a828d1582137455d86c70f4215cc3af88b90d5a13d44cf86fe84f3052c0788acf02922a3417b814d13f2053c4d88e97012a17e42db813f0b361644240848708f6095c3508ae50c36183430b85991552045c3a289271bca0a441438295153e2b0426e85d91715045e74b85a90292052c19c87050e12043e3d0863f0ee503c674b80950bf20524078898901e6045c13c810f06360acc31884dd09f60cac2cc898b117624843ed80e91d2e03c40798149029e26fc4c4811704f2043c18d80950bf20acc195898b0b3222ec4928a671686248c40c82f516260bcc5928015003a2c041ef85c50bb6381c350432b9d2e03c44c480f3022e09e4087863109ba13ec0a4814b05f21e8417a8b1305e62c940a789bf059e02542fc85a9027e16ec19586a1090e0cb409e861d168e01442a4844911d61f2c44388b90142100c220806f07922d2c32584708893053c0a489bf090e0d2c19c8665077e17243148b01069f05fc0ff432d890e013c0e0881b102e1f2c47180a50cca005400e85c507be2c02195c149029e26fc0a586170c322d1c03680511c7109e60a781491d2e03c407989bf012a052c3bf877b0d422d7430b8619168e01b40288df8822f053c0a48e9701e203cc4df80950b52052c19c8215041e087409e8b130d42183c30c81170c821dcc3ba815f8cf61caa08bc14f02923a5c07880f3137e087435080950296085409e861b168e18644c58599059e17e407188bb124a20cc08b410f82923a5c07880f3059e262409f814b068216c4087858b0b1e13bc27a84fb09f22d445a784dd16861b144b387a11bca1a0c382897f0d361d3a087c1491d2e03c40798989012a17e40a5810f050e0a541468b2509ba2c6c36387a1022216644c5872712fe22ec492891b26e6057c2b58b510d9217f43ad86a082bf053c0a48e9701e203cc4df813f1172121c3af86a10d5a17f2088c0950b6e0d042d889c90d3a253c3a7410f829e052474b80f101e626fc1678989012a17e42db813f029616ec3ce8de527320cc440c8927266e085c5338b43021e263c088815f10a6262c2a4854504ae03a45a78617002a0d9435083c70b8a1cf20afce9701e203cc0a48b011686053c4df82cf012a17e42dd834b0b12057c33086a10bb619cc13c85990e8a038c31f864115f62d2a13cc14f02923a5c07880f3137e02540a58619120204f20afc06f02923a5c07880f3012a16a40a585bb067218a42248b4b08e211cc2f7837f16a215ac3d087730eea19ec095c4190e55044609f80f1059e4e640878de5124e1e7440c87c9029e052474b80f3137e02542fc85a902960ce408880a10b12013c028813d04ae187430d85990d421d141df870501c618a43b9410f829e052474b80f101e626fc16780950bf2052c240848704ae1a8430d813d009e18da078ce97012a0d1c0a78149027e052c2dd834b0672053459c8a4113a603c4196815f065613743be84fb021e25342ef87a1060a) (q (ReplayFast.packedGroup 6 0x53c4db813f0b8a176c0924111803e12141ae40e380e205240a58a810a7e053c4db80731d2e1cdc14a84fb0efa02542fc813f01c604442e28117024b1cb459d41178b520ce43338596822305240a789b70b6e04fc2dd834b02222cec33980f10c52264c3208b33109e167c58788890fc208d403a844f134a00541b883c5165d04462fc85a9027e0ce41a886290b2d038e0a48e9700e21cdc03980950bf216a419c858d0a36158c2b08b33166e038c0788b3b02221dd43b986cb0bda04aa088c149029e26dc14a84fb0b6e16ec3148199077e23ac4768a67046a23fc59740f18b760d2c31f867281c705242b08b370b1a17e42d483390b8a038c3328b3b0cce1dd43b986cb26a9038e0a4851d02962a0429f85f9068216c447193f301c322ec3fc84190e9d01ce0388e97012a17e42db8347029e052409f814b029a01cc07a853f01f626dc4ff8b3d01c603c432f8703115e2cbc2e280e1167613e43bf8e0711d6299c45c82870aca179c26940f181c601c474b807301ea052407d8b3d0a7e02542fc814b0b760d2c33f894d0bbe1b8c3d087f90aca25f416e874712364dcc078831d132e1d842ec86290ce503c633f80731d2e01c407d80f502922cf437187f905ba14fc04a85f90e8e248c40c891b26e6052c4a685df0f4225f42b280e3029e26dc2db834701e20c6c3af86ad0e0217142ec80e10cca2cea078c67f00e63a5c03880fb01ea052459e86e30ff20b7429f80950bf21d1c4938925029625342ef87a10ef2038c09f8de501e20bfc26940f18ef205240a689ff029e26dc2db8347027e0d2c19c8a671bca2cbc18185dd161e1c040bf867712c207fa071c0711d2e01cc07a814901f62cf40a689ff029e26dc04a814b15fe0074071894d0bbe1b8c3d0897d13ce38c2071ce9700e201cc07d814d029203d44ff814f136e007410c8b3d012a17e42db834702961bfc38180e101e202940278051027a2cc430e86150b861fe435f86c30d8219ec07184f31d2503c60a4814f136e0d1c2db870301c217140a689ff003a086414887c70f961f6c47586651676175c08b8b2e81c3121c2428b3b0bae2cba039c0711d2e02542fc85b7068e053c0a581110c8e1c0c03980f10e6e26bc0708125090e121456885d7158904960a7814b135e2a6400e8219024a028a070c14f029626bc54c801d0522052454083470b6e1c0c2e285f9024204a45688e0711d6085c0704129829e05342eb80391c2104960a7814b135e2a6400e821905220d1c2db87030b8a1f1c3e587db11d6199456885d7158a045e27c80e881e30d1c2db80710c8e1c0c2e280f10d5a3a5c04a814f0292052c0a68101134e27c408b8a770522086400e8125151e175c33380391506389c27c84850252204c0cb81331862028a099c1730292052c1a5833900de079c1028a7a8253052c0a78149134e12140a689f109f216a42dd87cb108e028c1cf806f06e2111c2398a86824b05240a6814b1d2e01c408089f1029e269c00e80950bf2381c47088eb26e604940ee87a10e1a13b2092c217052203a2039ce9700e204441a385b70c8e1c0c2e280950bf201cc32f812514f2053c0a4813f02961cdc4d78a8115a22b1407f85670efe08742438e0709f2007c47587cb108e22e405283a10a7614e40089302824b0d1c2db80710c8e1c0c2e28e97012a17e453c814f029204fc0a5814d020604044d389f1151e2a0c3bf821d090e381c27c801f11d620643e58847014a0e84008800710c2045c459853b283d045e0388e970292052c2b285610f421b1454541118292052c4cd8101152103c603885b7068e191c37f407380e216dc1a3814b00e62b4c32388ae80e701c474b85b7068e05240a5810115221c2c45740719d2e02542db8347029e052c0788acf136201c410c821d153e1a8403984dd115e17642fd870080e7025407880711d2e052c567814f13620874350807304322a7c1078ab106520524546814d13f20ce427d811101ce03344558ac0822303c4038873b0b32052c0a789b1042a2a9c04a8e97159e0874350861b15c2151c2408325065e052454685f9027e1f643ed93f311621d142b8811715c9027e0908129013b33ac07340738296053c4d88219153e083c5588215154e05344fc83470b760d2c00a801f013e027456c85db036a06cc33981cf03f638ca038c149029603c4546814d13f2053c4d88acf1d2e04cc092806f024201c40398ab115ca100c12b832305962aec08884dd09f6039404a814b01e204cc092806f02922a340a789b100e22ac40398ae508062b3c12b82cb1576044426e8e97059a2a9c30c86a10f420ac4094827905ee17e43eb87dd26e6206415986650b921a0212bc14902963a5c0788133024a01bc546814f136201c4558807315ca100c3d08779056204a40908acf05ee05344fc85b7068e04fc196842d09ba095c4248adb26e61f6c3af80e70d5a13d437f869b15d510b627d82951099100e1a583390c96080a196c14b01e20524546814f13623a5c56780fd029a05dc4fc42b382960d2c19c875f0ec21ac43148ac102fe0812158c14b029e03c44d88149151a049474b812102662b3c07e82f7029a27e404a8a79027e0d042d8870505621d3c2ef87a10ef21b8426e84fb052a2b6c3ed828101cd04960998279029603c45678e9702922a3407e82f7029a27e40a789b1012a) (ReplayFast.packedGroup 6 0x1c400e80fb0202028c3d080e100e616242c68563150e027c54982d10e8a248c40c80e30ee61dd42f6815e81c7052c0a78149134e18a431f83bf151d027e0a4814b1d2e028c3d0809508320d042d8809e81c30d042d887050a26027e2ef874e80e705240a58e9701461e840398071003a03ec0a6810113e213ec0a789a70efa02542fc85a9027e0ce4070831905ea29ec07c809f15261d1449288b90902121c23d8a85151e2a1c306864107f21dca04fc09500e61df474b8071003a03ec0808149029a052c4f884fb01c20c6405187a105e629fc17a8a7b01f203c440e831d029e269c2fc813f06960ce404f88b3103203d4542810f027a186454783510222038a087c053038103d604f85f90292052c30b80f5151d03e60a4814b068216c429e853b0a722a4c5428a890c221064539874e81eb052c0a78149134e0d2c19c81110cc2038e53b8629069d03860a4814b1d2e028c3d0807300e2007407d814d020227c427d814f134e1df404a85f90b520ce407088ed01c604f4166821501e2164429e853b15262a1430b8a8f0cc218a420c877281e3249c2fc8149027e052c2cf8745013e2a4a071c14b029e05244d3813f01c6167c2408487150a186c54740e38292052c07840e180e63a5c038801d01f605240a6814b020227c414a814f134e1df404a813f01c604f407080f18a7a14ec549861d1509038674b814b029201c400e8101027e01cc3be80fb029e269c0a689f1052a038c09e80a30f4213ec04a85f90b520ce40708a930c26186454783510c524b6c3b940e3859a08546f240e180e63a5c038801d01f605240a6814b020227c414a84fb029e269c3be80950bf204fc16887451bca249410e821511722a3c09e84810c362a12051c0731d2e01c400e80fb029205340a5810113e20a5427d814f134e1df404a85f9027e1c342b282f901462a4c29e82d10e8a249449388b91bca12042438215150a2a3c30d813c8147007417c80710aca1c340398e9701f605240a6814b020227c414a814f134e1df404a85f90b6e04fc2dd80a30a7614e45428a890c2e1874547813d043a0b3439e8de50b8a171c49a8a830ec21d7c1b2862b0d5e0ef4543837f1515028e04a8e9700e2007407d8101013e0be42b2870d00e605240a6814b13e213ec3be813f109e4dcc3af86ad0d5e2a2c2db85a909c1027e0a5814f0292269c2408487150a185c547401d80e205240a58e97012a00744a6809f01ea177c3d08565029e26dc29f80730e6e13ec3be85f9027e028c2908722814701c474b809f01ea05240a58095003a25342ef87a10aca053c4db80f90a7e01cc39b829509f61df459880a3022e05240a789b7027e2cec243835c814b03a4259937f0fb1028e0a4814f02ee26da04fc0711d2e05240a58a8114f2053c4d78737013e005c07f826e813f05240a58e97012a00744a685df0f4201c45408567029e26bc33f80730e6e0a5427d877d0bf204fc04f80a315a2029419282151546186c30c8ac70e7e1fe2052c14b027e1cdc0a789af02922a042b380a315a20c14092848101c61cd456340a3843a121c092409f9d2e1444038401d80e23a5c288814f029601c474b80e101ea26bc00e8ad1090e08742b380ff00e61cdc14a84fb0efa29e409f859f073a0a0404f80a2803b053c0a580711d2e038407a89af0ace01cc39b829509f61df404a85f90b52052409f83390266007454c80f10b3e22cc45c839d0fc222144928123154608540528ac70c2e043c3fc8aa90e0a1c1c42987a106021dcc3208aae824704cc0a7814b135e1cdc14a84fb0bf20d1c1a586190ff210d455a816701d2005400f81b50bb62b12052c14f029626bc2db85bb042a014c0528405002a007c1a98ac50bb60f1a087c1330bf2052c30d861715521d143fc40f180e23a5c07080f50296007454c814f135e01cc39b82950efa02540a4848108f612145638ac9158a186c2ed8aa301e208543d083050252038a00ec0951d2e01c407a8133029e052c4d7856700e61cdc14a84fb0efa16a40a4813f067204ac240847b158e2b2430b87f9003a1c14383810e803b03d40a5814f135e04fc39b8567026604ac2408ac70c2e1fe430d8aa9003a08642fc80e30e8a048c49087db01cd04ce0a5853d0a761fe430b8ac68257007410c8125813e167c1ce80a281c7053c0a589af0bf204fc2c88481158e186c30b8aa90ff23794493874481c301cc74b80710e6e0a5427d8095029e05240a589b7150214fc0718aff003a03840958481090e2cc459d81178c3604f416c804f0f1503860a480e315fe053c4db807300e23a5c04a85a906720384240848713262cc459d87750ee6183430b815e81c31cdc0a4814f136e00740a58a810a7e0a5427d877d0bf204fc1a085b1046a249c2cf851d01c104462e48e0681c705240a789b71d2e02540a585bb0696038c4cb8215041e04f4587861b1662120409581170c8219ca071c0710292052c540853f029e26dc0398e970e6e0a5427d877d012a17e409f80e30f4215940888b2f024a04a40958481090e11ec5988b3b1666186c30b890f027a1fe458782d90e8a0c0ca38412b9d2e01c40a4814b0f4204a42b28a810a7e01cc39b84fb0efa02542fc85b70b520d1c09f83410b620ce40a688b9124a22ec3fc874f129e1f7c13d84e109e504a61a085b10e0a1d3c4be41258292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a41c34487a7964adca0b8b96884b12c400981510486121a033c0a70236109403347658eca08e2322c04722c10d8e322836291af110c95c47bf82a234fa0d1c4db0133119c1c3407f800207bca5084170a1e10cc251888f11221efc3f1807f020e0264086806681d7068c0754487890e1e22466c35b2856127a462c4c50a1e0e141f2838907d20d6a055c489015518c6002873c8c1f183c29585290c6122ee021940e853311ac0fd8ee111760a6404948bb88d607ec7708093005a0e0a459c5211bb922be08580d3047122ae3f2810a912b504c2628385070e0e242198b78912714841f84887a5d608e2442c4d104ce39646ba4883a5ee23f2307c3e70c1e0f921d7c4d9075e0e12018d02900623ee2111cfd90062411a0e2c6df09a209e2063d36f094500c6561819f18c2061418680310406031c05380eb038500c60cf81c504464ce405c8030852f0a5c1b1487584b208ec4f7486f8f6a204a42dc45d077a16ec56183c090ab225c430884da85a0d82423c4d12665018e14b8062824b37840fd8bf508d6049404b483584c64ba2411c1890f2d180e253881511aa22d4969865900261e5c2e8816306aa1b7411d88230c05209615a920c90471cbc355443181fe12921bac45d077a0f8c2d885bb06ea10c240ec6d710370c4460843ad875a206626c8384902f06f474a481387e6117c1c182b3070d11ee023847a901f0fb43f647fb808e10f425d8940879b133c69f85bf10d64bdc33083cd09491dfe3bf877d0ba11fe621980968fef1cd411c47f5899e2a523f9c0dd020208e23f8c4b126651fbe1c6863c8fdb011c2908e3d0fbf12c460347dd90d618f23ecc58502711f2e01e906e8f8f12c415047c5807e001a323c1550c8d1f0e31e930505411e9681a801123251e760aa8523056a36723cdc3fd007e503a3c7c7e1124d1e2e19691008f0b47140de90368f070cbc96f86da8ecb042c3f3882e8ebf1b7c26a826718e105a612c8bf4818f05a406393388eb7111c8b1474384c6062c3a0c7fd02c51cfe07681128e7b010c69f473b8dba175239bc4cd04ca05ec1cec39d10151b6e0c686da853308b414c471d84c61c7239ad3bb10551cb699193ee8e5701ec949472382421ac238ec0dd0fa21f3c434888f06b91c2e05380308dc7029c03241a7833e3b820b4c1a702d11b8629192e68db7098c0bd46d19322018a358c7bf0f9e1ac2363c0d701ba0a1c07446c580be032a360c86d112e0d72358c0851ec60372350c26510191a7e26793070c790cb6258824306590a660c18187053206d2303c4b12201114e2588452892f12c424b45cb8b7e4a7c40a93cb118e4b4c5cb86070b96375234ec88f1afe1f3c341c0fd01b902ae05594970d051a3615a92ca8d0702ac24580328d030ad441f4665856a08d2202c4cf08090a462908047052111b62d085ad08d9198e0ef92be8cc3133c1be465f899e1e3c150465ba60203c2220c5bf25ce4f2c2204653814e4afc048864b862604e2323c89305411916a1d885a8c7f14842018897093d18f6267837a8c6f011c838463185ea04b422883e28c3b0fb4a1246158912109a309c3e707c615d4488460f88b60bd2306c06525da01aa2fec3b1006d17ee15187028bcf052c0a7806489e70e3427944878026121a2efc3bb0891173639887128b8f4bac25045af87d209222cdc41d0b3302ac0344597823601aa2c8c86d06f5163e25890ba8b1709d42c4c1f9030d15c618a86d485eb102c17a4537830e4bcc0c14535834a0612149c5ad05260f0228eccb106e632b228dcca7162a033c50d45138a262c640668a248a27034c06889fc89f3115c334847e83a3088c05941c983a2072406144f3871e3e7a276c8011062113226ec3890101134e121844c892f27dc1b04487a5a64aac45b816306c217343464297852e128a23dc52107a911ce3ff882f089b11340b144538486004c2508483111a4b4c95581650c02018a226c18928da4a42224c1a5006d110614b8362886b16fc99993cb16f910b62669332883315342aa83e4882b0fb41e744058806225c54a4403808e001a1fcc45d070d0efe1219456877b11741d0c3e7132a0f8a1cfc45308160f8a1cec86b25ee0d761be835188664e0c1f3434fa8ea0d821a6c3b107090cee290804725890cbe1218c7c84330fb410c432d8026054496b88c90432232c400868f0c020592194c95b11910c9628f92e6863b1b7436b431b84721c5418cc2590eaa1b6a180c2b50a4635fa17ac41502590bce298801c85c7090c168c2b50a4631a2159c33b07cd0ac6267905a852f143c1f483e4852b0fa41c4940e8523224c2514281808a392213cc15518b109be3bc890c814b13d4052425782aa4b8211ac15125a108760aa84ba8433004c3fd419595860652107c2cb0c7908161d18b0883bb28dc1f141c182a24b5a0d8c151278106be27c88f883330b7441a419785320a5a0bbc40f126d027e34e809e812b0a9c04a415f8bde257a09fc1b1068a06ba09ec04710dd04ce33d933e82570a9c4574129861a22aa092c30f12c9048e284865e822f0aa41a641118a021e0a087c55b0b5d03e62af89ec81eb21542ea40f1801a0e6c1b040e38cce1782070c5370b4214d2051c4d506f5027e17482a30e9e16ac38140958a0e22ba039c2e30e3a1d3a038c1cf02d900762d4814902960ce404a85f91d2e) (ReplayFast.packedGroup 6 0x30a41fb919120e6010c86a812107f623e48d0852302b90fee0218ead0bea1eb41d0919f0866134439188c087ef043408c822908be1ed440985f5070e13146b891a0845304348a242238ab208a2086c0850232184c08683bd0bf2001411183fb285e13dc8dd9077238619641fb90e308a2116c090866d026e16b406091cd056a2cea2d6c5f527561eb48e491cb0962221227bc0850232184c08683bd238d132e2fa83e687f7184c0868223000a23248dd8fcd20ee0ace006821c84470014309810d077a117c1c18387056617042fa860904460ec48e391c307ef205432c88b511aa4b5c69386ca84470e0c1c384ff098a0e241a983c7238e46ec7e691cd001a148c15a86eb1afe33d446791cb04b21d548e486f30da90436449835309ee216c37284910b5a10cc228810d07ee0044006822287ef001439e9084821b0014449810d11e6077c96b88c90306349c0c4879707120e6c1c284c509420d5c25d8f94821b224c086800d1fb904364498fdd000a224c1cd879b2112010c09088bb0cb650243c686b107d20fdc1fd84a90fc6132c24e81070216043416782291c8224122d6d0fb11260d4c2e2885b092210cc87f8005112623cc0ef818303121e5c1cd8fa689230e0c1e085ad0b4a16ec24883a107c217d429846e58f6a1b92309c613229d203e2ad83e08d970e0c1c38389098a27cc36584a48c27184c27bc92b287e068419c834b068e1ed40c2827b040611742f984f7070d184e8ab861322bd1b9622f881307060f042fa86098b5a169424886088c27224c0028fb906a6216c41191628c1314c41f04119810a184c08c88750c12203c44985f906a600147d286e50342431c9e8943c901f021430986e910e91826042861302324304042861310ea0fb408c8047101e1874639889510ee129c46a860921d921d608c90f88bfb08ec16841198bf20d4c43a891f0dca068448f85fd000a224c1f6915722be23347dc8119008a41c40929162919b224c4118fb88bfb001444983ed0a42203c30e85fd10ee21f495588d51a4e23342538c730c123f7a48fd14f07da1484407861d10ee21f495588d51a4e23342538c730c124722374c0050dd121d62fc835310ea470448f915d23c6484c0928005112625042588fd7210648540068043024239ac3ca92190fca253e29182b5021525067eb920f21060034021865a926f13442e3946290eb470400283530bf21b940d088931fae483c8f188238736208c43a48939586067a309c61322891ce633b83f28c270014449415d82161f8c94f4085810a1ce4309815d118f086c87f415da186057446385c30bea054c460929920b630e40c4816f0476441434690f2918f054c460929920b630e4974818902de08ec0a990f304ca1a3488188738cf644120aec45f07060e1c2628153266612c4253815d118e0e2443983590c124402439c15325ae205469392ab094a0d7c365c50f07d20f821dec45d0be60ef41c385c306720d2c2d485b70f6a07f427086cb0ca9184e04288730e710fce37986a685671ed422f82b307e5086e22e85f3077a0e1c2e186130b5216dc10d487390e6054c483915690e721cc0a985bf25ee0574463890723de0b9c2dc84a7096213148f58385070e182422f8359118b1cf483e48738bea170c33d93ab02a6241c8f5894923d91ce639c90c30e72054c37490f88e7321cc39c915690e7242c0424759a30e02e47e3460984aa4c9c0b781b70c121cbc35486ab0cee1774a304739810a054c37486e182a6241c8f14085926e021438a86e1217d1c5686d8e6d07791b8604290d7126e054c1b8815d0b7e4cb497b88c521c2148c3ce82b50dc21a346a485b9107e1c5438984a9050a1d6439c824b09ae21cc41b48c58b7e4f2c2fa85c30cf243742589333118a4b9a042d145126e02144a091a71d660ef24a0c08504c624dc4a7894092bf184c1c349419a9225042f991b8929f24dc2fa89418bf20d4c1ba919a810b24dc0a9815d0b7e23249a092f70f3e20c44a0894f235a16e426283870866117c83a8043024202124a7c5f50b8619e433d91a92356252625888469283098c41a823911f23ab483985f5102524de8a281531127465c374c3ed112518761f6847a8bfb003430e4035876206940c185e3006a126ca4545878a4a0f5205cc1a902de02e42fe429588ba17cc3748383052a0f8a0cfc97718c2067c5b1818502de087c1868587018524aea1f81a102de25bc0b6492389220f02474c8e902f500862c38020923f0684372481b8dae1b4c40d8386921b00143cb490b82aa241e97a890690b717cc42d447f88d607ec23f8bf48dcb05bc0b68c67030a060c2c3821f03b20c3437281c28ba3062436e85d0920f098c4f78bbf02f5183e2fa860e877b17cc1de487582de21d40c248ff856a36b247ed0cf04c6454a477c72f11dd23e615a91a091df08ec35448e3856a2f0a1b1c521008e0fb41b147bf82a2063447145cb82aa34fa1fec3fd037a172a319c153260502160f3808483c7237c32941c984c618ca08cc00d0736503a075c0130f7d019605381e301d623bc0e481f300ca046406146458c8a460a478c8011062134a477c0a7257e023c234813891db011c8f148eb808e4852473c0472421121e1f684868c3b011c30e46e9877a117437483e6872f0e5c1fb8b9691c71e6461c48e188d2116409648df89b6)) (q (ReplayFast.packedGroup 6 0x20625880810fbd0b0619c85b106820b0417946b1808a250a300d0c3033218042e1867702aa181c22046018c02170a346d0f9220216fc2908c2e8c0319dc26ed0f922021a3463984b109b906663008199006a17bc87e419982aa00d446485bf25ae1fa495b92f7122a0664346d0f90fbe44020ccc67f21f239dc8828521008e11ec15a871307de06640844681a79603c2309d2fd01e1180e28f84332801180633d85c30bda16b601a90fc8a2b1ff40b04491a1c6099c8e541e3846e4a4415a910504c64732042c26711f900d60f185ad0a2a00d4042801302a212422d6c03503c61ba48f14515810a004c01a81e30dd2478c0a8873d0bea05448f7907d08be50d46b8449190de2312218c4b10881078e01a9156824b10c49f74035810a04940f1839700690fde021812109221e521cbc4d108a6099c0a88847038209e42df89ef1ad212b425487d11a4e1df49e5823d094a14640818101036203640a280e9042e1f6c48488b1072e1bc2196d2190cf248520f1c125006a021437481e304ca0cb46a483f70b86121e2d6910087ef121c87c41e3824a00d4042815103c60fec1fb85c30a2a16b633c91048a2b1e2c04243f7810a054401a812503c60fec1fb84878bea44121fbc1250dd243e20f1c1250dd200d41fb85c321f2121c33c821b227a078c875448792be11748a085230d010fde87f85f321f10eae1d5884680ef1344132815125c623242df92d713de34fc3ea879f25ee23ec12093ef277a129435e856700ee1c3442c43ab93de09e4253810c824b00d40428125218613442299164869f149c42282ba824b0d3c2e18035010a054433c90c304ce1344092835fa5ae23ec1069168824b0d3c2e18679024a00d486184d104ce02140a881570bf20d4c1af9189283616fc96b92f711f60dd6252870d0d790d7e1ba915c869f00d40428151069e17cc2fa90c322d20fdc8b1434fa2ba049601a808502a20d7c09285150dca16fc24e8487008a430c0a888c910621f54133946313de03741208858806b0eac3748035069e485c042801302a221bc39e908c875700d48b3834f810a170c33d867707560d3c196868c869f0eac37485c30cf6021400981510b5a12c41218453015a0d3c16884c523ba0e1422f838920f60d8425d88608b5b0eac37485c30cee19ec042801302a248541e7d2350a460ad4880886f0d96422a1d5c5c30cee0214196916483c712c41a741258a3e0d7a01ac125006a459c37492170bea48dc47f9102806b0494042801302a2459c0f185f30bea472c91b8523075608ec1219233006a02b4251845f112e12ec8464035a45e170404285f9094e1ac435486a7006a48820f1c12522ce1ba490b4035806a03e437c86f7269a032a092c1250dca02141e786e90bf2129c25881e30bea16b430086030c261a3688088ff2469184e2fa85f30c2518060a888c125321b6c30091008c07488c47f90fa8c0305440c686028b5b17d42f988c711fe48c20f1c15111824a642e090f9242a098c36d89ef03c6483a1e7c0850dca17040a884a70962430c8b28263118227bc94c823b0db60fcc8af41e384760fca092c3cf024a1ba4042801302a247042fa91cd03c602b4173845f112e12ec83b41e38dd247042f991c70bea021400981510bf2129c25891c90c26470c301873d07fa064c83b90371f9a117c0f14125824a1b921a7c0850026090c22984ed098a21841a743ab856a148c042801309da08dc44b8861123220a42dc871325a613140b283850c023b52092c1250c5212c425386e9010a05442fc83ab0bee16b430988c9246a0ad42e0801302a20d4c41884bb0d1a08e2309c5c10c251c6640787508b5b17e409286290dd212c41d585f70b820214009815106a616b491a88c91a9212ec346c25902ba422a2d6c6e909620eac25385c1010a054435892230a460ad4391868c875718a425385c1010a17e42fa8ef9242a1ac490783ad0de61a8c38c874b271e136c09683ab0b5a0e0a392c4ed098a2572391c23b0d521cbc6cc41258962129c37485c1010a004c0a88125242617d49188523056a1c8c91687130e5e1aa411d868c8e4702140a887928d1b054434641258be617c409290f92432420c38fc523056a1b2e021812111561e521e7c3cf229e457436586e5810a004c0a884348d9717cc8b185f50b8202142fc84a709624594358915f0c27184c1f986f30d460ba43a88959101d1ac625385c10026054432c88150c06232446a84ed047605649fd86a8879f453c04283cf04310fb62e086f3271e1c6435243cf8dca12c41af851f0d620f3c28780850bf245948b483ed22be0eb42d686f30d960dfc2c1938e87db0fb40098151290a2324301815909d91b961f6808502a20e0c1c493d2889b200422646cb8962129c2e0916522d2457c37983ab0d461c7c3a5801d02591ac68b183cf8be245a21afc3ed010a004c32d8433079e21dc43e92ab1a4e0d7ca1584a48cb70e0c1c38389098a21745cb46138b8216b4379837f103a1b4a2d6c6f3024e179411794068ab31344133815525ae35a43e88d2727de040425244f78fc224d208cc88f112e4a64418817b177e515a086c6dd2579021608c810d010a4632248c7d101b90fee29188e287ef13441338229a5ae23ec106415d830e061422f88df03ee0e0c09c87730e4a1b5401685dd0921046608681190452) (q (ReplayFast.packedGroup 6 0x143c28f894d22d104268b38fe1018f00341ad40ad82aa00d406380ad047d031e7e18645277d0206297801c80ff06840b6406b952a148402383da80d301a401385ad112605547d3800d2186440c87f868d07f652948824069804e51dc87d8893004e16b47d385eb0b8601a433e824f0c520e6c861910501c2030415a85231a620954993801d196a383c07782111ab6290417881f9051e13ec0c380e504b20c4418787d70602357c59c93730d5e15b499d4069912639ac7d3800d09ba430a032c121021500c629093ff08f5009e0848031004e019403480810022004c006806b0962170c33d895f08b6114410d886f0182031c1d781c9122214c42a886250c3e08ac2ff80b9206a41cc090807e818f09347c6406b8b8619dc7ef83af209a01ac8ce408180d2009c01881550862170c33b867b02aa0f3a034c031004e01942e1867b0212038417980810002004400983ad096201a490c919702fa4112034c0c118e61fb406383e9056a23e40349050875b004c2e186770cf648d447f83ac8103170c33d84130962020442a83f108f1104e2e1867700ce48521d6d19d11264722179c5c30cee0bcc0068fdf1fae14840aa849685e7170c33b867b02aa0eb4258885501020fc4179800687e320c4171832f11e24772179c5c30cf61a5417943ad9fbe0d6c90a41c987ca0074209812c82fb17f431740c7896214843ef80c71a9a225c05d88311482033411c415d90622152032c109006a01940ae80130dc905762e1867b0cee0194084803502ba00d40e4806702f9072601a8067039105f694282e32505019601a80ad0b8619dc33d803500ca0576437815d0086421a0aec10902aa00d43c880070fc62154258858f251a04844a740ad801a3f6a032c035084a40048018ff90962011c0564027821200c40aa85c1004e00040088013001a05744d985ef0bd60384060801d02fa01942d7852118e60eb447c8dad23190eb60aa8907206e01a41f483f080cb055444983ad206a466c290806511ae41ca0bec9b302aa3f247c68fd71fc6073c0388c7302fa4c9c262812310350576006810909920572372c6e523311326009803509921b964498155120e4712264c0352331072626491b082bb00d47ed40278b8200c40848035004e1eb42f785f324560ad40ae8dad238905763d6803524560ad40aa8353119235a410e825902ba421a0ccc1550391009e2e0810900620664070823f0bd6030400e8067004e486447f91c0804f009c2e5803f00864114032908288f305542d783ad9126465a013c15505e6172c0218fd72432420c23c82b50a460b8c8e088eb075a483c1cd819325ae23246b48d270f6e16e4068802685e7055417985afa32e241c8e042f39fae172c01f9219232e411449581cf241e4c9c1cd82f311d513260aa8893120e476a21ac0352421019e0238066884b00d41ad921087db0554a04879504ae1f8c96388ae86b7148402383ec833300d42f68198847f00d40ccc8e72422019e2908198806310d400680130022000401885c30cee19ec0848155047e019c1ad895f084a0ebc26481ef00d6143c24b914a8993055481289071126409a212c24d1f150d6e2e18677047e180c33d81550b5e10942df933325ce4f2c262838507120d6c1f48069228e147c8a64069839e01c40168068884b40ac81786e52061019e11f85c30cee19ec43788df0dd212c42d783af00ce17142a980b9099210cc4a8914680cf12c40aa84250dee019c329843311c2254474d46f78dca40aa2d7cfbf1f6e3e2c44a81cf0b5e18ba374c8df1d4640bc7e28067075e23843294601854a4d3221ac0310869093620b824c886b170c33b815522ca12c421a4425a30e10943004637808a18da301c4b122c902b630180ac8b37147c0ccc155000e166a018c10903320044009800d006113263ac914c806308fc2f584c9229e00c48a246019f8e4534449890b22a913264859144847f00d48a484c91f8506660cc823f136617bc07080c1003a05544d991691f7245741d7851f0b7e0fc497b83ef094a40a4262838708664ae4022863700ce23822cdc25711023d3a264c893121645420ccc5c10212066411f89b30bde17ac07080c1003a45a42648479229e457428f83ed008a41c41d686f722c90eb637983ad103608ec39243ad875a0fcc25384bf11c202b2264c5c102aa11e48a7915d22be147c0c9839b11924b9c40a849709da129c8b288b504761cec353447982aa098c0c58bb087db055412b9409098a21ec23c42fd89622132162c5c107da0fcc26292fa833300d40cc9145047e17bc0aa915d0a3e125c69f916500824c9c0e79028847f00d48b04199a2d217b48b04109847e18040008011002600340cc85c30cf619dc084872310e6170a11fc6010022004c00681990b8619ec33b8fa5075e00d486490bf0dd24054035d4a1039e166c0f78417058a01aa084c6ad0e7a1d2c25886f9056a148c16882e7018e08fc44888970fc620c4084823905fa09c441e8833099224e23a5d0ed21ba224c7d8473da17e3e9444990c08e470ad42918013002200040aa929f25ae35a424b92e70fc64b1c12d84ad021221c411b41998332430a37cd0e121e2224c7da42e389620b8a37bc4b10486128c276889687b713141ed8386810302041c48c728dd3055486890c5219a1b9628f849789624b9a179c523092d) (ReplayFast.packedGroup 6 0x430c14a8127000a133c114916704ce16fc4608d6925ee10fc1ba4229852a133c093800510220b8a08ac4cf0452211c08a85bf12d61adc12f84b1095a12a43be86f110d61f4c28b890906f625cc1c588b885c7180c9994295806a049c8ad41e3899a1282093c42505c6001409383db2209049e1718005024e02b490c412785c6441417191ef03c6001421285bf10d64b5c69384cf052a1f1c330863d12d6129491b923508660e24911850f0de6049c1f085e5045e124c1f7445d899e11720f1c2e3220a0b8c0f184fb002600348d088931fc513ee21284cf05c647bc2a8842505c647bc26e84b1246a204414a923683c70b8c8f78425239a098c27d801309924684405882f02f62efc0f14551890e486227dc2e3000a1094267845d23dd13762678e230fd6197a264c86b25ee18f41ab82a087b7133c2df933310d60f6a031c861112e018a243c0470a42095a22ec32904c64b5c6b487d10d051096171803524190fb62f9881085c70fb4171842521e50fb61f6848708b9125e26686ea88bb0ad42918005107e11721f6c523000a125c1f682e2890f109417143ed800a440429183ec88bb4b9c96b84a7086219dc88144258a4600141f643fb80221f121f6c4cf192d0b8e1718363806a4782171c425006a0fec291848705c60d8c01a9195112643dc7ea8413001a0fb4905804708ba20421b1c2e30026148c01a90f70826482c2de88110cee48142f992010c3a0d8c248887c85c70b8c01a8ef524124654258892b11260b9c90186131fa9121e212803507f6121c01a83fb0a4600d48df90f70826098c90582390b7a19dc41792050b864adc30e845c890f00d490491bf21ee12c4131888705cd11762f99200884b00d48f0803507f600142438523006a1094904920b0cee11749734491894e10c2243c523092d0b8e1718035241111e633b86f30d45117625392d708634b1c48a823711de1c4a212cbc3224a104e133886287f70ad48f043ef8bde17cc33843db86ae18f21e7c4cf0a3e10ec98440ad8a42011c97380ad2569081e21d820680d301a498c43bd839e4c9a126c52117ed00d6013824d23c600d48f385ef10de41f48ab86310022004c81f812523210d4e11680b2855b15fc3b7424fa5621282126c0270493455c035c00500d508062908897110250dc5fb417d8cce178a0aec189290104960e7862f082e092203bc23b03122f1a034c4d10fa64bdc092402782ba01a4013855900d20f3c013815d002601da013c15d02e6009c034827d04c60f3c009803502fa48a41569217077a17bc437922f211a0804126824e855b011c290878704ae062c0c684c51fc20d34910417d804e459a034c3cf002605740348155006a05f413290c307b60d4c87f83ef21f221bc156905a87df43f42f790f886a70d4c87c43dba186055403543cf82ba01a401390d5233e1564034914486bf134425885c727ed0bce268826702aa1e5412b87d1258e03740809462852b099c0aa8d3f1ad2040c35b415d85e6009c01a829506be0f3c8e291cb092213440ae8301239252948e643cf8026009c0aa803505660fbc13384d106020fdc1ed922b211e01ac1e7921887b700d41fd841301b20f6c90a441382aa148435b43ab8cf20eaa1fdd08707e3529484543ef8566004c0aa8035245248cca529237056a148c1f792170bde21bc365908c87df004c03343dba94a48421e7c5ef10dd0d7e14a82f300d2009c0aa8035233e466413384d106024684a52894923390a5614a914e82bb004c258815d27ed0a561798069004e055401a914505660a548b1916722ca458413384d1294a0d7a1d6c6570c690eae268835b84ce05541d542958566004c0348155006a45948b08359294a0a548b4915d20e201142cd429580260a521acc2990cce11fa179c2f32186438c034802702aa00d488190fd118e17bc2e190d505660fec24343538c5217cc22e871512760f8c28783e90cb50bce861815500d643e2159c013096223c442a42ad80861e64974428f8e921aa2127c12103ce2c32126c8bf026e116c1c3423fa756422a106c26525d1046601e901880d30464485806881b317d44374069823201a40ab802702aa00d411f826709a2083406c824d0bde21bc12791c320ee02e41fb800d1f99093e44994771fb2421400683f6849b4714a3b921a81b313441338155108e0714a0d85bf04f227bc25482ad0fa64bdc37384a50496040c0808837262a217c06c420d823208fc268826700d2009c0aa8353229e51dc42d915f22c6211c0e292d713de09e4253916511f608ec36e86a7041a19e48b4423f80d2009c0aa803522ce48a42f7886f239642344498043277e3f820e4c5f52755046608c817d04ca01a42d685ef10de055446488c720b61e7c974417d804e440a08cc06921c616b42f7886f02aa224c861905b11920acc7d340c789a20464250406980d2242c063411984c60462085c51f041a220c252406980d247040638069004e00d48a791c52396099c2688a9525ee2244417887b252211ec11d83ef0c5e40da084c87f1e961baa035c5bf25ee01aa063c1550b7e4adc87c90c3008e148423d92e7015b0d6469f4069804e01a4a3b920f28ee224c8af80c71fb101a60348893004e0554056810922ba485c7eb86b7283600340818d3e8213224c0aa810909a2506c0e285bf05564bdc54a84a522ca)))) (q (q (ReplayFast.packedGroup 6 0x1e3230ec0050f11184e00287908c1300143ca4607800a2322301c00525ad17f600288148bf7001494f45bf800a16fa2f3c0051181178e0029318800f001400345c7800a1f022d7c00510c916b600292b48717001436542ab800a0e2a00ec50f055600722d3c2bd003911be97b92b708dd166e2cb92cd127a04b22cbc4b7097a04b22c7c005175d15b615382270365159e6368123074e17ec0b745638afa13822accc6d0e0107b673181ec8aa3061411081868a9f013c438451b8ce616f49cf451785d21d3a215c489085210ac2ad86208a2721444548526889f0dcc227449b8a42041a1fdc49b07f513f62f3812d05ea165a0f9c1f325a910fe21f9299254213341329367288913ee26686a089bb144c28d406580860192264c4c90a42148c93144c9a2ee147c8ba44ad89a2045608a80dc89534e742984493811e1f6404944538596114a15bc843056d120e2af811c88bb20e449a445385162122220c82712690fee11880b087e7142437d43ef8c46187c1edc2ed075b155c3a743ab8a9a13f42ba812c873f2a549a5847a872f10441b5438da3f2079c8de438b8a461b2a1b1c1e723d1031e25880c686c309540b7435f807a40d21a7c0dd094a0bdc2b3834e86af011446b415182a2205a137c56b04dd0c86245860885671514052429791ce191212bc54f06dd05de2f78176833f17cc1cf407782e201dc0b64199845e169a0aac2b3242904061d885e481ff133c1318101033e040c07f87f68203098c26781550f2a095c080819882a7154c1a683b1034a15f42f2850109c103f60aa871e80d313440aa806905e620bca3180fd020604563e7888f094903f69f780fd05e5031e44b8861052d02b6287893a80f306a40b7406388be0e1a01ac3ad02a5000e01a8003218500d601a800321e500d60018115006a17d40314035800600d4031c155015a43e201ac0352756045201ac035018e018c00184cd220243ec258838d2635018e0318079018e1ab4001947721c5018e031800321a901e601a80c700c6000c08a90d5024e12c403c42c590d221b4963815d8f3e512a093c4cd024d054e950929906f205740bc413187ce1c843264063800604540318079a7564402031c035018e1334031800308a643f2031c115294a000c3038035018e1334009800300c61b4440083e92202090c24181650e5e01e2063c003022a4d648814079836e189201ac03521ee000e0a9800300f2031c8ab407982aa054c26780c7022a1c141e6933325ae16fc69f84ad09521f44693886b12e61294330863d0ac611dc1c78527115a229c3f087a9109e1b1c19080790261054e063803522b5031e0a980c70007000c1ed40c782a6133c08a80c70bda17c416287f512ae224421d887b0c3a4892162c2c506ae031a162c2c502a6133c08a80c70bea055422e848712d647041c59196858b054c0638151080a0b141abc1150bea478a162c15302a2101426780c712d604542f685f508ba0d7c1ab845302a217d490a920f2382485c0e088c91a4e13b411d82c486af239c69f415386c6055408a80c70bda17d401a920111664812063c0c702a612c43d58114818f054c1f980c709620d5c08a93ab24650d5e267826706be0d5c264869f0c7a20bc434946302031f4408080dc86bf133c13382f3033e040c07f873528c5067e267869d0949054e06382a1111e4a843f7819f022a0d7c9ac8153072e000c249419f818e0d841af8153033e0eac8f18291800a0a420cfc0c7022a4d64323819f072f467ca3b922086c30e34a0287ee86bf0d7c00183db018d0d7e00283ef0756031c150888d25560d841c7888f2532225c26783fb0c7e12ec7eb835f0cbe10cc8e09045072e420a1f7c0c70542225c267811502aa0fbc31f80070756067c9ac921687df031c0aa83da87571374063415382a2031c26780130c7e054c26e91e2833f0a8444787cf099e067a1cbc66327790d7e1f984dd2499054e00980c7099e1284323888f0f9e054c0cfc93704ce1a0a0a9c3f3018e004c0a884cf0c7e137490b40c7818e0d8a078cef5232a067c7ea40c7818e12c401a83f3022a482c1d59208818f054c01a80c707e646fc90584d1094222348ca92ab01e1054e1f98115006a054c25384b12416134413392090cf20d7c3a48035072e48121afc6a90d4608ec36e929104d723dc35d4153822a00d40a984d106be099c49b84a10556223c904843f072e19e435e92050eaa09aa0a9c03507e6482a063c03523c2054c0098115006a11041f780c72329054e01a811502a6110625893ab24110fbe9ac920a82a70fbc02380352402054c22043f3a6b204521f7c153000e225c31983e9006a0a44251850f07ca4802093c3ef0942223c44b929910620fcca2b4115824e45a40939157022a049c86144938b7e21ac266837b06ae4cca08ac115001a004c093803522b64514264880b105e10948a788931f711096131940a87e708ec11988e887df13342e392d88717483c77c892a838705bc0b8819d03850dd613a81f7030d03c64498ef51faa24ac078920285c748142f79200852b01048214229887627aa08ac127218608a414a8127000a0b8c8b38115079a458c2f9915c85c70a541148127000a133c4b5915f0b8216fc1e6933310d64bdc8ae84a70962459433084a50bde0fcc23c84330a1e0ba438c42298452049c8ab4229824e) (q (ReplayFast.packedGroup 6 0x11dc22742cb8ef20b2c35dc70d26f1110699d844103e11abe9d4821f0666080a34cc3a90705130e18a877085bb0b74261462d8ade187e23b88b88c1f08bc2ed89988baf13c41aa93808a93175c707405180a224122a2c56526ad14fe29f854515be14e457045458a761504575453f8a8a152429f8d908bd3143415486fe889f15a422745c986e6034426b45bba32a48140de90428b6f177409187010cee1aa22d8c53d0e8d16be28f85ac8b534b1c6938915046e128c34387128b4f060c0c2816f02da006618680188b3716d40af81050e3d165e97f82c1127d16462f9852f88220522294c721288913be01f87ca89cf30ec30144e589b60e1a26ac4cd221112d615a8fe288af439c26690ee85b30b3c16c82d517a111260ac887088032ed42a08ba687f30b7c1b643d988ae02021d5d1e70486489a074c28d01d10e868a29029037a45821a5c4ef10a10d1e28380ca86870e1c4aa857701010d061318339a5264c8c06e42f5899a20ac41792a125ee1e5a179c51f0c9900860cf85290101006600c802085bf00642cb42c78032166a160c0190755070e00c81c2857b0064495427f80320e8212fc01911c1095e00c860e8423006417a4205803212d20eec01912f5076600c8210835f0064273414f8032095a0a6c01905bd052e00c8204829300640ee412d80320d0a082c019058d030e00c93c28103006409640558032030a027c40f06dd00e69f7898d2779007605d84488037373c6e887091a9900661608e970102007473a87190296053c42b80390032052400d84cf0b5e10cc048401b80363bd200ec7150b6e16a400d84e501021c640a5814f10ae00e402a804f003a39d400c82f31e31007673a81210e32052c0a788570032135400e85af0b220fdc219825f0b6a05240a789bd029a28141a0834b035e0764583404f9cea015409087190296053c040885700721c542db85a90036139400c81491e9a391c00e84cf07ee26f4028809b009e2d147178b070d762b0c36840559cea1c640a5814f0102215c01c85f50e2a006c00c8e571cca135400386c08073015474b401b86820ce42d385a90b6214bc16085a90b6e1c5427083f90e32006c38d8039074e0dac1ec8380807316a42db871509c21ed438c814b029e215c19c834704f6053420083410b760d2c339827f0096080c0ec8187036600e408282bc8037170c00d85f505810af62db83470e020ce42d487751cea0af44338c491a362e2431685c91ec10af62db83470e020ce42d4877502920af45868b2d165218b43578f78857b16dc1a387011cea0534067878d0dd228342e48f6684ff39d40a4814d0c3e1a6444d41059cea05240a685e9020900e619c85a90e2a1dd41a3827f0b6e138473a8039057a18b473284d110cd00e671f8ea10072397230fce750292053444d80d301a228222f4ce750292053436541db837a4a3a02ac03f1c71013639086608097103c2f7861e80730d2c19c81ff1cea053c0a4814b02421c944da8a7b009e2c0a00dc5a90b6214ba00cc7190f22006438c801b0072003c00487891c2500e600d87191c6a002c3c48e0c803738e400d87150012386473a85b70b520d1c19c827b09c238bc26882670099006e38c814f029a0edc0d480388033006471c8e750b6e16a41a3814f0292052c19c814d0e2a09ec270801b009a033c2f4804b134501360a7814b157e012c4e5401b9cea053c0a4814b029a034c3bb804b03b5006602680190e320db42538e7511ca38842608e191c56221438a8e2e803305240a6801b002e0064500404d8f8a1f040268e7509a21c54723404d8e3216dc2dd8009009a0d9402a878b078a2b0c0a5814d0196279c0b38e75099e39d476787ab1e311e2e26287191cea16dc1a3814f0296053420080cb04aa134416087030f1638ba02ac34706721c5413d404d829e05240a58055134e01345424055829e052402a804b13751f0671c87c10b6e16a438a84e08f8b3ab40078e388f83053c0a4814b137a012c54547b781e62afa3d5c26300ed041658880cd142d007673a86090fca0484082801d0f311ea626786f08f3713443784799824225c43094797a6be51123cac8010c0d1e4e00786828f23053c0a5885701011e3651c80cf1a351e2e33d86d68037053c0a4814d1372006c4d04789829e05341db80328eb34a642f3474b8082387a368c6d11db51cf6221824c8e6b4a643194725857a3c1a391cd270c051c8695085e68de31bc4252471f881e0daa375ce1d00161baa38ac71505811c660018eec8e2b1eb404046f9874e0db237bc0090bc51bc600388968dd7178c41742c18b520b022c8c0070b210fd61fa85ac8dd328e451986af14791b9e6ba86e591f6180a368c2631e491b2e06880d313f51b1e1bc800710d902062d483410b620ce404042bd868e0d041a5833903ce3b1a040c2bd01011aee1a0834b17e5001600287cc885b001421646b7800a4f7a358c0050fe10ca60028328864b001419246a1800a22ca34ec005108d1a5600286b687ef00141fb4357800a0d5a346c0050ff50ff600283fc879b00141e64683800a4a9233ac005186512ee00284ba8677001419d4403800a100a202c005080919c60028674851300141444667800a34fa331c0050d61197e00292e68cb70014479464d800a4ae2322c005266518fe00294848c6b00145e14633800a) (ReplayFast.packedGroup 6 0x5ac33680f912b218a431c83ed0c7606043bc805100a62f2c5e98aa516d22ffc181814305aa0a2c9d640538a7e1ab402b82c300a601d202bc53f15c2331c5d4828313b9014e02b805280eb32bc5c68ac70506273a02bc77905f21c3499e892d26e6210c02b8a9b028e2ada029cba315ba330469b828b05f21aea028c06d0a7e05ac35682c300a201d402983cb01f627446588ac901422e3a07dc3cb0aca1de417c870d267624b49b9884300ae084c0a38ab880af0b3407d82ba80a7411402b8053135e26b44d4870d02b246da03ac17500ea0be41818c5680eb1de499e892d00ea4cdc567890113a505d64f08ae5199e2eb4050c053037d01d649887c926e611d40508147153e270403a8b76814311d455d89c7186e01d602b80750141051e0ac8eab08a501463bc86ad00a22a9c5f78bdb16de303c0a182f90ade523422940518d5a159402886c902ea051c136417593862fa45ef8b67179201d417f8175088109b62b282f90e1a4cec496892f115220ec29383cb17aa2dac5e68be1051605d4119826c80a315943bc805105f21c340a3933b125a22a429383cb181a1274605405197da270c5518beb09d6120416c8050828f159438680fb15422a5c4d581470a65084e54f83cb15390606036853f03021b241098bab15c60a8c66542138c921f34137904504260f2c57b81bf178109be673826f19a50a8e4ef8c0905070a2c0ac854e84272b9c5d981bf851611220c0c181058606fc03682131a06348c687864904df0f2c822421380da084c5d58b950c9208cc81f421380da14fc1098d41181208cc0ac919084270a14324826f02ea40e48198213046605645f7426f979e11245594213a07640cc1e58159182506fe0368b851996339c6558c3f19a619240ba83cb207501ce03987010dfa16ac34885c30c164e7c336833f0be21f12039c72f0dba0d1419e828305520a8c153829d273e19cc30586170c3218a42e1816b0d220fcc37d85ab09d21404283874f00e60d9c38287170e361f2c0df826f0426339c66d8245893a3382109c2450426348c9f28d14848b2f045dc849d1779084e1098159048a35446af849d1aad09161198eb5048909be0a28a3d14562844521815904663ac20dfc7df037e0d5413784010d6a25a47be4401828a28c424e8a3484df0b4c2b58401042609bc2998cf3093a33ba299c77905f214cc22944018ef210043b08933126a379410585930b3a14ec2a08bb68b3b2ea429c8ba48b271de445c862d08fa2e8c4878b7288030be417f8b8686ab15ac3bc85450ec224cc1aa840117062e0429d847d11710d560a285930b3a286c5108a2306aa1f62200c2130ad615143b089350ef237941668a1d004610022a2c2f905fe327a200c56b0ef21d8449789350fb6379407382cd01a2327a0dfc7790802084c0df8cdd198a289465985650a7611f40a282f9059a214a200c77917122e9c2008a0f17760bfc23e81450a8906fe169821302b206fc6788d1714660be42b28145059506fe3bc82ff037e354c69c8a3f0aca14ec23e814510a506fe11991a3235212c425081bf0d111f7e3bc87df19f232e45238d2f173a0514109815904891f7e3bc856b0fbe32846568b7f143e0bfc1668213028a4de23efc7df173612745cf47df85a6084c3f2849d19ee1f7c52247e599f629243efc14504dd1f2e3e587cd984e308424e8c1a8f971f2c5fc8bfb093a2ff23e5c7790f96285460a8b6d180630745ec81450046150423e856519d603a23e5c7790ad61f3423e87cb08fa0d542a087d9093a2f923ecc56b0ef20bfc35a8f3727651f36600849d18091f2e5f18a13182e0bfc35a81450a764eca3e2c74f0ea21a444b046118ab618443a847c18b4a16cc26f47b5a5424f3a3d9c40701010d962fa83eb072e4bfc2458364851f19e41474741831a1d023d8c1e70cb51eae22893e28adb095499383610ada1a9a3cbc5c10d4d18061d180808ac7122c24c8090893716fc223940c81af11541f140d5874e0ec47e94083870a158c1c14029828a39cc041814100523bcc06b87cf111e1f4443480031dd6023631e838926d60a82045c1430282126a041c0291de6133c739402980063bac0a281411ce61e5c1d483a51c2a00a43d887b326821f4406b80d5098a09640418ec504c63b8a041c145028e05041c38185030e10cc0ef808b01063934046860113410f6623383d8849f134412793ee83a307444a2479780063bac3c8c38503a307441c14029828a051c1c483a700523bf40c4818f03263b142d38eaa891f218417e408b891e022a3b5c76b04ea308a3c6c3750aa201521e1d351078515ee0fc857b0f170c440c343c38386094402a40b3878602cc24a8622867309a419c45978b664df2140c86b256e0a022bbc38727c6165a256c267095915361c389550aee1534170808086130a1c06880e4829b0c240a6434b828a0d2a3c4cfb922b60e548af46ff8a121bfa3bbc57d02591dd6180916086cb17d410283650a560f9200ec3b7003a509a0fec333067e07f2392c603122a173238fd3a10e520e9c0e8c57d0e29022e04581d082f31b7c6a285e6804b00940bc471984ca50622cdc2a5036507a62cd840f03d11c561b5836d09120b7a374c43b187a16fa012c0750049030e1c3895501851b4601f80090c111aee2b2877902860b3c35d46cb845e04ac2ec851a889f))) (q (ReplayFast.packedGroup 6 0x1d72091c709061632ca08bc0750a0205143bc86ad0c524cec49a8de5050e329c07dc6c312c1017e0a287790c5217e411782a700be150c04a8cb9186a243c666856f08ee4eca02fc1450ef218a411781b3182a33546bc8c79051a243c6d4856f08ee4cf40ac89350a8e152c6f28d8f15d208544f2809f00be07ec1fd40f98bf20a9c17f80f9012a2dec68840f996f6329a04ac687012902763bc8a5d144a291c53488990a86246c4929373013a0c7c181862d142e243c52b409d8d5a4cec3ae85730aca1c245028a65061628fa00dc22f273e19cc03a85090a1a141c28084e90b4601742f586290bf20a9c028867f0dea0a3c04f8625013a006c07c811701f628945238a691132150c48d892526e605044878123142e07c453241418ef2195452b81fb0c5a0504a438a0481f708bc2fc867f022e17ac31284e90b4616ac3148213183e337c6be82d3041219546db817f1a3a03ec29c85311bb503ee17f84770ade0a340a287790c5a03ec9d988370fc2091c13380e484130a3416981450ef213a44878123190e376c1048303041614e46f2833110a6227410b84b3073203a2109c1450ef213a41178543012a2f6465c82db0426246c49293730c5a33344878123186a33740f8c3030aca1c1c3b041179bce338404a8a6a81f30144153805d045e4e7c33980750a02141c28685090dea027c00d85a3051e02741c281730cfe13a42d586290bf203e4487817f03f207ec02a82c9093a07b40f88231022e36246f88dc70a5a15a41e482450611045e0a2877b0a86084c04a8117124a334c2b4861e846332ac04a8d2a83e30154164856b01a207c41188ca902ea3434690828d0a5a03941e482458fae222407342318ef205142a18213012a24943168ca483e333f404a8ca081a31ad417f828701a2014c22e827083db07b40f88a2d1496014c494821283e315ac0f8891b042628ec53680530a5a24c41e4888b01ce2962109c5430e8d07c62b593731112014c5178a3506e611dc29683c9089507b65378a75022e296c29685430e8e15a41b984770792246c444844a80a71ad40294175819e034409d8b2a81f317ac31281730c522474091849d01f1045e65f8095149903e607c811705b60b5c5ed4117984a0b4c67240f981f2323c5368df1184a3394181820b028a0a343bc81ec81f313a42fc877b0a861d1c48d93f326e6207c07c8cbb144e30dc6738bdb028a0c0c105856b10a207c4242806f138e165c20b80b081f3025450c8a6f060615ac3b087090182290200dc22f0ce6168c9cf828f013a17ac312867f0c5217e408b817f123a048c09581b302ea305c52f8dcf19ae374463d81450ef60a342b583030416379407c892700360b7415f8aea836706cc60c82d319b106ce16d82d717ad05d60d9814502e906ce53181b314c105d6117939f0cfe17e41098c1b1bb2336c641877b0b620a34105892702ea3792109c561045e19cc31481b318323364640828d0606082c1658d4f060e09ea0d9c561045e4e7c33f86730c5217e438385b112364dcc3b0817585e209ea095cdcb182a33546e68a5d18f2372416d8145051a0c0c10585650e0e03e2091c5a30b562dc208bc22f0ce64e7c2f5862517ea05c40da80330d8a02c2073c37308ee112a050c0cf01a22c8204ec64118aa061a03ac2a7013901761178673273e0a9c03a805d09d2027609585bd0e0101d615385490b7a048a02ec22f273e19cc153805100ea0174349896080bb1aa433b80a10e0216ac06582eb023a18bc02e803303690256146889905ae05d4490801526b606d40ab824a80eb08bc9cf861b0ce618a42fc82a700a2045c37e8703012a1ab42d585a30a02258433d86bf0d8614c40d9801501960bac02a82f1013a01d429c85430a82366a03ac07501ce084c1188899123624849b987db0eba4cec07487070ad62992118c231144a12745134231828a089423e8cb9093a32ea112c77903024ecc2b28cdc8427082499d892f0fb6084c0a280e902b211f465e421394d2127453642098aca15ac6ed40e781ce37c424e8de681cf039c1228ce681cf226449087db01d229ac24e8a6e80eb01d46658a5302ea369a03ac0e71992365c5288d0100ea03a2073c0e7198e293c0bac0e90f1e2262073c5650e0e4cec496892f27e61f6c3a28899064633145108ca301a2039a04ec2eb00aa0bc431485f9013a36446ca8d93198614f42b2870726760b5c4948744813b0bac02a82f1002a18a42fc8209013a05d402e811c813b02746e58dc91b9a29743bd8565028a4eca04ec2131ba237645318d1519b615843bd8145050a034404e42138ad6060499d8145064e24b452f8a6127e61c1c3a242098a76151c6e741bf8282051450141b3836606d42c481d8830315ac0ac417588fa12044eb416b845618649cf41598ef24eca0a3c461189d03ee3bc856f0b3d03a627a80e881f31de49bc40a18a1a0aa4380409f854e05c40d6407388fa15042eb4057831606347ec405180e6014433d809f067e0d1405087030b56015c3a940a180a201cc3a48c750cd9027e028807318ea19ca028c073013e014433b811701420cf417783470e05028608b809f0e9e155c2af80ca80eb13dc029c2ff0ec50146028805300af182c2e14053a73e0cfc3a64051813e01cc356867f0dea1a6c28d86cb0b860cdc104833f04560894118860b0c22) (q (ReplayFast.packedGroup 6 0x43c629875086974784412915a84bf097c9f18080868f4b4c3de434588360daa19ed42101010ce693e91af037a4152058c4db01610cc61d98080816b0e9c3d3401f803e02d4a3e833728bd0cae20687b2864f013c3d582c102bd0c8e29c8512863f19149b88528861f51e443c93ce861716fc2238c3c8613084c0b8430787521e9a161c4d105850c163668c54801b00440068f868333176c0cc43038af2017a178c7a31d3a0bc217cc2f9189d0bfe8ff82fda6da456217cc4c30ee2194419b945285e3063c2e942e9a01202bc83942dda3ca3f443d191ba85b7066c0ce80548387066c0ce81c304a6015214cc299074e06ba14ec111053a1bfc1c242d9899a271216bc4190a0a020216ac047008a4012166c0450bc5030e06186d285971334164c5bf25ee16e2161c12106710afe26686c08577079c41a8807188d0aa609082a5899e03720fec1fd275101860309432845b13fc26f4223866e08b2056c4330159077620892ff072e07741f0884b05c20e8c22f845b044602020eec1dd07ba15da151d2ff072e0fac20c8505053f118c040414b85160e0c272814b01024e741f0429b8a46197a13dc185030e06240ef827a826f2c1409b422d845a124a147c00b1fa10a36005800f1f1d0a2e1d28818850f0a9414d42838a42148c927427b8cb63a9c48642458fa60912139c4d1152909ae36f84d104ce09ac9fb4271808e14842374217807e085a137c4c5128909b62ea85d30efa1bb432e89da8497090c904422584ca0892123c12109590916268826701b904d609a8313030d08c62908356845707440d887fe844b138c9bd4217837a1e4a018c3e90061085628f8122842737ac065420b831e30e2104c38d20fd07c612181d081eb0e540c788bd01e907b6187813883d740a481f82b520a107460c981bf8016058a074c0430f31021604280e882b305640b841b387520742045c0470115069e0238586804314ac0104195834e0652072c29f01c9006e2ec801a835f11ac1c141318be604c20d4c6f30cee1a8c174873883031b5c2bf86d482ef0d2421181cf00e218bc307936502b100b624c802d06a505d60f5818282b305b41b7836b0812189c31285eb0c1d045e04b8091028a045ca3e413ba54204ec1bd4147a79e458a0a2c56328fd05060fd809682774a643e780db004605ea099c1bd1eed04ae2be857f0ca9048e39184a4815f06f48434033815e00ca058c4d9010102be0408503016202bc11681ae822f12541b540fb88ae134426791d681f3099413484d481d3430413290ce81cf13348ad40e5844e4e52069c003213d03462d585b30851033e1158672819b000c83c40b3848606f470e800f1cfd01e69fe85be80770edca138079035200ea050c43b276a4f3a04fc5210cc5027613a827300a9025620785b502ee01d2049c777070902269e592f705f901d61b7836b09160b7a02fc5a50be6051a02ec0a70925014e22d845105be1c54028c14b06dd007e048864b0125006e02882a7045e4e7c33985f90c52017403a85ab0b4613a428085070a1a142400d86fd0d5a017c00f80b30ad6027c0b9838501120274487817f03f207ec099813b012a06fc0508a3114aa2914501805306e6034c49788a109ad028606880a11a0a2c8467b830508ee0dcc0c091270e6644a204ac0550592033404a8687093a07b2066c54302760b242b580cd267624b449793f311421d1438484dd09ae030428e40cd81821512044c0750a12027c15386fd003e02cc356850d09d2168c117808902e615ac314890f02fe07e40fd80cd05fe014c068892f145220ec142827101a604ec50540cd947632a46868cfd02ea0a341b980e509ae227c3eb409f845e027a059c2a70dfa007c02f86ad00ea1424286850709d2168c314822f016629d46c48ced1bb202244878dc70ad20dcc06687d71112227c22785c909ae01bc69580cf061a04ec5b240cd81d20c2400a83df1a5502ce15386fd003e017c03a85090a1a141c28084e90bf21dec0598a63149a28ac2a186871132249404e890f0702296c2b4837308ee3d2445c40b3854e1bf400f80750a0e08bc05981b3011201d4284850700be35ec35684e90b4616ac31485f9045e243c6d78569019a374404f8c7502fe345429685c90792228c44580e6819b11dc2b481450ef614f41a5884f27e622243a2851f01cd02ce0a2877b054e1bf402f80750a1213a42d185ab0c5217e41178543012a2f7465f82db013a243c669856908ee0d2c42793f311121d140738705079212742968ce6813b0a9c37e822f011303ec0c3809e803f017c03a850d0a0e14042fc822f054e007c6e68de719c20254535405f8bd60caa00fc6ad00ea142428685070a0213a42d185eb0c5217e404e805f1b96337c6be801f05fe2dec68e401f983e18a4044801f16a9022614682d3028a1de42b9933b125e24d43ed8de501d203941058015019a321c1ef8d1c803f1de43aa822f003e192c643401f851a307c16981450bd6077c105891d0662085c0748015003e27a404480b280bf17e4314807509d21404283850d0a1202740a287790eaa1ab42f5822f01f2017c0ef81170366305466a812b04160a34424937326761d742b98709169a0c2c6a54117845e17ac03a85010a0e03e40a286ad09d218a42fc82a70a8602545ec82db0416045c2c68573044a2c6409187451252) (ReplayFast.packedGroup 6 0x16c81f850d208e063480c851b84c62bba286c5f526b2413c15f873704ca20c40c5937b1f1a0b14826450782be16d428784332615137e02d800f007e17d44ad82bf26b247b407f91028937126c001904089630cbc8fd449b80b6000c2fa800f007e256c15f9359223a03fc91f439d899e0e7436d4493899e048438e441b888e1ec21d7c18d0f790e6e20d81e28587003c8044269899a126c825420989620fc202dc4930bea21bc249850704ae016c00080130412086c1b4850c8413086c0b983af0a360774104907f23fa0b0c87a405b8926141c12b821b01b209a402d84df06d310441d284b706d1016e13484930a3a015c06c821b0c6242248428f950736149c845805b0f5a4232293d4a5121a421a28ec0d9043606cc00184de84d3124c06c850704ae086c2fa810504d2000c83f80430a1909a61a683af0006131483f91fd04d243d228dc45f0b46194a26fd1f920fe137c8fa451380a61ca2283c4930a0e003c00583f303663e32286cfd323f2123483f450789260364282c4fb0ccd14067ec9085091a487227dc03f00864022151c41101ae0a8a27bc6db21ed124e3d685f5275648248f084932415041620883eb07ca04141b544f58712516a274c00323e1137e02187be891b002c0c5873518710fce009800f208109a613483f685330e543744215808240a2085c045087a042a073c4cf042902d68a280e7090a02d48ae90c30532456c246804d0b7e137c1f9843b10d6003c1ba91630c7a40a40fd805d0f11123600e8fb90016137a14cc299008218dc81480f791be03da14cc4e503663ee2085c4c10f4e0dbc1c483e91ebd03de3c883a3058d039e8b380e722ba121405a914522d2455c861851f09a2099c0d5810b111e225c8b192a1106212343d384c107120dbc05183e922b60a6407b44d5899a1bc214cc2990c6d069626881aa81cf12148ae81a522ce455c26a8e6b0f4e458c1c480e722b61c849e441a5a2ce12148ab84e921861344133871f034913a69d590c309a2099c260827913de1b7411d879689cb002c33344e38dbe064c2ea44df879a456a26ad1452186459413384d48933003c33344738bc611ca200c04504df1004137447f8486002c0d88472835f0bcc2df843325ee12641c34199835e11fc0cc8ee089870bcc259cf4b0355127e04485be889b090c22644958162206a226c6030c0e4b1c226448da186455c9fb9164834b457c37391648203069408044819cde179a23ec2cd0b7d02d68a780b522be45142f3929922ae1b6c8614479917a179a21fc42306dd07c63ca81f087af079c57e426f87ae21ec30940b5a28a457405a848504de11e48ab9165048617f421f92d3028d11e613781a99022349426081a90c2211e2137cc750e3e09ba21fd16909863ee2218c43b009909be8ad90c3099e456c35b9162837f0e2439d4147831606fa07acd2727e210c201ac8db006902d68a79167028e12148ae9145016a11f43038831087e03d42f392990c0e20c4246818d114a180c693826f21e60efc26c917c84df43cc1df81ab04de3f1207ac607106212340c6843f0c06349c2f3929901ea1c648b88179071212ca23ed15d0c0e20c421f84c308fa3f141df8fba88fb181c418843f0a3e180c69385e72532062ca35849f0e3e45b221fd173077e462a05ad15d016a11f421f851f0f4e0e24240818d0c0e17f4301879f116a349c0bd85d50d6606aa240c7a7071245e434f90c6887f45cc8c09187087e179a23ec1b3092a3f042408fba816b02d426f8215099a11f42618fbc88fb1e9c1c4847d0a5209948b644dfa302137c1628fc689bf45cc0c584fb09bb0e243d344db8b5e4e3419244c38986509a24fc4cd00f24dc424f40f588fa09942f3916f01ea45b2240c18d09011366266843f111e06aa26bc18f15dd051e8b3915d090a451426b814722be06348b2822522ad051e73585e7254213640d9814689b33ee424ac5e72532125226bd167090a45148ae871f09b2135ca1384a709b6180c96383bf063e45b226dc42d22f9051e073814722b5135e26c84d70926455a26cc71f1cd6179c073915b0f6a458a26bcfc5090645c226ac24313dd130e253832489670e1424cc4c5035512560c5946b22ad124e121826513dd12368b783bf2309122e0c68aee890b000c8ac4483831612061328aee88fb062c577447783b225e40b8446f82ee17ac4a34213842605c222ec3950a51115e12a93270f4e03bc109431f899a0c7a22ac09d00aa15c40c344538fba16fa228c189030606140ef82590d71113e253842c805f095499387a7005e084a225c6710e620fa4a3344498cee095426087390ad9110626782631d810b161db87a6824f0b140934429899a0e5447a934684271304109836e824f049c20dd371288910663ca813280b7165402d945a882f1b74950929906f620840bd440980161d0a1dac0370bd21792178c43305e10cc61da833088033d2c37842b7891a006a107c2b7041d0fee2c1876e87e741c421e915c87db129c14843058b060c1201cc4d125421f3c94c837d086600e21f0c63f1c8a24321efc5a90c050f769b28158879717bc31243c585de120a1d9c5f5054506d60da833529110e6624685b4871b0ad411b437f8bde0fba14fc455053d0dce1b5836f11260af428283c486af1a644a2845b08a20dfc16f836886ab252c2da866e86a7))))) (q (q (q (ReplayFast.packedGroup 6 0x4c87d8121095a487463a8ffd24ce06cc93a40d380ce002c009805b002a009411880d3031a03a4090829f025e056c63a91e882b73fac0d9923e825f490c63a924481d3442488381b31f51034e033805b002a00941188013221a048406984d127de4ac454a406780b60054012806720fa011c84280dd831a1e1c82d4069a12642440d98f9680cf016c00a802500ce011c0038881059a202c39e8069031a1b6ca35808ba1fe31d48814069808e001c440873d059a20bc90e85f118ea43ec034832f27564a2a033c01500b6009403380470c261f8c16688d110161c140018521011643cc3cd80e907160b3c069818d025e230c0f281e104ba0ae4420877f1091034e00a80d318ea4942069c01524e649940d9850080cf011c3df844303ce171c886402582b6019c01280d3216242540c6906304c6133c2954025848a009400991f3048e098c09084cf01ba1f4440488c3241d091e895912d031a31d489884b728d64c441cd4245848e00960129247221631d40c681210561056e03380130016093c0ad90a901a642c47ce830720c61e0c859415b8026002c0ad834102420f441f58c751cd611c436d87831016091494444719fee06cc92d43eba4fe49747fd8783060e4a1a1e8d26d0a7631d4405824524e10d06896912b18ea06348988e6b044a44ba0adc1e70682098c41a8809258e4a440ad8afc868344ac0c68afc8563493414fc72d1149093e920923b03663fa2033d1e32106010c2f1882f00ce484c735853080cf010c14f401580b60054033824f06820ac482d82630fea223c44b929907d50ac6290804707a20ac484c8c7521350ac615880a087a313343918a948683093c19dc0470ccd0aee21d824c849f420c033c63100ce10f400580130086148411885152616093c87f8c7509363eca127d1f918ea447209bd11118ea444a033c6310016004c1b8817300ce47cc12785f11cd631d415d8121099e098c210827d06822c8c0ef8136857744bc89882f5077d093e9098247888e0aec87c4067a4763fa4012910b284e31d409084a7049e4932012d24b2216111c28e401580b600540018025048e019c0058f9b00624272123c003008e001c100909d041b0a44253833b06dd019e38f907e804b016c00a8003008e0834005848d004a1c7c0338246876322041264247808e48f42908c75247e1e6c8834025808e002c31987af000e22040d8880b0316000c8f885210522129c1b6836f07120fa401283d0841b016c00a8003041a124c1d884710a4208c40188ff318ea3fd41238faa88e314841189257222e31d409084ad24b10ec67f38031247108360238007112e083438f83b108e20d347e94471898a121a1d8cfe5069a131454a420da3e2123c14840158006005484f871f215100560018043041a00540c5848d0362202c1d8871f248249b4a358c7524e10ec629e923b18ea51ac930420d8006083400783b1076b1c7c90043b180063fb492a923b20a60ec42a9834d015615f42388e6b18ea497c93083b503120892106c0430bc620bc106871f1fe249041db911f0f4e0cbc937420d9fda495491d834d098a083488c45018086140229ecfed091a497229dd11f0db649aa299d20f21f247cc3c18307242914c687c832f242914b626684b7152914ae3c1880d09ba42ca263c01320fd11d63fa8439900a2292039c5ad0c9a179c32f847508724a842a0807306f6131c9c0449b89362d2228ec1e7188e4d143304515887a27aa018cb490062509a25bc8971062223c94c946b02b6515a24dc3e90b59124e005801301a9123e25394271fa9035606a8c728767004c8f943a187d24fd2140c2810b7d0e76290868c806b111c0f3803486d3212c01893ea86770fa419d4031894e00c214fc7bf241d083613183f681af1ee430e40c7809a43d202dc05b0bea0da420880c701ae0eca063c05b057e0da2042c6dd0db1016e02d914500b640a402d80c706d208342fa8085053e455c861839d22bd0a7e2fa94271692155425b829f065614ac1f34085801e0da404a805b0bea4d640b9915707423ee4042818b0a290da602d8484841b016c06385f510de456a063c05b018e40a2099c1331fc1031e063805b20e200f400780070bea1b04266935922cd031e02d820d06d2456c063800f001640547c58513060e40b43c1902e86d3016c8ab420d80b6456402d915b2052016c8388013007a001c44b848f0bea4eac8b240c7a0e2456c81480050436202c8b1820d0f5a459a02dc0c70a3a0da402d85f521aa098c26786c10faa1e7c41880dd25261fcc08f81df0ff227aa063c0c706d3126c1b4851d00b617d424990d48777000c8c943698a3a0eec15f852c84af0da412b452d80b614c4296805b0a6640d483991950012079c09082bb1f920d0421983a9287114ce02d90d48a63016c296805b0a4e178c4059073041a1eb48cf43bb80060eea296d1950436466a293c03f0086401a28ec05b23210d762df92f710d613341ae450da06a00247e440c78bea21bc063449b80b641ca1ddc05b2325031e02d919480eb0eec39f405b893617d402d80750a1a031c00182a321e9143607f8263099e1b043cf83eb906205ec0ad9290818f126c06382bf8bea0412063c05b0bea43d482d801309760afc06391031022440203ac49b0bea137c20883eb07ca14ac03a44df8006477a24dc4df0936) (q (ReplayFast.packedGroup 6 0x199424640b383da11c4232809503ae0304243915b0b764814903834b0a462fbc05986350952482490585750cee0c62243c471001e07b4232848708e21194226848d81a6070469390c3220216e42918677098a0c62243c48722c60b2c917448781a6430c21a910288cb000c90691ff01a644120f6c1fb17ea11942f98097160a07b2122c0470489100e05a8341206a465c7e482010012100a240d03f0082478a23ac677220111c61fb9194820f48640839230840f43e48819105040e43fa03cc39500f10c6630192c7056a08e418c84e686a3133c301804d1a4e0d421a6c2530d5104562678114845f01ac8cb411788be06cc0ee801e8223117c0d981dd022d0406080834d0392044429a417582ea08bc2ff4459808e09ba224c36d127a4b3446f860082bf0c9c0af854d009d111629384ef204904f621d813c8887147c2c7938d0cbd100601e8400810b021434544358a460ad424b43f787ee0eea20bc65f0922180a200c0090136318c31943fb894e0b9a1fbc0d321a90e4625784ab072223ec28c935c87e7225c1cd43ed89824bfa178c39505e102b62df92f7099e013405684a487d710cc36342f185e20de21eac44700990f4e004866686cf001c44b8881074e4e8439484c508660d9a1e8d42907a90d9e25083d3094e0fa41b34109856a04221e6c51f08010d661ac91fa87970f241dac06b01690d66a5291f683330d640cc434183660ec41a0800322d50ec60d983b080670ea44a2803307050ec6013834122b100ce2be80830b6600ca1b4c09d0b110d4e28f826e868b0d3429a86c9020100ce28185ab00650d060d9800300d647ca0aec83102b904f609e84c512ad0a7e023829e867746d48d791a50e323f2a197c041206d0cb60209040864706f48c6410d84ce27bc0868278855b0ab41fd838683e3440487d90d503e23e9a18dc189062f0e24486400580120012187c03d20510b66143934c85ab00f481b42cf807a199a0dac551036a0612166c3a306890a9e88e801321bd0046153801084cb0994162caef177e27ba15ccfd30016464a006c00d201600247cc42b3a56e069a008cf8d00223f4a158cfcf001240f2153c00920810a86090829f856a14943b2424f8d0216fa114c26707ed04f6292813d056a21f496389150635088e207837e84430884111422587e61e9210ac02f089106fe2ad83528287011c10a402f805e0d8209dc40f0795048e02082d4802b055c00a4113854e16da062c143018903fe19a876a8117016c8cb40318062019e02d8015232d00c601880030116019a050c8831529022e000805b01aa02d2033c015232500e622c93e28063005402d919700b602d401c8003002a00c410690d88063000c023801501fe1e1c0c78fc9232a00c48c94039802a4642018c3ed27d50056091813b04c6122c0338123022600c400a805b016a133c023852100720284045411380b602d4091813b00ce00c4131848b0006044a045c08b2439044e8fa81130016083209dc06700b602d42908047000602948ef412380ce430c29080470006029487a4113a4060da47ec40d58a42029632f938d0b59019e127800300b60354005806721f2098c3c186db101620243e992f7258e4a4411e8113099e0a8425280db0a720292089c24f00b600c406a800b00063f5c299920081ab093c001805b0e0a019c0c690f904c61e0c36d8741242a0cb440191f3047613043d386a7116a06fa05dc0bb0225034e267845326e21912045cc75244101ce11a807280d3133409140678062016c907403181aa022c03480670276016c05a800b0062034a06ac08b00d2019c09d805b016a004c290852d23fa31d487a822923f1022e034806702760f34861804701fe148426a895b11020aec045406980b602d409d806700d21c7c112833a80d3000c034800b01aa47c2034c003008e178c417825d00d212c212ec00321e900e601c888f0fe9019e09d801504ba43cc8ab84cf0a42011c05091e90be2019c18b8039111d097626f871f23c1056e21a91f28277093c09d805b242a090c4f7826321f104ee14f805b049e097409d815a853f016c162815a84bb000c1da91f2849f016c8f1415b800647ca069cfa7099e4c941f483cd00020c3c0ad867b01a63f8209dcfd721f2062c13184cf0276203441583890f4e14c2123d20b18ea481a122c03f2089089600580311fa901a633f804700d2001c1004069a3e21a8403441e5899a133c88e415b98ca3f7200ac05b002a02d209bc045007a414a097c4dd2429037621b844509e20c8a069c4cd04ca179c20b848080d34824a52920480cf4d648f640258e420b6200ac01500b6009403380d301ba04dc02385210a5a01a4074815b025e1b6a0add06d18ea41a2034d065045201a209bc0dd01a6148411885150a5a022a06ec0d3008e256c440813701ba121c15d84cd00d104de21e804712b60ec2069c04701a6425c290818d20b6133c050909918ea11d484d412f90164bdc3fa41078a42011c074c43b0c99034e21e852104621454985813680d342d463a90b680cf034c033800b0026005403480e9031a146c82d40e9a15642840d98f9e81a7019c02d8015004a034c0058013008e148411880e9031a04bc13181210db61e0c40588090fa61f9c97b92c712a6041c2519291047a0aca097d0ff18ea39ac8818225220103a611885210016) (ReplayFast.packedGroup 6 0x19402c83ed09d1026e02c915b00b2040403284e9241a4bfc253824b05a101f602c81012419019602c809b2085016602c907d00b201f403283411fa2478c00583cc80cb01940ee84de80cb019406b903e80cb03ac8ef803380ca00ca075c28d01b30b3c81f407d80b204048f740658f562514058840d06ad016608080590282009c10d908900ca41fc38f81dd043605d403e908505d20362032c0eb00ca3e52075d07f043605d40ee807d210a3e5417490870c7e0fa41ab4065868a054a02cc0590202009c03240d7807a03aa032d1ff0bf61f8c87a915905fa148c03240c5807a035a04dc03d0931016602c83b1079604f47eb40598e3e040402c81b3043605d403e81dd0136003c0058f908137086c0ba807d03ba0b3c824407d8bde103c027804b14e60dfa02cc10103660164007800b00f9016602c81dd0cce010c814407d83ba3e3202cc03d037a04ec04d81510362184c34183ff0ffe20bc46c87bb268208f41208161266201640c48191030a060c12c81df047201f417b80f3018904ee10d8fe3020609646a48fb881af026c06b4139831213d2081c1b5030d040608091e10202137c080871f00a206cc8c8907d23ca478c7e891570016011400388810e7a040c8f48e6b23d5040e0c980450016148414885e304561bc434288d104ed04060809195077601448399197228a435429082310242466c2568c75233d040608084e92102040c90090f722b604842908231095a091a081d0810bea0414821800f0792040c905915b027643da080c027027241fc08083cb23e5040601381c90f5a47ec8fe815521ea0ae4135810123e905560139159004e1eb48fe813b21e904e60d98051027204f40a0c3cb210504f600580938cce010c05a40518bea1eac13f845b01260b5c028413b89a208a209cc3cb1fad040e3d6920081b31e549474087a1ea47f43af91f480c704e409d8063010e036408183b5294a03640aa91e2827704ec0318103136604e4031808701b20d0408194a5242e47cc8f18fd7242a002c12184ed11a61c7c3c8920f0712138a09dc063010e03641da4103810e0f2c0818063010e03640ad4103810e0f2c043806301b2478c04381390e3e040c46f8039058e04ea081c0870e3e06cc031813901b20f2c8f187050b7e181c3e992f7100220c490b920f1fae43e490884d10d2a1a741339463251e06c40dd853902060d3a09dc063010e03641d8860710024844822920f03b63f5a09cc063010e0364067c22f0169028637286bc810f018c04380a123c22fd412c8c750be207b40fd91e323da455c06790f28143018c0438c751cd62fd412c81ed0142465490092092416456c9bd882f21ee4bdc13940a180c631d47358bf504b217c40f681fb000604e405a813b0142440c9198c430fe9028626680a1152a1d5444788970caa4a8441884330cc24dec880413ba3e604ec87c4139a32e467c8a290d5019f148405092bb13d5021e031808723c247a406791e3086243ca067c00323be17d49ac831f23d9021e2388087019e480400191f1020e11c4043915b019f000c031813923f247cc21d80cf136647f46c29158819f000c06791f28277485c90a82f527ed04e606985fb0b7e21ec97b810d025e43e2086c0d32185021e238800300c617d49ac8087241647c404a82a30b76410c2fe800f25a60594121920921ee19e4260810c810f018c2fa93590006021c8fe85f506b9021e03185f526b216fc1a8886b2206021c9b8842c825f11ec29083a0821b13440864111801e4e4a043c069010e143c21984ca821310ec3a540a1899a028435e40cf8b7e4adc218843b21ea43f420a86b7093a0862052c13b019e012a031c109014a018c00184c9016a0d048f982b908b1018e0528063098a0424001811105924562088c00323fd042605280b3076a042408880a50166066438f81b3007204bc46f837505161dcc04082d9273a02d406081390a460b1c16f836f083e15742ad81d701961e8458e823b06723f5c3ca81d0825f0ab407080b50182148c8f182b5025e104c90b412fa25a148c15a8d5f0eae44c2084c0a5021200e446f80b3058e100a084c111014a02cc0cc91970a3e02d48c8919f0212466a088c0a501660f2c90c4107808e0352059c03908be018c0888383029613fca2040a58166000c05291f1000647cc8ef91ff016a43d426783cf060205a48fc40a58166041c5fa8259014a48048f0920d0a3e456c0238825053e08e408f882f02824adc55540a5820e11c405980b5025e23b414180a523c504be05a8bf504b204bc2918301056a133c11c882f256e4bdc25184a706de0fa40d390f8825f2fd412c81fb2432148488284cf080a04546bf800f0016047c25a8d0b03d5041e23880b3020e04bc90091e10a3e456c02382b5027a090c90484c106de16fc1f482b2827b08dc634882f094e4adc1e8412f820e11c4059829b025e478c8f483cf21e504be29182b5025e039c15a90ff040e04f411a8474825f43e434f8235025d0a6e05980b4820f4834059810722d102ce23881ed000602cc8fc91df23fe47c417f9159046a148c21a91fb23fa19dc20b40b381664bfc2538465091a0a6c8ad448d81a6197c29190c28167000c23280b3044a41048ac91f10a4600fc3d490f4816702cc243d1e10633034c87940b383da11c423280b32052412c8218435209e))) (q (ReplayFast.packedGroup 6 0x1c7c01292332412049c8f540258bf2036438f8025006a00ec07a867d0136044c8f4403ba46e483409391ee806b485c900812723c5009638f8061246e0094906402b80de001c2fc80d9005603a438f80ed0d5a01bc01d8073022648549048fdf245a111c01a81e7111e100482692ff07f64592089c0f5021b1e748b1407380de00ec03992151fbe1644826803d0012172a039c0290b8a01bc2fc81730e621e742fe85fb058a235445b932d22ba16442f9810d036e07f42258605046601ca086c2c504c2096c30388310bfa22dc0b8816d04760624347868b046e2bf4255877d0dde0abc0f089da820b3f54002904281eb180c1eb88cb031205bc0b6823b036e112a076c06f00763f448f091e30bce181c01a91e90b2240fc00484bb22ad03a60158061808a136a015c0e900564834037803b1fc648642f385bf006a48c42c8800520a100ae015921880772d240e98061007503a638f80dd8502483206cc4c10f4e0d8469282550bba06fc355402b8df212f43d580530055035e02083f4818f1eac08b40c580120312056c32f238102963d5814a8117055c1e5406984aa084a031c0630025016e2848112809b48340d98fe2800f41cc034804d232a001c02d808a810f4a6438c405b800e016c1da402b81624caa003d1a1000e00ac0434093883e12f41b740078776465c04381dd000d013e10d804f064e088c9d08355003a0cfc1d6400786be181c00381b30a19021e026919480fb133c43587d325ee198431e82a909420374252404d802646348c885bf0c0e1f4c3cf804d21a9017e3b4805e809b0134131872b054901ce489871080d3004c8c6406582424d241c5404b8cd2190c1e040438be624ec1f18303080e0be2019d0b906a642c2015c045035d007602583990149004e01983f70026007483e4013803a010c263802b003a010c0098001006601941e480b50a42423c7288029056a01ca032c001079202d4290806518ea01a48464065879202d429080e9211100ae00e804300660b0c841802188220dac1b78389094e16fc4358379086624fc287865e803b010c009801d23be0084140803280430074021800f006640fc8f1841100fa0dac1c485bf10d60de422380d3222100760108043006600740158013076610f48ff800105e500ae0198281003a008401992190b7e4bdc05a90f9099e16e200ec0330086008400e83b3087a004c063401d806600840328e6b18ea0a04015801d241e485c90a826b21f1019601080330502484c1ea90f88043010c0198021002616fc43590f50cc202b422391f8804300840198065082201f41b5836f0712129c301830b1a4e48c4173916280cb00cc0218021010e003c03281eb0be608d4408904c810f00840218033010e004c8ff91fd05964562043c021008600cc043841100fa0dac1b78389094e180c1858d2703c648ba043c00f209e41441659028804317d49ac802080cb412c223804d20310086021802b0066035c0328013044a00840f794a10a1e10cc98589eb054d00860108e6b0136067c07685df010d00862fa802107ca0f9c2308210810f17d42bd853717e204c4219808723f50196019804301ae004c2fa85e701264a84223806481af17d43828043001e00ac019801d020a035c3148e6b0052413c8149047209a01a421684cd0c0614a436f839081af09a4827409386a2446a032c1e506f9010e001806520fe019433380430909019603280f520f9019607a80330126019405a409381ea024c03e80d8812700cc04985bf0cea1d6c06b40f5806603d408683c9016a101482d410d88fa03d6086803301ea420c208836f089a034c260906a81eb0434841907109f600cc2f180f50ffe20bc269908a821b0434019813500fa024a09ac09308220dac1b78389094e04d4021830b22c504d600388970946143c1f5893e821b199c27d830e821721b41f94103807a4112080c1bd0ce100ae015828f0056455c015863120f901961ce91e280570194005810100563e52080c06500163ee2015c06500660404005801300023f5c15c810b1fae10f47ef8fd70a4203a49858fdd1fc2093463a887d096a00aa080c00b001e004c15c8f8d02020fb47ef4101857e19947f1406580ca41c403280330202420c31b86091a4e420c3fa905a820304040328033020603d6086908f0a460ad4165908d0cee03d40e0410d86ca1412080c03300ca3e5484581010207000c83f41018486040484782b505a21bac25392ff09f5040612185f50202421c10b81052011040628389b32119035e43585e306f20c3c1c48396813717cc2e1406580ca035c24240658066035c080810300ca08ec001867f0052087444b886d008643d4777809b099e191c8fe9347094e1ce48fa4103808611fc00191fa8203035c075c0031fa5035e019810d043a181a04dc04309aa4c3ca2281e30a22146421b839327010196021847280b3090c7ef403380b2465402c919100b2033c019805903ba0eea019c0590202026c1a0806520e600cc112914511f2451415590d48137016403280d704363f24839809b079a465a06bc0590776040402c84451f921c7c0818259228a23e411c882f0bc6026e004903480cb016408091a080b3016403291e080fb17cc082406580b2420402c8065020201f4900851f01c20d2c05a80c121ee0114150812104b204d459c40658136) (q (ReplayFast.packedGroup 6 0xae003801500560fda023c90b226100ae01580070bea016c0938351220500ae02d802b008e024c09391670a4201b4131910280db459c1b8817300ee073408e842104fa440c267882d0f6e0452023c05b0056049c8b3904f008e48a202dc0070f5a001c63a805b1366001a02dc07d00b216fc95b80d520524584084916280b3242c87c4057819200b4036404f84ca242c88140478a42035a01cc189018900ae0939216803f0a2c0d1833c800f001c04a8007003e11bc023890b21f2406401c9104803f001c04a80070c06349c015801f00fa0ca4007904509b64142023d1e3207e0104027402b813610fa014c4790ba5008646f828b04bd001e0108157000e00aa010c01f004200a48f3921b0916098c87e402980ae0084902801f23ce00a47ed83b7284e1e9c25390fd07561102014d1e7005248a40d483ab081243f2014c18b21fa22943cf810a8043008400f8057008e00a42fe92d301a643ec1d790188053015c0148021003e011c24384111a4a4bfc1cb80d3094e0e24880824300e5011e8f092030c0e1e7c27b4021803e00a4023802100b20edc5a487a707d2034c02d910480b301643d381a9071217f429492d30266413a02cc5fd25a601bc00781bd0832059402c8fd080df40fc82680af1f19011e00f8057008e13040d494270181016e88081012031011e00f802900ae483490485fd0b7e1cc496992f7008e021c2dd8b4907d20a22023d2ff07f6456a014c047003e181c3cf80292436479c36d90fc8053011c303879f00ae007c037867f0f4e34941c483e9011a033c014805b240100a60c686031a4e17f445a92d3005216bc000816102c6122c19281ab03760a14243826109d603e4136408da406034c87d406f8c0e1e7c06380cf00de478c36d90f880df17f430189150c0e20c43cf88b70a3e01bc46180e721e61364046910080df478490483bf26f601bc90540cfa3de1b6c88240c7a446479490f866522bd02d61f48d24808f011c3018d27284e026e253809b0169011e02b801f0bce4a8402387a703520e2406080d3288a440a060cfd523c2120c90540478bfa4b4c06080d3008e4412060d2091faa4784057c243028d026e60382e72431021e2dd8f771fa9015e00f871f010e086c3018d270166077402b83a927d6129c02994310701015e02b85fd15fa4b4c04d87bd1cf602bc1eb92248137412c0f39008810f1c7c1a0801f010e3f6c14b84e4810f0d0400f805702e604fc2fe860725a61e7c04d8d2507d2038406080870002058c0bd80c704c608cc87c91050a3e2e42063c8ed0169021e04385af09ca3f5a04dc603122a181c3cf85fd25a60d0402b8029013600040b1816102f62bf416981b905f6031c06786db03e1033e8f191ef23d63b9c476851f041e1732063d21f0486479204dc5bf0682021c04d84e51fbe19947dc409b83623f42043c4e51fc501ce3e190f3220a0b44861405b81a643e2027c4db23dd00e602084da806b130499387a706c2349412a8903021e016a015c02b240a48ac8f390fd04c6133c3ba402b805600d42078d25009d00d687e890b23cd00ae015846f006a01f4039803880fb09140a1915c80e7242c26d90f880c3403c0048f9e806b11bc1a09219028600d2015c02b052e018448590fc80c306bc924402ba276242c92940258246040c841401f800e0094067801e804b02548cc400782e617e4012800700e6018403e81730bf201cc015809b1216021c880409b8166121a046c06f2205021606991e080fb17e40b98073211e422c2f3860325324b1c83e84250f3a4162039c02f01b201ca037c2590b7e4bdc3988725094a1c3c11984c50eaa0212030c061005601bc03e80872202039c904408792161e74861407da1e6039c8f0406f8dc243e2030c02b0072242c023d0f92186011c26d40398492478a01ac03500d6486201ad03107a63f1a003c00708e1007e2f386032542349c8ca808d21a9001e00380b30e3e007c3018d270bf621ec2f39299228a0d04097833a803f001c2fc88df0072031c01a8677058e170c2fb846b0682007a01ad145006a01ac8d2879d236500d603591b6804b00d4012806f000e179c30386032542349c030890b02ba440a030d1ed07364782012c1b3004900ee30184c527ad00960b9806f000e0094030803500e6179c303929900be00ec0ae923301ea48ba030c035004a086c0d980610bce485c90791e3010e3f5a039d32706c201a4113859a80c3011401280350bce4a6426d803ba46e47bc91187191fc500d6012806f000e00d40308173042a00ec039807d083648b408691e880fb482407a920680e7487c07a921c80bf05cc1b182dc807717e40b9821500c200ec039807d00be026c1b5836f097a0cc204dc40d080e0cc41fc407da42a478c3ce915c80e7179c45e9299254216fc01d80730b2217cc03e890b013604141788fa681373f64002904680fb3f448f082f123c901ce2f388bd25324a8490792011fae063c26b8395268e0bc42ea8259098a170418e4061807600a49068f1323de4414131807d101620bc212403b80c2037201ac06f000e009401a81b302e6085401d85e7253201cc90a921f1fbe086c105922c80e703d4026890b118e43e2026d1e3043647a201dc37124320134911821b031e0f5c918403580de001c030802ba3de242c882402580de001c01585f901b2) (ReplayFast.packedGroup 6 0x1d2004c049238202b401a918d01723f34004836700e900d604591c0806700142df4027850e0b640778818804b25b4a3d8082803b1e0470783848037023c393400180060004845907f0027004ca528034801b0d0c160814e800300041b8801b0082027c009800d057a19fc02b801d006616fc012900d0dee3e72012c5bf09b60152006c0131126000400d8013001a04940e7807f0006428c7cc909f05324282006c00d004a3e64805803d07a5009600086030b7e349c9e587c70b2a0e3c7c9400180264204000805b112604940068025004e41fa012c49f2121000633f805b0036420402581750002004c44980730526169c03e862f001a0094333404b80260684025407d8a2e0394313404b80960612039c0d9085e15f42d1896c80b7016c84040618026169c0cd819d0f22183c2b383a308ee07642e083dd0406107c24a853680b7004c000801b057a19fc00e801300ae224c01286030b7e349c02a84c3210501567d186f72025000600980550002057c019c0570049000602a80010bda004c9ac801b0cfe00cc44985bf00b6022406a80d7214d016e00190a080ab199c00d867f0bda004c9ac803302ea224c00186030bce232c45e8055039e0034030808d2119015633f862102e21cbc11d80730d16015c03086df1f420024808404b8026060c1868203038e05b2019c01303423104a1f829d061a0332014cc67032e015200dc013012607e40c181f90bd6006c3c5864e8037004c0d080330052059c2c5809b1126073c0fc805b0cd205ac00d858906222474219804b00fa420400686c709e6033c7cc404b939a118433e86ab097212fc0404029802606840c4809b0066016c44985eb02e24c9c4bc908b0cae00a402580fe8053179c95088bd0146520c01490af09e6429a051d0ab2142419485b84f30145012e009805b264e012a04dc05b00e1024e9a881d9018101c6009803512c24d442d3809b009707e40c382750cf900ce2f5801300661e442d39421074a0674049809b07b202040fc812b070d00ce00982bd0bd6170c0fa805b006601c40c3804b0cfa09d41e1404b80260ef4019c013057a07d410d85eb0b86016c449804b0306061c27c83c108ce0c1432780c900660344622896c8193224c1e081cd02ce05ac04e82b70cfa1aac17083c7010500ce02585eb00b6061c00985c3057a224c27c83c108ce00cc1c286cf0bd618942e1817109c20b9434b85ab0e9d00ce10d805b00260af4449804b030e13e41e083890bd6170c182864f0cae060c0c4800d004a00a4019404b80260af444985eb01920374025862281bb086c06c8643085503664918382819307e4009935103b101c603881cf0c5e17ac2e1889303f20b6c0e182e512f2107448783c0811b1e4409c85a680b7023406494a52116004c4d985eb00b6224c06a8003214e428406bc1c520bd035684890971f2e0824127408d811a004c02088930bda016c4d980d52136425c22e8f9681ab0104009808d112639ac8458013136617b402d908d210a133403c81c51f25023600980410bda016c3149093215639ac046908b038a4182020d0811366000c8468013057a41fc06a83f100261334227805706de0db4207838901ae403c858804112e9035e2df86df0c06179c43588fb117a0ddc625862b0b9d03562f690bd01aa0c7c85140d5899a1ac411f40cf871e0e5485040578c5e01c41a48423039e015c21f40cd840619ac2f040c98f220e941d180630b4e0674049809b01021d9c0fc83d91239031e003825c8183026c0b640bb80c646ea05bc5b30b4a0cac0a44039872a00e2057c2bd00c502ae00191f48153413c062908c814f07e4a1f857a813f224c009405b8b8619ec02d409b85b6076497240919126018a02dc5c3034219e40718c7f00b5023e764941d02e101762df92f723ae439c07d826704f20714a3789ef0dba4b048ea400b80ba471c04780751f9a002c871914f01ee41dc04f80fd2382095c8e6408f8682077403a405da37e0174036c0d321c5017602e91bf1f9a438c8de838f08a5017602e815700da41dc04d9427076e02ea03ac003237901760ab805d019a01b68df85bf10d6471c223866121c50176036809b00ea029c04892bf011e0174236858506660cdc04081d5091230aa048c091043e08840548c2b269e046c1dc84268123029c0ff8333062607540488c2b08da1852036c09b00ea01b495f805d0156118c199833703aa13f2036c09b00ea029c05781ff06660c4c0ea809100da118c27e409b816e01741998335066e026a05bc0af03fe0ccc19a809b83aa06b404d86e2815f087c11080a9013702dc385408da15e31d4856408783120f8203bc7c1045a04b200ec40f003a0dbc1ed815880e742848529455214d01be19691f280db102c2cc404d809a4782033c8c721ed017e21c81a48057000c015405b82fa1bfc071402b8056001c8ef40599fa641fc2009040809f046482d403da08200f483f402b800e000c48590f4800f00ac0038015228a041c033402b80be013c02c802b0166086c0d9805a80bf017c027804680bf013c8f1405b8bce4a6402f907c80b31c7c015c04f00564782027c04f000e1eb402c81071216430a015c02b0631011e08391568057001c00a83f70056001c02385f50a5d011e02d8127008e041c8b3405b800e31d42df890b256e43e487f82bb2185)))) (q (q (ReplayFast.packedGroup 6 0x14c00740098016003c0048015000647d49108053241d002e007801500d6457a004c00f000e005401880030016018c8e7918f0116470410d80950011002e0058007002a470a005c02f001e005400185a70312005c005802324d24a043c881dd0712415c06280b32171008e00b8015241e003c00a800300a247d2005c00f11260054001800b1ffe01447fb4017912600547ec800f0b4e0014018826709a200f43c8800d00460804290820d12ae0e7c3ea8413095a10cc1f480db023e03cc00b802d017e0dba016cac1136204a404b802c807b0054055402f8062001413384d10602008e00a915e801f008c00780152405003e00380230062001402186ad038a00bc0078063239219e402e400f8062001402181c500464824007802f007a001c01194a50072474a01bc00509a20d6c018400f805e00c40028043038a099c268803d001e008c13c864513de1b74253823b006e010493c402f804600bc002803d000e476403180310086071401c927a808700bc011920d001e008c9038043000e008c03191be808700f40118043008a011c4d9917a808f008c08382e326b101160119277012a49c4083917e8087008c9058031007a00dc11d89ef04b2196400380230cf646fc2fe88b5007a169c2e88042808319e4353403d8006008c8f8402f8046000c8f8800f005e00f40208063004600c490380370c0608ec963838d22b501060119204807b00bc031800f012a05dc011920100460a5426d403782e205bc0db8086805700c4a0d8004801f003c0118003005611c401781f501e247c401b803d0072482201ec023241a001401881c50e62482c8ad88250a4616a403286d12102410c1ba83c2806f008c018800518ea39ac90581c5241100be0038040801f003c015c02302ae018c00391be801f001c0118031000600148f89195240a46fc0159209038a482c63a800f00e100ae0118007237e169c0ce8003005e47c2011c02b007a0114011402b808a0054001809101d647d400284cf00f1005600a800501a6005438f8007015e46fa00ac007015e01d2003c0070056000c8c980070006005417f805b0061008e018800504c61d64949817b0b7e06240ef8005099e00c4131800310d61f4c1bd8661054a036c1c48433023e01ec06f8023012e00dc7cc4031800a00c426f91e50e3e0212018c00323be011401840218f220e8c2d3819b033a013c0104031808e478402f9191006246ec8f1804d012a01548f34021803e008202fc03102ae02ea022c0d3000900c600180050062034c8ef403180c200ac0188003000a46448f091df23de478c0c681af064a011402f8481094e41f422491ec80c300ac001919123c2477c0c6809503ba17f48f38347207d016e6d68004805f00bc22b40358cf6115401a80b1018500d625e82510069007e03185a70336224c013801f097a00d4128836905b5013e01c80628097095499380cb0d4e1aac17783c50cf2073c3a8404981de140c1c2401982ce061400c81828087060403b86d6807f080c357819b02d9001612e8005020e430a01cc89300d21e9c28582d8806b0c241b740338b0a16041c3400d8f220e8c1d2939d001900a630184431a4e12ca010c28b057a05d43c889b30ace00cc20f8021010200a43b6806080671e442b389b306de05641f781cd0b821152014c0210162018413a86d8801f0dd40494005a1f2097401481e9001e001412e80070069003e002825d005217cc297821b005602548749123203e0af40f681952266169c83380391f5d001612e80290be614bc00785f9000a012c03182bd014e07b40ca85a7033a0b6c2ac803f2042422c0198fb0807f17cc0a480b71cd6094c0df80430d5611841024005807e016c002803f0bfa4b4c12e80290be614bc003901721a60c8c088403f84ba00a42f9852f0436003c03182bd03da065402785a7031243dc88185bf007e40742148f88807f1bdc7d3400584ba00a42f9852f203616fc06390e500c607b40ca905d000a3ea2014c02904ba02540078049009600fc89c91352276019c89184352191019e03182bd2266003c89c825d0f2206cc2d38389074a062416c817900d244da01fc04b007e01b403390fe80db018c15e825d22421e440d981dd0b4e0e247d6901d03120314059906480cf018c12e90f700ab1e4418d85a6807f003c0258063009200a412e837100aa019c882800f04ba16fc03690cf20461e7401f91430dee00bc7d9406d886a430a033d13f22820b2c865405580aa018a02dc02b21c5012e06390e28093003c014825d012a4454888910f2226012400390e480931d5c03182bd221a180c2fd88fb11ba0c7c884879108a20c5a014c25d00a243dc2fa800f06ba440a007c25d012a1eb402580c7001e012487e8029057a438a014c0c7001e012412e90e31126014c02a90f7203243ec7d390ff072a16fc37b890d009e06241ba81f30052061202ac411072e0c841b9405380a60292025c0c7001e012487185f304ba14bc31482bd03da224c2d390fb00ce406482d80391f4d012603190d2801f031c007403580c643a2007c15700c6438a005c8931fdd00268e180090016070496391cb001e47249fb90e2801f472c03a87a7074e0c7c8df4009a38a471c81b8785001e1e540b28243239200d48e18009008346fc01ec06d00e900d61fe863f016a46f2004c0090a26) (q (ReplayFast.packedGroup 4 0x2a406281c52099007e00580631126002401880051fc207147ef401b8016018c0078893002a000c01285b3078210cc02c400d80c6169c00882db03f205fc00680178012003c00191f704f647e2006c0630b4e05c4008946505b60c540fc819d029a003c03182cd03ba003401c82c7002e168400d401180c6003c2d3819d02e2224c19981cb039a0bac0088791074603bc06584a705be00cc00f800f08d2051200fc00f00c600fc01d80988023018c0b882eb001e169c0ce80150016224c01282e10092032a005c063001e224c00480030016008c0138171003e072c0e6801123ee09ec8fc821b18ea47cc010806f04dd007e013800300c6003c449800b0046061c00f86770cfe169c0ce800905b61e340fc907f23f209ec1ac91f723fe273431791f3026e00441a94027803e09540314023803e018c2d3819b013a094c0318171003e19dc005800f0b4e066c4498015013a0bb41a686a505c21b244b640218006132200fc00b000647ec005800f0062000c8ac806b23e61eb48ff82ff0a460f7a005c063001e224c01385a7033606743c8804f05160e8c2b3800b003e008401a8017802e484400b800f00c6002402a9212802f003c0318009002e01549188063001e002401880550a3e48b4398916304e20ad448b8712802f003c014922a8017) (ReplayFast.packedGroup 3 0x440318039001200c400981c5242a004c0048031000a07140088063001e00e403591648027003c005801300d6459a009c00b242d00360c38259047627bc018400180c6003c00680190476169c005819b112600c4002825504a202f416d81f70c1a00043c88389003e27bc133908c8003018c2d3800d04a20b6c0bf81f9002e0004008c005001e018c44985a7033a002c00a802500920b842d5801d001200c400191fd038a012c8fd400180c6003c3c883890022000402b8039003d004603181f701250036031800f0b4e077c00882db03ee0034317800100361e440098389003f002c03185a7031200240188005003e))) (q (ReplayFast.packedGroup 2 0x21bc25290770e1a0b5415886668007000c000800f000e022c8c6400b860e003a001c007000200240188005038a472413384d1000609e401580a1006e27bc30186450dba19e411d8d27094e1aac0b884a5021e1c341b791d08003018c00785a70016000429b8333002600440af81dd28ca00340b84013800a) (q (ReplayFast.packedGroup 1 0xe00780530006000400391ca8007001c0008075000e003c0008009006200140e291c904ce134400580032382077401580a1006e180c2e086791a4e) (ReplayFast.packedGroup 0 0xe000403a80070002000c8e08107229d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40088 : (runProg 6 (evenMask 217) (s40088,get4 s40088 0) p40088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h41 h50 h51 h53 h57 h67 h73 h74 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s40088 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z6875,(R u1 Z4 1)⟩,⟨(R Z1197 u85 85),Z4927,(R (R Z7652 u21 21) u85 85),(R Z1197 u85 85)⟩,⟨Z1945,Z5474,Z1945,Z1945⟩,⟨Z2754,Z5922,Z2754,Z2754⟩⟩,⟨⟨(R Z323 u3 3),Z3670,(R (R Z7109 u21 21) u85 85),(R Z323 u3 3)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5062,Z7807,(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2045 48),Z5570,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,(R Z6264 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z634,Z3859,(R (R (R Z7340 u21 21) u75 75) u85 85),Z634⟩,⟨(R u32 Z1580 32),Z5203,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z5678,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3103,(R (R Z6472 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4577,(R Z7460 u77 77),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5343,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2434 112),Z5781,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6706,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3539,(R Z6929 u75 75),Z160⟩,⟨(R u96 Z1232 96),Z4982,(R (R Z7676 u21 21) u85 85),(R u96 Z1232 96)⟩,⟨Z1968,Z5498,Z1968,Z1968⟩,⟨(R Z2782 u114 114),Z6006,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z377,Z3719,Z7131,Z377⟩,⟨(R u96 Z1451 96),Z5089,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z5588,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z2991,(R Z6334 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z735,Z3876,(R Z7364 u75 75),Z735⟩,⟨(R u32 Z1631 32),Z5251,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u41 Z2313 41),Z5700,(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨Z3143,(R Z6524 u89 89),Z3143,Z3143⟩⟩,⟨⟨Z1019,Z4734,(R (R Z7511 u21 21) u85 85),Z1019⟩,⟨Z1844,Z5381,Z1844,Z1844⟩,⟨(R u112 Z2472 112),Z5813,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3331,Z6746,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3589,(R (R Z6972 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1312,Z5007,(R Z7697 u89 89),Z1312⟩,⟨Z1992,Z5521,Z1992,Z1992⟩,⟨Z2822,Z6087,Z2822,Z2822⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z3767,(R (R Z7294 u75 75) u77 77),(R u74 (R u73 Z495 73) 74)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5133,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u74 Z2182 74),Z5617,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3028,Z6392,Z3028,Z3028⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3997,(R Z7394 u75 75),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5267,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),Z5724,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3180,Z6580,Z3180,Z3180⟩⟩,⟨⟨(R Z1119 u21 21),Z4794,(R (R Z7570 u21 21) u85 85),(R Z1119 u21 21)⟩,⟨Z1867,Z5411,Z1867,Z1867⟩,⟨(R u113 Z2515 113),Z5833,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,(R Z6787 u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z289,Z3641,(R Z7059 u75 75),Z289⟩,⟨Z1371,Z5040,Z7746,Z1371⟩,⟨Z2017,Z5543,Z2017,Z2017⟩,⟨Z2864,Z6158,Z2864,Z2864⟩⟩,⟨⟨(R Z586 u10 10),Z3826,(R Z7319 u75 75),(R Z586 u10 10)⟩,⟨(R u96 Z1548 96),Z5160,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2238 u75 75) u105 105),Z5642,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3055,Z6448,Z3055,Z3055⟩⟩,⟨⟨(R Z906 u50 50),Z4309,(R (R (R Z7429 u21 21) u77 77) u85 85),(R Z906 u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5309,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z5748,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3235,Z6658,Z3235,Z3235⟩⟩,⟨⟨Z1154,Z4878,(R (R (R Z7634 u21 21) u85 85) u89 89),Z1154⟩,⟨(R (R Z1919 u69 69) u97 97),Z5446,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2676 u114 114) u115 115),Z5859,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3439,(R (R Z6827 u21 21) u85 85),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3503,(R (R Z6889 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z1201,Z4933,(R (R Z7657 u21 21) u85 85),Z1201⟩,⟨Z1953,Z5480,Z1953,Z1953⟩,⟨(R (R Z2759 u50 50) u53 53),Z5943,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z335,Z3680,(R (R Z7114 u21 21) u85 85),Z335⟩,⟨(R u32 Z1420 32),Z5066,Z7815,(R u32 Z1420 32)⟩,⟨(R u112 Z2058 112),Z5576,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6276 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z3863,(R (R Z7344 u75 75) u89 89),(R Z643 u9 9)⟩,⟨(R u96 Z1600 96),Z5217,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z5683,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3109,(R (R Z6480 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z989,Z4633,(R Z7485 u77 77),Z989⟩,⟨Z1818,Z5357,Z1818,Z1818⟩,⟨(R u48 Z2456 48),Z5788,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3317,(R Z6715 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3553,(R (R (R Z6934 u21 21) u77 77) u85 85),(R Z166 u3 3)⟩,⟨(R u96 Z1241 96),Z4989,(R (R Z7680 u21 21) u85 85),(R u96 Z1241 96)⟩,⟨Z1972,Z5505,Z1972,Z1972⟩,⟨Z2787,Z6016,Z2787,Z2787⟩⟩,⟨⟨Z382,Z3735,Z7137,Z382⟩,⟨(R u96 Z1458 96),Z5100,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u41 Z2138 41),Z5596,(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨(R Z2997 u114 114),Z6352,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z739,Z3880,(R Z7369 u75 75),Z739⟩,⟨(R u32 Z1636 32),Z5255,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2329,Z5706,Z2329,Z2329⟩,⟨Z3155,(R Z6532 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z1031,Z4752,(R Z7519 u89 89),Z1031⟩,⟨Z1848,Z5385,Z1848,Z1848⟩,⟨(R u112 Z2476 112),Z5817,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3339,(R (R Z6768 u75 75) u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z247,Z3614,(R (R Z6977 u21 21) u85 85),Z247⟩,⟨(R Z1331 u10 10),Z5016,(R Z7707 u89 89),(R Z1331 u10 10)⟩,⟨Z1997,Z5526,Z1997,Z1997⟩,⟨Z2829,(R Z6112 u77 77),Z2829,Z2829⟩⟩,⟨⟨(R u74 Z504 74),Z3774,(R (R Z7302 u75 75) u77 77),(R u74 Z504 74)⟩,⟨Z1519,Z5140,Z1519,Z1519⟩,⟨(R u41 Z2201 41),Z5623,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3035,(R (R Z6404 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4041,(R Z7406 u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5284,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),Z5731,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3189,Z6589,Z3189,Z3189⟩⟩,⟨⟨Z1137,Z4837,(R (R Z7575 u21 21) u85 85),Z1137⟩,⟨Z1871,Z5420,Z1871,Z1871⟩,⟨Z2646,Z5838,Z2646,Z2646⟩,⟨Z3395,(R (R Z6794 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3647,(R Z7064 u75 75),(R (R Z296 u66 66) u69 69)⟩,⟨Z1380,Z5045,Z7758,Z1380⟩,⟨Z2021,Z5550,Z2021,Z2021⟩,⟨Z2869,Z6166,Z2869,Z2869⟩⟩,⟨⟨(R Z591 u10 10),Z3830,(R Z7327 u75 75),(R Z591 u10 10)⟩,⟨(R u96 Z1558 96),Z5172,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2242,Z5649,Z2242,Z2242⟩,⟨Z3066,(R (R (R Z6452 u21 21) u85 85) u89 89),Z3066,Z3066⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4381,(R (R (R Z7433 u21 21) u77 77) u85 85),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5318,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2406 48),Z5752,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3254,Z6668,Z3254,Z3254⟩⟩,⟨⟨Z1168,Z4892,(R (R (R Z7639 u21 21) u85 85) u89 89),Z1168⟩,⟨Z1924,Z5456,Z1924,Z1924⟩,⟨(R Z2680 u114 114),Z5864,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3449,(R Z6831 u89 89),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3512,Z6899,(R u1 Z42 1)⟩,⟨(R u32 Z1210 32),Z4951,(R (R Z7662 u21 21) u85 85),(R u32 Z1210 32)⟩,⟨Z1957,Z5484,Z1957,Z1957⟩,⟨Z2768,(R Z5966 u75 75),Z2768,Z2768⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3701,(R Z7118 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5070,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2067 112),Z5580,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2973,(R Z6288 u75 75),Z2973,Z2973⟩⟩,⟨⟨Z680,Z3868,(R (R Z7349 u75 75) u89 89),Z680⟩,⟨(R u96 Z1605 96),Z5229,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u41 Z2302 41),Z5687,(R u41 Z2302 41),(R u41 Z2302 41)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6490 u21 21) u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z1001,Z4661,(R (R (R Z7501 u21 21) u85 85) u89 89),Z1001⟩,⟨Z1824,Z5368,Z1824,Z1824⟩,⟨(R u48 Z2462 48),Z5797,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3321,Z6726,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3561,(R Z6945 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z4995,(R (R Z7684 u21 21) u85 85),(R u96 Z1247 96)⟩,⟨Z1976,Z5513,Z1976,Z1976⟩,⟨Z2807,Z6026,Z2807,Z2807⟩⟩,⟨⟨Z403,Z3758,Z7146,Z403⟩,⟨Z1476,Z5110,Z1476,Z1476⟩,⟨(R u41 Z2144 41),Z5600,(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3006,(R Z6357 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z748,Z3884,(R Z7375 u75 75),Z748⟩,⟨(R u32 Z1642 32),Z5259,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z5712,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3163,Z6552,Z3163,Z3163⟩⟩,⟨⟨Z1039,Z4763,Z7541,Z1039⟩,⟨Z1854,Z5394,Z1854,Z1854⟩,⟨(R u112 Z2480 112),Z5823,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3353,(R Z6776 u75 75),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z262,Z3618,(R (R Z6981 u21 21) u85 85),Z262⟩,⟨(R u74 Z1350 74),Z5027,(R Z7721 u89 89),(R u74 Z1350 74)⟩,⟨Z2004,Z5532,Z2004,Z2004⟩,⟨(R Z2836 u115 115),(R (R Z6123 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z522,Z3799,(R (R Z7306 u75 75) u77 77),Z522⟩,⟨(R u32 Z1523 32),Z5144,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u41 Z2205 41),Z5628,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3044,Z6420,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4181,(R Z7418 u77 77),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1658 96),Z5298,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),Z5737,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3208,Z6606,Z3208,Z3208⟩⟩,⟨⟨Z1141,Z4851,Z7596,Z1141⟩,⟨(R Z1893 u33 33),Z5432,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5846,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3427,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z308,Z3656,(R (R (R Z7070 u21 21) u77 77) u85 85),Z308⟩,⟨Z1385,Z5053,Z7774,Z1385⟩,⟨Z2027,Z5562,Z2027,Z2027⟩,⟨Z2890,(R Z6244 u75 75),Z2890,Z2890⟩⟩,⟨⟨Z620,Z3847,(R Z7331 u75 75),Z620⟩,⟨Z1572,Z5183,Z1572,Z1572⟩,⟨(R u48 Z2253 48),Z5657,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3078,(R (R Z6456 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4417,(R (R Z7441 u77 77) u89 89),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1765,Z5330,Z1765,Z1765⟩,⟨(R u48 Z2410 48),Z5760,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3260,Z6682,Z3260,Z3260⟩⟩,⟨⟨Z1173,Z4904,(R (R Z7643 u21 21) u85 85),Z1173⟩,⟨Z1932,Z5460,Z1932,Z1932⟩,⟨(R u113 Z2718 113),Z5868,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3455,Z6848,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3531,(R (R (R Z6920 u21 21) u75 75) u85 85),Z154⟩,⟨(R u32 Z1218 32),Z4974,(R (R Z7666 u21 21) u85 85),(R u32 Z1218 32)⟩,⟨Z1962,Z5492,Z1962,Z1962⟩,⟨Z2775,(R Z5986 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z353,Z3708,(R Z7124 u89 89),Z353⟩,⟨(R u96 Z1444 96),Z5077,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2074 112),Z5584,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2982,(R (R (R Z6304 u21 21) u77 77) u85 85),Z2982,Z2982⟩⟩,⟨⟨(R u74 Z714 74),Z3872,(R Z7354 u75 75),(R u74 Z714 74)⟩,⟨(R u32 Z1627 32),Z5241,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u41 Z2308 41),Z5694,(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨Z3133,(R Z6498 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z1015,Z4709,(R (R Z7507 u21 21) u85 85),Z1015⟩,⟨Z1831,Z5374,Z1831,Z1831⟩,⟨(R u48 Z2467 48),Z5807,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3325,Z6738,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3572,(R Z6960 u89 89),(R Z192 u67 67)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4999,(R Z7688 u89 89),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1988,Z5517,Z1988,Z1988⟩,⟨Z2815,(R (R Z6054 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z3762,Z7162,(R u74 (R u73 Z488 73) 74)⟩,⟨(R Z1488 u21 21),Z5119,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u74 Z2178 74),Z5611,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6364,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z3981,(R Z7390 u75 75),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1646 96),Z5263,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),Z5719,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3167,Z6564,Z3167,Z3167⟩⟩,⟨⟨Z1108,Z4774,Z7563,Z1108⟩,⟨Z1863,Z5402,Z1863,Z1863⟩,⟨(R u112 Z2484 112),Z5827,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3373,(R (R (R Z6781 u21 21) u77 77) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z268,Z3633,(R (R Z7053 u75 75) u77 77),Z268⟩,⟨Z1360,Z5034,Z7739,Z1360⟩,⟨Z2010,Z5538,Z2010,Z2010⟩,⟨Z2841,Z6140,Z2841,Z2841⟩⟩,⟨⟨(R Z535 u9 9),Z3816,(R Z7310 u75 75),(R Z535 u9 9)⟩,⟨(R u32 Z1533 32),Z5152,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2223,Z5636,Z2223,Z2223⟩,⟨(R Z3050 u115 115),Z6440,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z894,Z4221,(R (R (R Z7424 u21 21) u77 77) u85 85),Z894⟩,⟨Z1730,Z5303,Z1730,Z1730⟩,⟨(R u112 Z2387 112),Z5743,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3225,Z6620,Z3225,Z3225⟩⟩,⟨⟨(R Z1145 u85 85),Z4863,Z7604,(R Z1145 u85 85)⟩,⟨Z1899,Z5437,Z1899,Z1899⟩,⟨Z2672,Z5852,Z2672,Z2672⟩,⟨Z3433,(R (R Z6823 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z315,Z3663,Z7097,Z315⟩,⟨(R Z1408 u89 89),Z5058,Z7791,(R Z1408 u89 89)⟩,⟨(R u48 Z2038 48),Z5566,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z627,Z3854,(R (R (R Z7335 u21 21) u75 75) u85 85),Z627⟩,⟨(R u32 Z1576 32),Z5189,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),Z5666,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3093,(R (R Z6462 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4509,(R Z7455 u77 77),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5336,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z5768,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6694,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1192,Z4916,(R (R Z7648 u21 21) u85 85),Z1192⟩,⟨Z1937,Z5466,Z1937,Z1937⟩,⟨Z2734,Z5879,Z2734,Z2734⟩,⟨Z3467,Z6858,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z6877,(R u1 Z6 1)⟩,⟨(R Z1198 u85 85),Z4930,(R (R Z7654 u21 21) u85 85),(R Z1198 u85 85)⟩,⟨Z1948,Z5475,Z1948,Z1948⟩,⟨(R (R Z2755 u50 50) u53 53),Z5934,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z325 u3 3),Z3672,(R (R Z7110 u21 21) u85 85),(R Z325 u3 3)⟩,⟨Z1413,Z5063,Z7809,Z1413⟩,⟨(R u48 Z2047 48),Z5571,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R Z6270 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z638,Z3860,(R (R (R Z7341 u21 21) u75 75) u85 85),Z638⟩,⟨(R u32 Z1581 32),Z5208,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),Z5679,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3104,(R (R Z6474 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4585,(R Z7463 u77 77),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5347,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2435 112),Z5782,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6710,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3540,(R Z6930 u75 75),Z161⟩,⟨(R u96 Z1235 96),Z4984,(R (R Z7677 u21 21) u85 85),(R u96 Z1235 96)⟩,⟨Z1969,Z5499,Z1969,Z1969⟩,⟨(R Z2783 u114 114),Z6008,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z378,Z3721,Z7133,Z378⟩,⟨(R u96 Z1452 96),Z5091,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z5589,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨(R Z2993 u114 114),(R Z6338 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z736,Z3877,(R Z7365 u75 75),Z736⟩,⟨(R u32 Z1632 32),Z5252,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u41 Z2314 41),Z5701,(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨Z3152,(R Z6525 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z1023,Z4739,(R Z7512 u89 89),Z1023⟩,⟨Z1845,Z5382,Z1845,Z1845⟩,⟨(R u112 Z2473 112),Z5814,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3333,Z6747,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3591,(R (R Z6973 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1316,Z5011,(R Z7701 u89 89),Z1316⟩,⟨Z1993,Z5522,Z1993,Z1993⟩,⟨Z2823,Z6090,Z2823,Z2823⟩⟩,⟨⟨(R u74 Z497 74),Z3769,(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),(R u74 Z497 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5137,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R Z2183 u105 105),Z5618,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3029,Z6393,Z3029,Z3029⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4009,(R Z7395 u75 75),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5272,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),Z5727,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3181,Z6582,Z3181,Z3181⟩⟩,⟨⟨Z1121,Z4802,(R (R Z7572 u21 21) u85 85),Z1121⟩,⟨Z1868,Z5414,Z1868,Z1868⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z5834,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3392,(R Z6788 u77 77),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z293,Z3642,(R Z7060 u75 75),Z293⟩,⟨Z1374,Z5041,Z7747,Z1374⟩,⟨Z2018,Z5547,Z2018,Z2018⟩,⟨Z2865,Z6160,Z2865,Z2865⟩⟩,⟨⟨(R Z587 u10 10),Z3827,(R (R (R Z7320 u21 21) u75 75) u85 85),(R Z587 u10 10)⟩,⟨(R u96 Z1549 96),Z5164,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2239 u75 75) u105 105),Z5644,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3056,(R (R (R Z6449 u21 21) u85 85) u89 89),Z3056,Z3056⟩⟩,⟨⟨(R Z907 u50 50),Z4329,(R (R (R Z7430 u21 21) u77 77) u85 85),(R Z907 u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5311,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z5749,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3236,Z6660,Z3236,Z3236⟩⟩,⟨⟨Z1158,Z4882,(R (R (R Z7635 u21 21) u85 85) u89 89),Z1158⟩,⟨(R (R Z1920 u69 69) u97 97),Z5447,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2677 u114 114) u115 115),Z5860,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3445,(R (R Z6828 u21 21) u85 85),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3505,Z6891,(R u1 Z38 1)⟩,⟨(R u32 Z1203 32),Z4935,(R (R Z7658 u21 21) u85 85),(R u32 Z1203 32)⟩,⟨Z1954,Z5481,Z1954,Z1954⟩,⟨Z2762,Z5951,Z2762,Z2762⟩⟩,⟨⟨Z336,Z3684,(R (R Z7115 u21 21) u85 85),Z336⟩,⟨(R u32 Z1424 32),Z5067,Z7840,(R u32 Z1424 32)⟩,⟨(R u112 Z2061 112),Z5577,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6278 u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z3864,(R (R Z7345 u75 75) u89 89),(R Z644 u9 9)⟩,⟨(R u96 Z1601 96),Z5221,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z5684,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3115,(R (R Z6482 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z992,Z4637,(R Z7487 u77 77),Z992⟩,⟨Z1819,Z5362,Z1819,Z1819⟩,⟨(R u48 Z2457 48),Z5792,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3318,(R Z6716 u77 77),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z185,Z3555,(R Z6938 u77 77),Z185⟩,⟨(R u96 Z1242 96),Z4990,(R (R Z7681 u21 21) u85 85),(R u96 Z1242 96)⟩,⟨Z1973,Z5507,Z1973,Z1973⟩,⟨Z2795,Z6018,Z2795,Z2795⟩⟩,⟨⟨Z392,Z3739,Z7139,Z392⟩,⟨Z1466,Z5101,Z1466,Z1466⟩,⟨(R u41 Z2139 41),Z5597,(R u41 Z2139 41),(R u41 Z2139 41)⟩,⟨(R Z2998 u114 114),(R (R Z6353 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z740,Z3881,(R Z7371 u75 75),Z740⟩,⟨(R u32 Z1638 32),Z5256,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2335,Z5707,Z2335,Z2335⟩,⟨Z3156,Z6536,Z3156,Z3156⟩⟩,⟨⟨Z1036,Z4753,(R Z7520 u89 89),Z1036⟩,⟨Z1850,Z5389,Z1850,Z1850⟩,⟨(R u112 Z2477 112),Z5819,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3341,(R Z6770 u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z258,Z3615,(R (R Z6978 u21 21) u85 85),Z258⟩,⟨(R Z1333 u10 10),Z5019,(R Z7708 u89 89),(R Z1333 u10 10)⟩,⟨Z1998,Z5528,Z1998,Z1998⟩,⟨Z2833,Z6120,Z2833,Z2833⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3793,(R (R Z7303 u75 75) u77 77),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1520 32),Z5141,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u41 Z2202 41),Z5624,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3037,(R Z6408 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4045,(R Z7408 u77 77),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5287,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),Z5732,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3190,Z6592,Z3190,Z3190⟩⟩,⟨⟨Z1138,Z4843,(R (R Z7576 u21 21) u85 85),Z1138⟩,⟨Z1873,Z5422,Z1873,Z1873⟩,⟨Z2647,Z5841,Z2647,Z2647⟩,⟨Z3397,Z6798,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3649,(R Z7065 u75 75),(R (R Z298 u66 66) u69 69)⟩,⟨Z1381,Z5046,Z7770,Z1381⟩,⟨Z2022,Z5558,Z2022,Z2022⟩,⟨Z2879,Z6168,Z2879,Z2879⟩⟩,⟨⟨(R u74 Z605 74),Z3831,(R Z7328 u75 75),(R u74 Z605 74)⟩,⟨(R u96 Z1559 96),Z5173,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),Z5651,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3067,(R (R Z6453 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4385,(R (R Z7434 u77 77) u89 89),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5319,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2407 48),Z5757,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3255,Z6670,Z3255,Z3255⟩⟩,⟨⟨(R Z1169 u21 21),Z4900,(R (R (R Z7640 u21 21) u85 85) u89 89),(R Z1169 u21 21)⟩,⟨Z1927,Z5457,Z1927,Z1927⟩,⟨(R u113 Z2708 113),Z5865,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3451,(R Z6837 u89 89),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3514,Z6900,(R u1 Z45 1)⟩,⟨(R u32 Z1212 32),Z4959,(R (R Z7663 u21 21) u85 85),(R u32 Z1212 32)⟩,⟨Z1958,Z5487,Z1958,Z1958⟩,⟨Z2769,Z5974,Z2769,Z2769⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3703,(R Z7119 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5071,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2070 112),Z5581,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2975,(R Z6290 u75 75),Z2975,Z2975⟩⟩,⟨⟨(R Z694 u10 10),Z3869,(R (R Z7351 u75 75) u89 89),(R Z694 u10 10)⟩,⟨(R u96 Z1606 96),Z5230,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2305,Z5689,Z2305,Z2305⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6491 u21 21) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1005,Z4669,(R (R Z7502 u21 21) u85 85),Z1005⟩,⟨Z1827,Z5371,Z1827,Z1827⟩,⟨(R u48 Z2464 48),Z5800,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3322,(R Z6732 u75 75),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3564,Z6946,(R (R Z189 u66 66) u67 67)⟩,⟨Z1255,Z4996,(R (R Z7685 u21 21) u85 85),Z1255⟩,⟨Z1977,Z5514,Z1977,Z1977⟩,⟨(R (R Z2809 u51 51) u53 53),Z6030,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z404,Z3759,Z7149,Z404⟩,⟨Z1482,Z5114,Z1482,Z1482⟩,⟨(R Z2162 u10 10),Z5602,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3009,(R Z6358 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z749,Z3885,(R Z7383 u75 75),Z749⟩,⟨(R u96 Z1643 96),Z5260,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2345 u77 77),Z5715,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3164,Z6556,Z3164,Z3164⟩⟩,⟨⟨Z1040,Z4767,Z7543,Z1040⟩,⟨Z1857,Z5396,Z1857,Z1857⟩,⟨(R u112 Z2481 112),Z5824,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3355,(R Z6777 u75 75),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z263,Z3619,Z6993,Z263⟩,⟨Z1351,Z5028,(R Z7726 u89 89),Z1351⟩,⟨Z2006,Z5534,Z2006,Z2006⟩,⟨(R Z2838 u115 115),(R (R Z6124 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z531,Z3800,(R Z7307 u75 75),Z531⟩,⟨(R u32 Z1530 32),Z5145,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2208,Z5631,Z2208,Z2208⟩,⟨(R Z3046 u115 115),Z6428,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4197,(R Z7421 u77 77),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5299,Z1712,Z1712⟩,⟨(R u112 Z2378 112),Z5738,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3210,Z6608,Z3210,Z3210⟩⟩,⟨⟨(R Z1142 u85 85),Z4854,Z7600,(R Z1142 u85 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5434,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5848,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3428,(R (R Z6819 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z309,Z3658,(R (R Z7083 u21 21) u85 85),Z309⟩,⟨Z1395,Z5055,Z7783,Z1395⟩,⟨Z2028,Z5563,Z2028,Z2028⟩,⟨Z2891,(R (R (R Z6245 u21 21) u75 75) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z621,Z3848,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z621⟩,⟨(R u32 Z1573 32),Z5184,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2254 48),Z5658,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3080,(R (R Z6457 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z936,Z4453,(R (R Z7443 u77 77) u89 89),Z936⟩,⟨Z1770,Z5331,Z1770,Z1770⟩,⟨(R u48 Z2411 48),Z5764,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3261,Z6684,Z3261,Z3261⟩⟩,⟨⟨Z1180,Z4909,(R (R Z7644 u21 21) u85 85),Z1180⟩,⟨Z1933,Z5462,Z1933,Z1933⟩,⟨(R u113 Z2719 113),Z5870,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3456,Z6852,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3533,(R (R Z6921 u75 75) u89 89),Z156⟩,⟨(R u32 Z1219 32),Z4979,(R (R Z7673 u21 21) u85 85),(R u32 Z1219 32)⟩,⟨Z1963,Z5493,Z1963,Z1963⟩,⟨Z2776,Z5992,Z2776,Z2776⟩⟩,⟨⟨Z354,Z3710,(R Z7126 u89 89),Z354⟩,⟨(R u96 Z1445 96),Z5079,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2076 112),Z5585,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,(R Z6318 u77 77),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z715 74),Z3873,(R Z7358 u75 75),(R u74 Z715 74)⟩,⟨(R u32 Z1628 32),Z5242,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2310,Z5695,Z2310,Z2310⟩,⟨Z3137,(R Z6504 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z1016,Z4717,(R (R Z7508 u21 21) u85 85),Z1016⟩,⟨Z1834,Z5375,Z1834,Z1834⟩,⟨(R u48 Z2468 48),Z5809,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3575,Z6963,(R Z193 u66 66)⟩,⟨Z1307,Z5000,(R Z7689 u89 89),Z1307⟩,⟨Z1989,Z5518,Z1989,Z1989⟩,⟨Z2816,(R (R Z6056 u21 21) u85 85),Z2816,Z2816⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z3763,Z7164,(R u74 (R u73 Z489 73) 74)⟩,⟨(R Z1490 u21 21),Z5122,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2179,Z5612,Z2179,Z2179⟩,⟨(R (R Z3023 u51 51) u57 57),Z6368,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z774 u77 77),Z3985,(R Z7391 u75 75),(R Z774 u77 77)⟩,⟨(R u96 Z1647 96),Z5264,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),Z5720,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3175,Z6566,Z3175,Z3175⟩⟩,⟨⟨Z1113,Z4775,(R (R (R Z7567 u21 21) u85 85) u89 89),Z1113⟩,⟨Z1864,Z5403,Z1864,Z1864⟩,⟨(R u112 Z2485 112),Z5830,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3375,(R (R Z6782 u77 77) u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z270,Z3635,(R (R (R Z7056 u21 21) u75 75) u85 85),Z270⟩,⟨Z1362,Z5035,Z7742,Z1362⟩,⟨Z2014,Z5539,Z2014,Z2014⟩,⟨Z2847,Z6150,Z2847,Z2847⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3820,(R Z7316 u75 75),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5156,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2232,Z5637,Z2232,Z2232⟩,⟨(R Z3051 u115 115),Z6442,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z897,Z4237,(R (R (R Z7425 u21 21) u77 77) u85 85),Z897⟩,⟨(R (R Z1733 u33 33) u50 50),Z5304,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z5744,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3228,Z6624,Z3228,Z3228⟩⟩,⟨⟨(R Z1146 u85 85),Z4867,Z7607,(R Z1146 u85 85)⟩,⟨Z1900,Z5438,Z1900,Z1900⟩,⟨Z2673,Z5855,Z2673,Z2673⟩,⟨Z3434,(R (R Z6824 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z320,Z3665,Z7106,Z320⟩,⟨(R (R Z1409 u75 75) u89 89),Z5059,Z7795,(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2039 48),Z5567,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),(R (R Z6252 u75 75) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z628,Z3855,(R (R (R Z7337 u21 21) u75 75) u85 85),Z628⟩,⟨(R u32 Z1577 32),Z5191,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),Z5667,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3099,(R (R Z6464 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4553,(R Z7456 u77 77),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5337,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z5773,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6698,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1193,Z4923,(R (R Z7649 u21 21) u85 85),Z1193⟩,⟨Z1941,Z5467,Z1941,Z1941⟩,⟨Z2748,Z5883,Z2748,Z2748⟩,⟨Z3488,Z6859,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3500,(R Z6886 u77 77),(R u1 Z13 1)⟩,⟨Z1199,Z4931,(R (R Z7655 u21 21) u85 85),Z1199⟩,⟨Z1950,Z5476,Z1950,Z1950⟩,⟨(R (R Z2756 u50 50) u53 53),Z5938,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z326 u3 3),Z3675,(R (R Z7112 u21 21) u85 85),(R Z326 u3 3)⟩,⟨(R u32 Z1414 32),Z5064,Z7811,(R u32 Z1414 32)⟩,⟨(R u48 Z2048 48),Z5574,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R Z6272 u75 75),Z2962,Z2962⟩⟩,⟨⟨(R Z639 u9 9),Z3861,(R (R (R Z7342 u21 21) u75 75) u85 85),(R Z639 u9 9)⟩,⟨(R u32 Z1582 32),Z5211,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z5680,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,(R (R Z6476 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4605,(R Z7476 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5351,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2436 112),Z5785,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6712,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3542,(R Z6932 u77 77),(R Z164 u3 3)⟩,⟨(R u96 Z1236 96),Z4985,(R (R Z7678 u21 21) u85 85),(R u96 Z1236 96)⟩,⟨Z1970,Z5501,Z1970,Z1970⟩,⟨(R Z2785 u114 114),Z6012,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z379,Z3722,Z7134,Z379⟩,⟨(R u96 Z1456 96),Z5093,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z5590,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨(R Z2994 u114 114),(R Z6340 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z737,Z3878,(R Z7366 u75 75),Z737⟩,⟨(R u32 Z1633 32),Z5253,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2315,Z5704,Z2315,Z2315⟩,⟨Z3153,(R Z6526 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z1025,Z4745,(R Z7514 u89 89),Z1025⟩,⟨Z1846,Z5383,Z1846,Z1846⟩,⟨(R u112 Z2474 112),Z5815,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3335,(R (R Z6764 u75 75) u77 77),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3595,(R (R Z6974 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R Z1328 u10 10),Z5014,(R Z7703 u89 89),(R Z1328 u10 10)⟩,⟨Z1995,Z5524,Z1995,Z1995⟩,⟨Z2827,Z6092,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z498 74),Z3771,(R (R Z7299 u75 75) u77 77),(R u74 Z498 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5138,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z3031,(R (R Z6401 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4017,(R (R (R Z7399 u21 21) u77 77) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5279,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),Z5728,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3182,Z6584,Z3182,Z3182⟩⟩,⟨⟨Z1133,Z4812,(R (R Z7573 u21 21) u85 85),Z1133⟩,⟨Z1869,Z5416,Z1869,Z1869⟩,⟨Z2628,Z5836,Z2628,Z2628⟩,⟨Z3393,(R Z6790 u77 77),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3644,(R Z7062 u75 75),(R (R Z294 u66 66) u69 69)⟩,⟨Z1375,Z5042,Z7755,Z1375⟩,⟨Z2019,Z5548,Z2019,Z2019⟩,⟨Z2866,Z6162,Z2866,Z2866⟩⟩,⟨⟨(R Z588 u10 10),Z3828,(R (R Z7321 u75 75) u89 89),(R Z588 u10 10)⟩,⟨(R u96 Z1556 96),Z5167,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2240 u75 75),Z5645,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3060,(R (R (R Z6450 u21 21) u85 85) u89 89),Z3060,Z3060⟩⟩,⟨⟨(R Z908 u50 50),Z4353,(R (R (R Z7431 u21 21) u77 77) u85 85),(R Z908 u50 50)⟩,⟨Z1749,Z5312,Z1749,Z1749⟩,⟨(R u48 Z2404 48),Z5750,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3248,Z6664,Z3248,Z3248⟩⟩,⟨⟨Z1165,Z4883,(R (R (R Z7637 u21 21) u85 85) u89 89),Z1165⟩,⟨(R (R Z1922 u69 69) u97 97),Z5449,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2678 u114 114) u115 115),Z5861,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3446,(R Z6829 u89 89),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3506,Z6893,(R u1 Z39 1)⟩,⟨(R u32 Z1206 32),Z4940,(R (R Z7659 u21 21) u85 85),(R u32 Z1206 32)⟩,⟨Z1955,Z5482,Z1955,Z1955⟩,⟨Z2763,Z5954,Z2763,Z2763⟩⟩,⟨⟨Z346,Z3697,(R (R Z7116 u21 21) u85 85),Z346⟩,⟨(R u32 Z1425 32),Z5068,Z7847,(R u32 Z1425 32)⟩,⟨(R u112 Z2064 112),Z5578,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6282 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z3866,(R (R Z7347 u75 75) u89 89),Z671⟩,⟨(R u96 Z1603 96),Z5223,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z5685,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3121,(R (R Z6484 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z993,Z4641,(R (R Z7489 u21 21) u85 85),Z993⟩,⟨Z1821,Z5364,Z1821,Z1821⟩,⟨(R u48 Z2458 48),Z5795,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3319,(R (R Z6719 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z186,Z3559,(R Z6940 u77 77),Z186⟩,⟨(R u96 Z1244 96),Z4992,(R (R Z7682 u21 21) u85 85),(R u96 Z1244 96)⟩,⟨Z1974,Z5508,Z1974,Z1974⟩,⟨Z2796,Z6020,Z2796,Z2796⟩⟩,⟨⟨Z400,Z3741,Z7141,Z400⟩,⟨Z1472,Z5103,Z1472,Z1472⟩,⟨(R u41 Z2141 41),Z5598,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z2999,(R (R Z6354 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z741,Z3882,(R Z7373 u75 75),Z741⟩,⟨(R u32 Z1639 32),Z5257,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2342 u105 105),Z5708,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3157,Z6540,Z3157,Z3157⟩⟩,⟨⟨Z1037,Z4755,(R Z7521 u89 89),Z1037⟩,⟨Z1852,Z5392,Z1852,Z1852⟩,⟨(R u112 Z2478 112),Z5820,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3351,(R Z6773 u75 75),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z260,Z3616,(R (R Z6979 u21 21) u85 85),Z260⟩,⟨(R u74 Z1347 74),Z5020,(R Z7710 u89 89),(R u74 Z1347 74)⟩,⟨Z1999,Z5529,Z1999,Z1999⟩,⟨(R Z2834 u115 115),(R (R Z6121 u21 21) u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z518,Z3794,(R (R Z7304 u75 75) u77 77),Z518⟩,⟨(R u32 Z1521 32),Z5142,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u41 Z2203 41),Z5626,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3038,Z6412,Z3038,Z3038⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4081,(R Z7410 u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5292,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),Z5733,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3206,Z6594,Z3206,Z3206⟩⟩,⟨⟨Z1139,Z4848,(R (R Z7577 u21 21) u85 85),Z1139⟩,⟨Z1886,Z5423,Z1886,Z1886⟩,⟨Z2648,Z5842,Z2648,Z2648⟩,⟨Z3399,(R (R Z6806 u21 21) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3651,(R Z7066 u75 75),(R Z299 u66 66)⟩,⟨Z1382,Z5049,Z7772,Z1382⟩,⟨Z2024,Z5559,Z2024,Z2024⟩,⟨Z2887,(R Z6238 u75 75),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z606 74),Z3832,(R Z7329 u75 75),(R u74 Z606 74)⟩,⟨(R u96 Z1560 96),Z5178,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),Z5652,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,(R (R Z6454 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4389,(R (R Z7435 u77 77) u89 89),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5321,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2408 48),Z5758,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3256,Z6672,Z3256,Z3256⟩⟩,⟨⟨(R Z1170 u21 21),Z4902,(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z1170 u21 21)⟩,⟨Z1930,Z5458,Z1930,Z1930⟩,⟨(R u113 Z2712 113),Z5866,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3452,Z6840,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3515,(R (R Z6917 u75 75) u77 77),Z141⟩,⟨(R u32 Z1215 32),Z4960,(R (R Z7664 u21 21) u85 85),(R u32 Z1215 32)⟩,⟨Z1959,Z5488,Z1959,Z1959⟩,⟨Z2770,(R (R Z5981 u21 21) u85 85),Z2770,Z2770⟩⟩,⟨⟨(R Z351 u67 67),Z3704,(R Z7120 u89 89),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z5072,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2071 112),Z5582,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,(R Z6292 u75 75),Z2978,Z2978⟩⟩,⟨⟨Z695,Z3870,(R (R Z7352 u75 75) u89 89),Z695⟩,⟨(R u96 Z1607 96),Z5235,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u41 Z2306 41),Z5692,(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6492 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1010,Z4677,(R (R Z7503 u21 21) u85 85),Z1010⟩,⟨Z1828,Z5372,Z1828,Z1828⟩,⟨(R u48 Z2465 48),Z5801,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3323,(R (R Z6736 u21 21) u85 85),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3566,(R (R Z6947 u21 21) u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4997,(R (R Z7686 u21 21) u85 85),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1978,Z5515,Z1978,Z1978⟩,⟨(R (R Z2810 u51 51) u53 53),Z6046,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z3760,Z7159,Z405⟩,⟨Z1485,Z5116,Z1485,Z1485⟩,⟨Z2176,Z5603,Z2176,Z2176⟩,⟨Z3018,(R Z6359 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z3886,(R Z7388 u75 75),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1644 96),Z5261,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2346 u77 77) u105 105),Z5716,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3165,Z6560,Z3165,Z3165⟩⟩,⟨⟨Z1041,Z4770,Z7544,Z1041⟩,⟨Z1859,Z5397,Z1859,Z1859⟩,⟨(R u112 Z2482 112),Z5825,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3357,(R Z6778 u75 75),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z265,Z3620,Z7010,Z265⟩,⟨(R u74 Z1353 74),Z5029,Z7733,(R u74 Z1353 74)⟩,⟨Z2007,Z5535,Z2007,Z2007⟩,⟨(R Z2839 u115 115),(R Z6128 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3810,(R (R (R Z7308 u21 21) u75 75) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5146,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2209,Z5632,Z2209,Z2209⟩,⟨(R Z3047 u115 115),Z6432,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4213,(R Z7422 u77 77),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5301,Z1723,Z1723⟩,⟨(R u112 Z2385 112),Z5741,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3211,Z6612,Z3211,Z3211⟩⟩,⟨⟨(R Z1143 u85 85),Z4858,Z7602,(R Z1143 u85 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5435,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),Z5849,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3430,(R (R Z6820 u21 21) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z310,Z3660,(R Z7084 u89 89),Z310⟩,⟨Z1404,Z5056,Z7785,Z1404⟩,⟨(R u48 Z2032 48),Z5564,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2892,(R (R (R Z6246 u21 21) u75 75) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z622,Z3850,(R (R (R Z7333 u21 21) u75 75) u85 85),Z622⟩,⟨(R u32 Z1574 32),Z5185,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2255 48),Z5661,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3081,(R (R Z6458 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z941,Z4473,(R Z7445 u77 77),Z941⟩,⟨(R (R Z1786 u33 33) u51 51),Z5332,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z5765,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3262,Z6686,Z3262,Z3262⟩⟩,⟨⟨Z1181,Z4910,(R (R Z7646 u21 21) u85 85),Z1181⟩,⟨Z1934,Z5463,Z1934,Z1934⟩,⟨(R u113 Z2724 113),Z5871,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3460,Z6854,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3534,(R Z6926 u75 75),Z158⟩,⟨(R u32 Z1221 32),Z4980,(R (R Z7674 u21 21) u85 85),(R u32 Z1221 32)⟩,⟨Z1966,Z5494,Z1966,Z1966⟩,⟨Z2780,Z5996,Z2780,Z2780⟩⟩,⟨⟨Z359,Z3715,Z7128,Z359⟩,⟨(R u96 Z1446 96),Z5080,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u41 Z2084 41),Z5586,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z2985,(R Z6320 u77 77),Z2985,Z2985⟩⟩,⟨⟨(R Z721 u77 77),Z3874,(R Z7360 u75 75),(R Z721 u77 77)⟩,⟨(R u32 Z1629 32),Z5246,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2311,Z5696,Z2311,Z2311⟩,⟨Z3138,(R Z6512 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z1017,Z4725,(R (R Z7509 u21 21) u85 85),Z1017⟩,⟨Z1839,Z5376,Z1839,Z1839⟩,⟨(R u48 Z2469 48),Z5810,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3327,Z6740,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3578,Z6970,(R u1 Z195 1)⟩,⟨Z1309,Z5001,(R Z7693 u89 89),Z1309⟩,⟨Z1990,Z5519,Z1990,Z1990⟩,⟨Z2817,Z6084,Z2817,Z2817⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z3764,Z7168,(R u74 (R u73 Z491 73) 74)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5127,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u74 Z2180 74),Z5615,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6384,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z775 u75 75),Z3989,(R Z7392 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1648 96),Z5265,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),Z5721,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3176,Z6568,Z3176,Z3176⟩⟩,⟨⟨Z1114,Z4778,(R (R Z7568 u21 21) u85 85),Z1114⟩,⟨Z1865,Z5407,Z1865,Z1865⟩,⟨(R u112 Z2487 112),Z5831,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3382,(R Z6784 u77 77),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z287,Z3637,(R (R Z7057 u75 75) u89 89),Z287⟩,⟨Z1368,Z5036,Z7744,Z1368⟩,⟨Z2015,Z5540,Z2015,Z2015⟩,⟨Z2853,Z6154,Z2853,Z2853⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3821,(R Z7317 u75 75),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5157,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2236 u105 105),Z5638,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3052,Z6444,Z3052,Z3052⟩⟩,⟨⟨Z904,Z4273,(R (R (R Z7426 u21 21) u77 77) u85 85),Z904⟩,⟨(R Z1734 u33 33),Z5305,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2389 112),Z5745,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3233,Z6628,Z3233,Z3233⟩⟩,⟨⟨Z1147,Z4871,Z7611,Z1147⟩,⟨Z1911,Z5442,Z1911,Z1911⟩,⟨Z2674,Z5856,Z2674,Z2674⟩,⟨Z3436,(R (R Z6825 u21 21) u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3666,(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z321 u3 3)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5060,Z7803,(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2041 48),Z5568,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z6256 u75 75),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z632,Z3856,(R (R (R Z7338 u21 21) u75 75) u85 85),Z632⟩,⟨(R u32 Z1578 32),Z5192,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z5670,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3100,(R (R Z6469 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4557,(R Z7458 u77 77),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5339,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),Z5777,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6701,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1195 u85 85),Z4924,(R (R Z7650 u21 21) u85 85),(R Z1195 u85 85)⟩,⟨Z1943,Z5468,Z1943,Z1943⟩,⟨Z2749,(R (R Z5906 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3489,Z6872,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3501,Z6887,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R Z1200 u85 85),Z4932,(R (R Z7656 u21 21) u85 85),(R Z1200 u85 85)⟩,⟨Z1951,Z5479,Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),Z5942,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z334,Z3677,(R (R Z7113 u21 21) u85 85),Z334⟩,⟨(R u32 Z1419 32),Z5065,Z7812,(R u32 Z1419 32)⟩,⟨(R u48 Z2050 48),Z5575,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R Z6274 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z640 u9 9),Z3862,(R (R Z7343 u75 75) u89 89),(R Z640 u9 9)⟩,⟨(R u96 Z1599 96),Z5216,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z5681,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3108,(R (R Z6478 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4617,(R Z7478 u77 77),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5352,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2437 112),Z5787,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6713,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3543,(R Z6933 u77 77),(R Z165 u3 3)⟩,⟨(R u96 Z1238 96),Z4986,(R (R Z7679 u21 21) u85 85),(R u96 Z1238 96)⟩,⟨Z1971,Z5502,Z1971,Z1971⟩,⟨(R Z2786 u114 114),Z6014,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z380,Z3733,Z7135,Z380⟩,⟨(R u96 Z1457 96),Z5097,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2136,Z5592,Z2136,Z2136⟩,⟨(R Z2996 u114 114),(R Z6348 u77 77),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z738,Z3879,(R Z7367 u75 75),Z738⟩,⟨(R u32 Z1634 32),Z5254,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2319,Z5705,Z2319,Z2319⟩,⟨Z3154,(R Z6528 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z1029,Z4751,(R Z7518 u89 89),Z1029⟩,⟨Z1847,Z5384,Z1847,Z1847⟩,⟨(R u112 Z2475 112),Z5816,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3337,(R (R (R Z6767 u21 21) u75 75) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3613,(R (R Z6976 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R Z1330 u10 10),Z5015,(R Z7706 u89 89),(R Z1330 u10 10)⟩,⟨Z1996,Z5525,Z1996,Z1996⟩,⟨Z2828,Z6094,Z2828,Z2828⟩⟩,⟨⟨(R u74 Z501 74),Z3773,(R (R Z7301 u75 75) u77 77),(R u74 Z501 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5139,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u41 Z2191 41),Z5620,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3032,(R (R Z6402 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4033,(R Z7403 u77 77),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5280,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),Z5730,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3184,Z6588,Z3184,Z3184⟩⟩,⟨⟨Z1134,Z4833,(R (R Z7574 u21 21) u85 85),Z1134⟩,⟨Z1870,Z5417,Z1870,Z1870⟩,⟨Z2645,Z5837,Z2645,Z2645⟩,⟨Z3394,(R Z6792 u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3645,(R Z7063 u75 75),(R (R Z295 u66 66) u69 69)⟩,⟨Z1376,Z5043,Z7757,Z1376⟩,⟨Z2020,Z5549,Z2020,Z2020⟩,⟨Z2867,Z6164,Z2867,Z2867⟩⟩,⟨⟨Z590,Z3829,(R Z7323 u75 75),Z590⟩,⟨(R u96 Z1557 96),Z5171,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2241 u75 75) u105 105),Z5646,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3061,(R (R (R Z6451 u21 21) u85 85) u89 89),Z3061,Z3061⟩⟩,⟨⟨Z920,Z4361,(R (R (R Z7432 u21 21) u77 77) u85 85),Z920⟩,⟨(R (R Z1759 u97 97) u114 114),Z5316,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2405 48),Z5751,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3253,Z6666,Z3253,Z3253⟩⟩,⟨⟨Z1167,Z4888,(R (R (R Z7638 u21 21) u85 85) u89 89),Z1167⟩,⟨(R (R Z1923 u69 69) u97 97),Z5453,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2679 u115 115),Z5862,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3447,(R Z6830 u89 89),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3510,Z6895,(R u1 Z41 1)⟩,⟨(R u32 Z1209 32),Z4946,(R (R Z7661 u21 21) u85 85),(R u32 Z1209 32)⟩,⟨Z1956,Z5483,Z1956,Z1956⟩,⟨Z2764,Z5956,Z2764,Z2764⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3699,(R (R Z7117 u21 21) u85 85),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z5069,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2065 112),Z5579,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6284 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z679,Z3867,(R (R Z7348 u75 75) u89 89),Z679⟩,⟨(R u96 Z1604 96),Z5224,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z5686,Z2295,Z2295⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6488 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z999,Z4645,Z7495,Z999⟩,⟨Z1822,Z5365,Z1822,Z1822⟩,⟨(R u48 Z2461 48),Z5796,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3320,(R Z6720 u89 89),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z187,Z3560,(R Z6943 u77 77),Z187⟩,⟨(R u96 Z1245 96),Z4994,(R (R Z7683 u21 21) u85 85),(R u96 Z1245 96)⟩,⟨Z1975,Z5510,Z1975,Z1975⟩,⟨Z2797,Z6022,Z2797,Z2797⟩⟩,⟨⟨Z401,Z3756,Z7143,Z401⟩,⟨Z1473,Z5104,Z1473,Z1473⟩,⟨(R u41 Z2142 41),Z5599,(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3005,(R (R Z6356 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z743,Z3883,(R Z7374 u75 75),Z743⟩,⟨(R u32 Z1640 32),Z5258,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z5711,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3158,Z6548,Z3158,Z3158⟩⟩,⟨⟨Z1038,Z4757,Z7540,Z1038⟩,⟨Z1853,Z5393,Z1853,Z1853⟩,⟨(R u112 Z2479 112),Z5822,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3352,(R Z6774 u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z261,Z3617,(R (R Z6980 u21 21) u85 85),Z261⟩,⟨Z1348,Z5024,(R Z7711 u89 89),Z1348⟩,⟨Z2002,Z5530,Z2002,Z2002⟩,⟨(R Z2835 u115 115),(R (R Z6122 u21 21) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z519,Z3795,(R (R Z7305 u75 75) u77 77),Z519⟩,⟨(R u32 Z1522 32),Z5143,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u41 Z2204 41),Z5627,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3041,Z6414,Z3041,Z3041⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4173,(R (R (R Z7411 u21 21) u77 77) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5293,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),Z5736,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3207,Z6596,Z3207,Z3207⟩⟩,⟨⟨Z1140,Z4850,Z7591,Z1140⟩,⟨(R (R Z1892 u33 33) u53 53),Z5430,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),Z5845,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3424,Z6817,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z300,Z3653,(R Z7068 u77 77),Z300⟩,⟨Z1383,Z5050,Z7773,Z1383⟩,⟨Z2025,Z5560,Z2025,Z2025⟩,⟨Z2888,(R Z6240 u75 75),Z2888,Z2888⟩⟩,⟨⟨(R Z616 u75 75),Z3842,(R Z7330 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1561 96),Z5182,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2249 48),Z5656,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3077,(R (R Z6455 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4405,(R (R Z7438 u77 77) u89 89),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5322,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2409 48),Z5759,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3258,Z6680,Z3258,Z3258⟩⟩,⟨⟨(R Z1172 u21 21),Z4903,(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z1172 u21 21)⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z5867,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3454,Z6842,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3528,(R Z6919 u75 75),Z152⟩,⟨(R u32 Z1216 32),Z4973,(R (R Z7665 u21 21) u85 85),(R u32 Z1216 32)⟩,⟨Z1960,Z5489,Z1960,Z1960⟩,⟨Z2774,(R (R Z5984 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3706,(R Z7122 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),Z5073,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2073 112),Z5583,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,(R (R (R Z6302 u21 21) u77 77) u85 85),Z2979,Z2979⟩⟩,⟨⟨(R Z697 u10 10),Z3871,(R Z7353 u75 75),(R Z697 u10 10)⟩,⟨(R u96 Z1608 96),Z5236,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u41 Z2307 41),Z5693,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3132,(R Z6496 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z1014,Z4701,(R (R Z7504 u21 21) u85 85),Z1014⟩,⟨Z1830,Z5373,Z1830,Z1830⟩,⟨(R u48 Z2466 48),Z5805,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3324,(R Z6737 u89 89),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3569,(R (R Z6959 u21 21) u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4998,(R (R Z7687 u21 21) u85 85),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1984,Z5516,Z1984,Z1984⟩,⟨(R (R Z2813 u51 51) u53 53),Z6052,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z3761,Z7161,(R u74 (R u73 Z486 73) 74)⟩,⟨(R Z1487 u21 21),Z5118,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u74 Z2177 74),Z5608,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6360 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z3973,(R Z7389 u75 75),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1645 96),Z5262,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z5717,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3166,Z6561,Z3166,Z3166⟩⟩,⟨⟨Z1095,Z4773,Z7545,Z1095⟩,⟨Z1860,Z5398,Z1860,Z1860⟩,⟨(R u112 Z2483 112),Z5826,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3359,(R Z6779 u77 77),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z267,Z3632,Z7026,Z267⟩,⟨(R Z1355 u89 89),Z5030,Z7737,(R Z1355 u89 89)⟩,⟨Z2009,Z5537,Z2009,Z2009⟩,⟨Z2840,Z6134,Z2840,Z2840⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3813,(R (R Z7309 u75 75) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5147,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2214,Z5633,Z2214,Z2214⟩,⟨(R Z3049 u115 115),Z6436,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z883,Z4217,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z883⟩,⟨Z1727,Z5302,Z1727,Z1727⟩,⟨(R u112 Z2386 112),Z5742,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3222,Z6616,Z3222,Z3222⟩⟩,⟨⟨(R Z1144 u85 85),Z4861,Z7603,(R Z1144 u85 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5436,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2671,Z5851,Z2671,Z2671⟩,⟨Z3432,(R (R Z6821 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z314,Z3661,(R (R Z7095 u21 21) u85 85),Z314⟩,⟨(R (R Z1407 u75 75) u89 89),Z5057,Z7789,(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2035 48),Z5565,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),(R (R (R Z6247 u21 21) u75 75) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z626,Z3852,(R (R (R Z7334 u21 21) u75 75) u85 85),Z626⟩,⟨(R u32 Z1575 32),Z5186,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),Z5665,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3092,(R (R Z6460 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R Z958 u51 51),Z4497,(R Z7452 u77 77),(R Z958 u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5335,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),Z5767,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3264,Z6692,Z3264,Z3264⟩⟩,⟨⟨Z1191,Z4915,(R (R Z7647 u21 21) u85 85),Z1191⟩,⟨Z1936,Z5464,Z1936,Z1936⟩,⟨(R Z2731 u85 85),Z5872,(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3465,Z6857,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3536,(R Z6927 u75 75),Z159⟩,⟨(R u96 Z1229 96),Z4981,(R (R Z7675 u21 21) u85 85),(R u96 Z1229 96)⟩,⟨Z1967,Z5497,Z1967,Z1967⟩,⟨(R Z2781 u114 114),Z6000,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z365,Z3716,Z7129,Z365⟩,⟨(R u96 Z1450 96),Z5083,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z5587,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z2988,(R Z6332 u77 77),Z2988,Z2988⟩⟩,⟨⟨Z724,Z3875,(R Z7362 u75 75),Z724⟩,⟨(R u32 Z1630 32),Z5247,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u41 Z2312 41),Z5697,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3140,(R Z6516 u89 89),Z3140,Z3140⟩⟩,⟨⟨Z1018,Z4729,(R (R Z7510 u21 21) u85 85),Z1018⟩,⟨Z1843,Z5377,Z1843,Z1843⟩,⟨(R u48 Z2471 48),Z5812,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3328,Z6742,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3579,(R (R (R Z6971 u21 21) u85 85) u89 89),(R u1 Z199 1)⟩,⟨Z1311,Z5006,(R Z7695 u89 89),Z1311⟩,⟨Z1991,Z5520,Z1991,Z1991⟩,⟨Z2821,Z6086,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z3765,(R (R Z7293 u75 75) u77 77),(R u74 (R u73 Z492 73) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5132,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u74 Z2181 74),Z5616,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3026,Z6390,Z3026,Z3026⟩⟩,⟨⟨Z777,Z3993,(R Z7393 u75 75),Z777⟩,⟨(R u96 Z1649 96),Z5266,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),Z5723,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3179,Z6572,Z3179,Z3179⟩⟩,⟨⟨(R Z1116 u21 21),Z4779,(R (R Z7569 u21 21) u85 85),(R Z1116 u21 21)⟩,⟨Z1866,Z5410,Z1866,Z1866⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z5832,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3384,(R Z6785 u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z288,Z3639,(R Z7058 u75 75),Z288⟩,⟨Z1370,Z5037,Z7745,Z1370⟩,⟨Z2016,Z5541,Z2016,Z2016⟩,⟨Z2862,Z6156,Z2862,Z2862⟩⟩,⟨⟨Z565,Z3823,(R Z7318 u75 75),Z565⟩,⟨(R u96 Z1547 96),Z5158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2237 u75 75) u105 105),Z5641,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3054,Z6446,Z3054,Z3054⟩⟩,⟨⟨(R Z905 u50 50),Z4281,(R (R (R Z7428 u21 21) u77 77) u85 85),(R Z905 u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5306,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z5746,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3234,Z6656,Z3234,Z3234⟩⟩,⟨⟨Z1148,Z4875,(R (R (R Z7633 u21 21) u85 85) u89 89),Z1148⟩,⟨(R Z1918 u97 97),Z5443,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2675 u114 114) u115 115),Z5857,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3437,(R (R Z6826 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3668,(R (R Z7108 u21 21) u85 85),(R Z322 u3 3)⟩,⟨(R Z1411 u75 75),Z5061,Z7804,(R Z1411 u75 75)⟩,⟨(R u48 Z2044 48),Z5569,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R Z6260 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z633,Z3858,(R (R (R Z7339 u21 21) u75 75) u85 85),Z633⟩,⟨(R u32 Z1579 32),Z5197,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),Z5671,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,(R (R Z6470 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z967,Z4573,(R Z7459 u77 77),Z967⟩,⟨Z1796,Z5342,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z5778,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6704,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1196 u85 85),Z4926,(R (R Z7651 u21 21) u85 85),(R Z1196 u85 85)⟩,⟨Z1944,Z5473,Z1944,Z1944⟩,⟨Z2750,Z5918,Z2750,Z2750⟩,⟨Z3495,Z6873,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40088 ok40088)
