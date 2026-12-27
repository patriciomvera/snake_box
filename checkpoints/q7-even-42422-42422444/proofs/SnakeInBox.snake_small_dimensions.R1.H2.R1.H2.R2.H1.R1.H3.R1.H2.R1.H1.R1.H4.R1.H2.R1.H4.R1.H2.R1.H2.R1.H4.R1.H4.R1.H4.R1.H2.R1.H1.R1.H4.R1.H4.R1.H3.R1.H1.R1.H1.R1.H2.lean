import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s9862 : Store4 := (node (node (node (node (node (lf 319497) (lf 16913465524) (lf 319497) (lf 319497)) (node (lf 130304007577741) (lf 3293509) (lf 130304007577741) (lf 130304007577741)) (node (lf 14228717765) (lf 9371873823335123632168) (lf 14228717765) (lf 14228717765)) (node (lf 14832804037) (lf 5503238164) (lf 14832804037) (lf 14832804037))) (node (node (lf 43433863667727) (lf 14093889002893577273406) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 3514795) (lf 29140480991253) (lf 29140480991253)) (node (lf 181425459003467) (lf 7822347328837284118582) (lf 181425459003467) (lf 181425459003467)) (node (lf 137453853442267) (lf 107756703334438) (lf 137453853442267) (lf 137453853442267))) (node (node (lf 10551960982613844549646) (lf 3326221) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16778756283) (lf 3416479) (lf 16778756283) (lf 16778756283)) (node (lf 112713566560397) (lf 10804936742) (lf 112713566560397) (lf 112713566560397)) (node (lf 14967070927) (lf 5503500330) (lf 14967070927) (lf 14967070927))) (node (node (lf 1384489) (lf 3162411) (lf 1384489) (lf 1384489)) (node (lf 17114325179) (lf 9371900838335818137628) (lf 17114325179) (lf 17114325179)) (node (lf 122609439694991) (lf 76968632827916) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441600868428) (lf 7382646854) (lf 1639378441600868428) (lf 1639378441600868428)))) (node (node (node (lf 581671) (lf 2040023) (lf 581671) (lf 581671)) (node (lf 1433647) (lf 3244363) (lf 1433647) (lf 1433647)) (node (lf 5839118407) (lf 9372080988917983051816) (lf 5839118407) (lf 5839118407)) (node (lf 5973401685) (lf 5503238170) (lf 5973401685) (lf 5973401685))) (node (node (lf 79724190736521) (lf 1056895) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564855) (lf 3244397) (lf 1564855) (lf 1564855)) (node (lf 14631403723) (lf 9372026953419035902006) (lf 14631403723) (lf 14631403723)) (node (lf 6241820701) (lf 6979731494) (lf 6241820701) (lf 6241820701))) (node (node (lf 270365) (lf 3326229) (lf 270365) (lf 270365)) (node (lf 12685107373) (lf 3441023) (lf 12685107373) (lf 12685107373)) (node (lf 130306155323589) (lf 17247387690) (lf 130306155323589) (lf 130306155323589)) (node (lf 1827037) (lf 1126007667169984562) (lf 1827037) (lf 1827037))) (node (node (lf 101166882300068) (lf 3309867) (lf 101166882300068) (lf 101166882300068)) (node (lf 1564849) (lf 7822239229252087496734) (lf 1564849) (lf 1564849)) (node (lf 14027448525) (lf 1062926485121449996) (lf 14027448525) (lf 14027448525)) (lf 138554573168812))) (node (node (node (lf 109962438246537) (lf 69827377979483) (lf 109962438246537) (lf 109962438246537)) (node (lf 12752126127) (lf 3227987) (lf 12752126127) (lf 12752126127)) (node (lf 57729796874309) (lf 9371783754641110941742) (lf 57729796874309) (lf 57729796874309)) (node (lf 14564368537) (lf 137447141326874) (lf 14564368537) (lf 14564368537))) (node (node (lf 14563877001) (lf 2105597) (lf 14563877001) (lf 14563877001)) (node (lf 16711622809) (lf 3309935) (lf 16711622809) (lf 16711622809)) (node (lf 42336231399437) (lf 9372026969911710318676) (lf 42336231399437) (lf 42336231399437)) (node (lf 14832853149) (lf 107757643005990) (lf 14832853149) (lf 14832853149))) (node (node (lf 160532187643941) (lf 3359007) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564735) (lf 9371657643955939688476) (lf 1564735) (lf 1564735)) (node (lf 130305886822541) (lf 17247879218) (lf 130305886822541) (lf 130305886822541)) (node (lf 1810641) (lf 129749620408370) (lf 1810641) (lf 1810641))) (node (node (lf 163831125229611) (lf 3424567) (lf 163831125229611) (lf 163831125229611)) (node (lf 2105521) (lf 9298239963929923944478) (lf 2105521) (lf 2105521)) (node (lf 16174948553) (lf 78070828810254) (lf 16174948553) (lf 16174948553)) (lf 1648386740299874350))) (node (node (node (lf 112160656195725) (lf 14020102025499227553884) (lf 112160656195725) (lf 112160656195725)) (node (lf 16174686381) (lf 3318163) (lf 16174686381) (lf 16174686381)) (node (lf 119310502109321) (lf 9371900848231422787630) (lf 119310502109321) (lf 119310502109321)) (node (lf 67626072629275) (lf 90165456977956) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 15944730714125) (lf 3514795) (lf 15944730714125) (lf 15944730714125)) (node (lf 67623924949019) (lf 3187075) (lf 67623924949019) (lf 67623924949019)) (node (lf 130306155323595) (lf 17247322138) (lf 130306155323595) (lf 130306155323595)) (node (lf 1826911) (lf 129749620506662) (lf 1826911) (lf 1826911))) (node (node (lf 12080971941) (lf 3195173) (lf 12080971941) (lf 12080971941)) (node (lf 8523341855) (lf 9297978754052024352796) (lf 8523341855) (lf 8523341855)) (node (lf 61028197556295) (lf 74770146443272) (lf 61028197556295) (lf 61028197556295)) (node (lf 1621357445551554600) (lf 1126007667170099268) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 59926403964941) (lf 3178821) (lf 59926403964941) (lf 59926403964941)) (node (lf 178126521434181) (lf 9297942731852075089960) (lf 178126521434181) (lf 178126521434181)) (node (lf 46734814781461) (lf 78070829072398) (lf 46734814781461) (lf 46734814781461)) (lf 1007667)))) (node (node (node (node (lf 581641) (lf 16644735156) (lf 581641) (lf 581641)) (node (lf 103915460010125) (lf 3342661) (lf 103915460010125) (lf 103915460010125)) (node (lf 14228750533) (lf 9371900844932887904296) (lf 14228750533) (lf 14228750533)) (node (lf 120960776315076) (lf 4698030100) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 95668115996815) (lf 14093889002892771967038) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416622757) (lf 3178857) (lf 12416622757) (lf 12416622757)) (node (lf 181425459019851) (lf 9298086854736732602422) (lf 181425459019851) (lf 181425459019851)) (node (lf 137453719216330) (lf 4698030118) (lf 137453719216330) (lf 137453719216330))) (node (node (lf 12819095695) (lf 3178773) (lf 12819095695) (lf 12819095695)) (node (lf 16778772667) (lf 3359103) (lf 16778772667) (lf 16778772667)) (node (lf 130306960629963) (lf 17247387686) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114587355) (lf 137447141326890) (lf 17114587355) (lf 17114587355))) (node (node (lf 57727112241189) (lf 3195179) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819226783) (lf 9372080982320913285148) (lf 12819226783) (lf 12819226783)) (node (lf 122059751022794) (lf 76969169698828) (lf 122059751022794) (lf 122059751022794)) (node (lf 1639378441600868396) (lf 137447141425222) (lf 1639378441600868396) (lf 1639378441600868396)))) (node (node (node (lf 110512261177481) (lf 139654621479094) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 3260747) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 7822239238048180518958) (lf 1646665) (lf 1646665)) (node (lf 14564384981) (lf 4697964570) (lf 14564384981) (lf 14564384981))) (node (node (lf 114908697059469) (lf 1056893) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 3162479) (lf 3825655849) (lf 3825655849)) (node (lf 14631420107) (lf 9298122896727891165262) (lf 14631420107) (lf 14631420107)) (node (lf 8389369885) (lf 129749620244518) (lf 8389369885) (lf 8389369885))) (node (node (lf 1319069) (lf 3162395) (lf 1319069) (lf 1319069)) (node (lf 12685058221) (lf 3506559) (lf 12685058221) (lf 12685058221)) (node (lf 114912724033677) (lf 17247551530) (lf 114912724033677) (lf 114912724033677)) (node (lf 1827033) (lf 111055641034802) (lf 1827033) (lf 1827033))) (node (node (lf 101166882300040) (lf 3326251) (lf 101166882300040) (lf 101166882300040)) (node (lf 2105535) (lf 9371873817837565493278) (lf 2105535) (lf 2105535)) (node (lf 14027448521) (lf 76970511974412) (lf 14027448521) (lf 14027448521)) (lf 138554371571884))) (node (node (node (lf 1207006484530167821) (lf 139654890217690) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703087) (lf 3277139) (lf 7583703087) (lf 7583703087)) (node (lf 57730333745221) (lf 9298086850338686091310) (lf 57730333745221) (lf 57730333745221)) (node (lf 16711884953) (lf 90163309232164) (lf 16711884953) (lf 16711884953))) (node (node (lf 972878685320454280) (lf 2105585) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1531963) (lf 3342703) (lf 1531963) (lf 1531963)) (node (lf 59928551710733) (lf 9372081013107238862932) (lf 59928551710733) (lf 59928551710733)) (node (lf 14832804045) (lf 5503500326) (lf 14832804045) (lf 14832804045))) (node (node (lf 160532187676709) (lf 3490079) (lf 160532187676709) (lf 160532187676709)) (node (lf 4228309023) (lf 9371702679952213475356) (lf 4228309023) (lf 4228309023)) (node (lf 8117504253868195217548) (lf 141304022384690) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105565) (lf 7382548530) (lf 2105565) (lf 2105565))) (node (node (lf 1417261) (lf 3522871) (lf 1417261) (lf 1417261)) (node (lf 9445588753034933305504) (lf 9372026940224896368670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16174948497) (lf 78070023602190) (lf 16174948497) (lf 16174948497)) (lf 62129856946281))) (node (node (node (lf 112161729937549) (lf 114852675792889672121417788) (lf 112161729937549) (lf 112161729937549)) (node (lf 16174686377) (lf 3375457) (lf 16174686377) (lf 16174686377)) (node (lf 118761216090308) (lf 9298122879135705120814) (lf 118761216090308) (lf 118761216090308)) (node (lf 138003542139083) (lf 3355787302) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 120957017759884) (lf 3547567) (lf 120957017759884) (lf 120957017759884)) (node (lf 67623924883483) (lf 3219847) (lf 67623924883483) (lf 67623924883483)) (node (lf 114912724082829) (lf 17247387674) (lf 114912724082829) (lf 114912724082829)) (node (lf 6375989279) (lf 7382646822) (lf 6375989279) (lf 6375989279))) (node (node (lf 12081004709) (lf 3227941) (lf 12081004709) (lf 12081004709)) (node (lf 12819325111) (lf 9371765730346996776988) (lf 12819325111) (lf 12819325111)) (node (lf 61028197556239) (lf 74772293926920) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 111056177938502) (lf 1941613) (lf 1941613))) (node (node (lf 59926403915789) (lf 3195205) (lf 59926403915789) (lf 59926403915789)) (node (lf 178126521466949) (lf 9297978760649094119464) (lf 178126521466949) (lf 178126521466949)) (node (lf 48933972254741) (lf 1125977980356149262) (lf 48933972254741) (lf 48933972254741)) (lf 679987)))) (node (node (node (node (lf 319503) (lf 16913170612) (lf 319503) (lf 319503)) (node (lf 130304812884133) (lf 3162443) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302198343) (lf 9371909852132142661672) (lf 5302198343) (lf 5302198343)) (node (lf 1540282755513507910) (lf 5503500308) (lf 1540282755513507910) (lf 1540282755513507910))) (node (node (lf 113260302041231) (lf 17114816735) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685058213) (lf 3211625) (lf 12685058213) (lf 12685058213)) (node (lf 120410416455883) (lf 9371873831031705026614) (lf 120410416455883) (lf 120410416455883)) (node (lf 137453853434058) (lf 111055640870950) (lf 137453853434058) (lf 137453853434058))) (node (node (lf 14966579343) (lf 3227925) (lf 14966579343) (lf 14966579343)) (node (lf 8389107741) (lf 3383707) (lf 8389107741) (lf 8389107741)) (node (lf 121509793849485) (lf 10805198886) (lf 121509793849485) (lf 121509793849485)) (node (lf 14966972575) (lf 107756837699634) (lf 14966972575) (lf 14966972575))) (node (node (lf 97318121808009) (lf 3244331) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788214909369626001440) (lf 7822176178857304195102) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 999913480378728590) (lf 882782497342275596) (lf 999913480378728590) (lf 999913480378728590)) (lf 1639371844329504812))) (node (node (node (lf 92369178460297) (lf 2040025) (lf 92369178460297) (lf 92369178460297)) (node (lf 61026049810471) (lf 3293515) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453701) (lf 8043618181331607306286) (lf 44535120453701) (lf 44535120453701)) (node (lf 14564368585) (lf 4698030106) (lf 14564368585) (lf 14564368585))) (node (node (lf 1243039680132513813) (lf 1056881) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639157) (lf 3211631) (lf 12416639157) (lf 12416639157)) (node (lf 1679437) (lf 9371909873022863589454) (lf 1679437) (lf 1679437)) (node (lf 14832853205) (lf 7382384678) (lf 14832853205) (lf 14832853205))) (node (node (lf 1319065) (lf 3277083) (lf 1319065) (lf 1319065)) (node (lf 12685058205) (lf 3539327) (lf 12685058205) (lf 12685058205)) (node (lf 130306155323533) (lf 141304022384682) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105567) (lf 5503500338) (lf 2105567) (lf 2105567))) (node (node (lf 163830319906859) (lf 3277107) (lf 163830319906859) (lf 163830319906859)) (node (lf 1548465) (lf 9298122870339612098590) (lf 1548465) (lf 1548465)) (node (lf 16174948559) (lf 76971317444620) (lf 16174948559) (lf 16174948559)) (lf 69826438094895))) (node (node (node (lf 112711552966797) (lf 139654890217658) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 3359063) (lf 11879702701) (lf 11879702701)) (node (lf 57729259970569) (lf 9371873826633658515502) (lf 57729259970569) (lf 57729259970569)) (node (lf 1794139) (lf 90165456715812) (lf 1794139) (lf 1794139))) (node (node (lf 1270046982769180699) (lf 3252619) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 32439015923739) (lf 3252619) (lf 32439015923739) (lf 32439015923739)) (node (lf 59928551661581) (lf 9372081014206750490710) (lf 59928551661581) (lf 59928551661581)) (node (lf 14832803997) (lf 111056177938470) (lf 14832803997) (lf 14832803997))) (node (node (lf 99517413531813) (lf 3522847) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 7822203199355556839452) (lf 8523341879) (lf 8523341879)) (node (lf 1695823) (lf 10805198918) (lf 1695823) (lf 1695823)) (node (lf 1777873) (lf 137447141326898) (lf 1777873) (lf 1777873))) (node (node (lf 24741897609229) (lf 3350935) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613893) (lf 9372080983420424912926) (lf 1613893) (lf 1613893)) (node (lf 1522266157846528083) (lf 78070828908558) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140753663295664))) (node (node (node (lf 918828892453732493) (lf 16980599021) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1378133375436881971) (lf 3408225) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 118761216090248) (lf 9371909855430677545006) (lf 118761216090248) (lf 118761216090248)) (node (lf 138003676356811) (lf 5503270950) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 120958896832669) (lf 3178765) (lf 120958896832669) (lf 120958896832669)) (node (lf 12752224443) (lf 3375485) (lf 12752224443) (lf 12752224443)) (node (lf 121509793849541) (lf 141304022384666) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523603999) (lf 137447141425190) (lf 8523603999) (lf 8523603999))) (node (node (lf 30239724216359) (lf 3260709) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325103) (lf 8043618171436002656284) (lf 12819325103) (lf 12819325103)) (node (lf 61028197523471) (lf 74771488718856) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 6979993670) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97318390243469) (lf 3227973) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111747322053) (lf 7822347321140702724136) (lf 117111747322053) (lf 117111747322053)) (node (lf 51132995510293) (lf 3355754516) (lf 51132995510293) (lf 51132995510293)) (lf 16980287669)))) (node (node (node (node (lf 581647) (lf 2089209) (lf 581647) (lf 581647)) (node (lf 130303739076749) (lf 3195211) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839069255) (lf 9372026945722454507560) (lf 5839069255) (lf 5839069255)) (node (lf 1777879) (lf 3355754522) (lf 1777879) (lf 1777879))) (node (node (lf 113261375783055) (lf 17114816703) (lf 113261375783055) (lf 113261375783055)) (node (lf 1396149973103861798) (lf 3178861) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 13826097355) (lf 9371900852629469298742) (lf 13826097355) (lf 13826097355)) (node (lf 8389369941) (lf 5503336486) (lf 8389369941) (lf 8389369941))) (node (node (lf 270367) (lf 3277077) (lf 270367) (lf 270367)) (node (lf 12685107381) (lf 3408255) (lf 12685107381) (lf 12685107381)) (node (lf 130305886871693) (lf 141304022384678) (lf 130305886871693) (lf 130305886871693)) (node (lf 106390194915959185433296928) (lf 107757643006002) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 101716168319113) (lf 3260715) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564861) (lf 9297915704756752678942) (lf 1564861) (lf 1564861)) (node (lf 7583965263) (lf 76971317182476) (lf 7583965263) (lf 7583965263)) (lf 138554573168844))) (node (node (node (lf 109961364504713) (lf 2056315) (lf 109961364504713) (lf 109961364504713)) (node (lf 61026049810447) (lf 3342667) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259987013) (lf 9297996778346138517550) (lf 57729259987013) (lf 57729259987013)) (node (lf 16711885013) (lf 5503500314) (lf 16711885013) (lf 16711885013))) (node (node (lf 117659959279768) (lf 2105599) (lf 117659959279768) (lf 117659959279768)) (node (lf 16711622837) (lf 3285391) (lf 16711622837) (lf 16711622837)) (node (lf 59928551710789) (lf 9372081009808703979598) (lf 59928551710789) (lf 59928551710789)) (node (lf 14832853197) (lf 137447141163046) (lf 14832853197) (lf 14832853197))) (node (node (lf 160531650773029) (lf 3293467) (lf 160531650773029) (lf 160531650773029)) (node (lf 12684992669) (lf 9297870667660967264284) (lf 12684992669) (lf 12684992669)) (node (lf 130306960629957) (lf 10805100594) (lf 130306960629957) (lf 130306960629957)) (node (lf 1810649) (lf 6979895346) (lf 1810649) (lf 1810649))) (node (node (lf 163831125213227) (lf 3359031) (lf 163831125213227) (lf 163831125213227)) (node (lf 2105533) (lf 9371909846634584522782) (lf 2105533) (lf 2105533)) (node (lf 16174948557) (lf 78068681326606) (lf 16174948557) (lf 16174948557)) (lf 1648379043718479918))) (node (node (node (lf 94568470151309) (lf 138555311210682) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702673) (lf 3424599) (lf 11879702673) (lf 11879702673)) (node (lf 114912455598217) (lf 9298113871936450363438) (lf 114912455598217) (lf 114912455598217)) (node (lf 50033349713947) (lf 90164651507748) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1270064576834273307) (lf 3350935) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 67623924949035) (lf 3449251) (lf 67623924949035) (lf 67623924949035)) (node (lf 114912724082885) (lf 9372081028500401651824) (lf 114912724082885) (lf 114912724082885)) (node (lf 14832738461) (lf 6979993638) (lf 14832738461) (lf 14832738461))) (node (node (lf 11544101029) (lf 3178789) (lf 11544101029) (lf 11544101029)) (node (lf 8523341871) (lf 9297942725255005323292) (lf 8523341871) (lf 8523341871)) (node (lf 44535523106831) (lf 141304022384710) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445732885817342951584) (lf 107757643022404) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 59926403964965) (lf 3440961) (lf 59926403964965) (lf 59926403964965)) (node (lf 178125984563269) (lf 7822203205952626606120) (lf 178125984563269) (lf 178125984563269)) (node (lf 1744981) (lf 1125977980355887118) (lf 1744981) (lf 1744981)) (lf 1007699))) (node (node (node (lf 112161730035853) (lf 16980599005) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 3490145) (lf 1482805) (lf 1482805)) (node (lf 181424653697099) (lf 9372080992216517935150) (lf 181424653697099) (lf 181424653697099)) (node (lf 122060556427466) (lf 129749620178982) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 990895282853224588) (lf 3293453) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 137451705696443) (lf 3391869) (lf 137451705696443) (lf 137451705696443)) (node (lf 130305886871749) (lf 17247322150) (lf 130305886871749) (lf 130305886871749)) (node (lf 14967070935) (lf 4698030122) (lf 14967070935) (lf 14967070935))) (node (node (lf 3691372583) (lf 3309861) (lf 3691372583) (lf 3691372583)) (node (lf 12819325087) (lf 9298086840443081441308) (lf 12819325087) (lf 12819325087)) (node (lf 114912858300559) (lf 74772294189064) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 129749620506694) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 130304007577765) (lf 3260741) (lf 130304007577765) (lf 130304007577765)) (node (lf 13691846853) (lf 9298086847040151207976) (lf 13691846853) (lf 13691846853)) (node (lf 14564368581) (lf 107756703236116) (lf 14564368581) (lf 14564368581)) (lf 16913465556)))))
set_option maxRecDepth 524288 in
private def p9862 : Prog := (q (q (ReplayFast.packedGroup 6 0x43c07c800904f60eb40d08007020d01160fd8283020a05e4078834f07460f4c1e781f300020d740848397048e00141b583730362011409683ed0529042603b837700c608d2083c27500c20024001839306820dbc1ac837b06c60114018800c820b07ec204838281e3063c07881fb020e0e940848179032e0412083c18f03f61022082c0f9020a041c091829102e9063e1fe81fb070605e407883cb07a2065c10e8279025a04c41d181e703d60dac002800101320dcc0e8835c81e307ec1fe8401031e10240bc840901ea0d1c07881cd021e002407c823f06c5073600483a8831f0ff414181fb070605e407a83d107460f4c10e82a5031e02341b5809f07e209140e683e704fe01b410080fa880307ec2008409068e102c0bc83fd050607ec07a8009054a063c2018362880307ec1c1817907fa0a0c07a839707a2063c152809f05760daa1d2c00907490a0e0fd83bf00120e6a11fc283031e08fc200440b80120e4a204c00906f9101e10e81e8880b089c10a41d183a20132201c09f0575100604f83f0854b0a940a383ff843a079c0f5809902d90ff60fb81fb075e00241fdc1f703f60f52022c029036204ec0b080450049081605983f2840301cc09681ea83a307440c94123832e048a078c30d028e021c0788084831f087410282010572063a1fcc21d0409017e02f8070831f063c0c14145828a013a073c0e700e6006a129c08d04a50dde046839e856f07ec1d2423b83e60762111c223008208ec1664247856e091c1bb43f7814a016a1f6c10b01ee09ec13e81a1038e07621f5c1fb07190f960fd83da84c3065c1f64249811a09220f2c26103c90e7e03b806c86eb01cc1ba417b82b60f82089c11302f603e21bdc07b06ef04d401c827101f50a4e05a83e484cb02e41e1410984fa09fc132829302f2065c0ba8109024508ce09983eb024308cc0904375825a03ba15bc13507e20adc07d436180f2004a138c27100250d5e03a80b50142090a1a9c39f00f60d82007c18d0322003a028c0a100a10d36004800306b50d2e05a807704850036014800c802f00a400b4349816a01ba1a3c00907550d0e0318274867f07ec1b94145828a079219ec37503f20dea150c1f703f60dda0d8c0290252064c0d8801881cb065c072812f054209f219dc00906f1062e0c581828037005c00d81b7836e00f20a2c1c704b503c6078801e81b7036c061413b8276051215cc1ad036604a20a2c14501e5036602380d8834b05a40d2421b827e0ae20e4c1ab043506960b580fe834706940e481a28623021c02b430f826e03fc0b58126861b051c09441ef811e07ba162c17f030203ca161c13f0251090e121806e8583087410b416d82da013215dc07507e2014c0e6825c857302c40e08128810b021c02d4083828203fa03fc08500fe030a03ec07d0106030a15bc23f05050ad60938103025203fc0c681c1035a05ac079429f83e607920b8c1710099016602b80cb00b1075e0f581e902de01320c9c02901de0064067803c816304fc0934033832602c401940bf82a203fa01fc0bf007d03ce05f81d6818702fc07940c18182039c06142958062003a127c2c101f107660ec824f03c903660de80d9053d0a1603c8294801f00a4007426b84d60a12157c141024d0aa615f804a854b051c09342a380020d7a08fc159023d08ce119828e849f01cc12742a184ca048214ec0a300b10a6611b82b2852f05c40c6811a84eb07cc0ec427184660a0a12ac08f00d9094e1f3806c83bb01cc0ee824f80c2015a0eec12d03ba03fc08581d881cb04bc0bc80fa8127024c072424d845e09a2124c23500d9087e10f8216848f027c039805a843708ac10d42218452088210cc22b043109061508252847f09d4124423384ea0902118c299049d08be14c823e84230adc14b41f5856e09c20e9c2af049907361578246838f0ad415441a185760a92092c2b90545012e14e81c68083011c020403b809600ea026c23303e900ce026803281e306c40924015819e0052077c029003503ae03a806e817f03ac1178231017e085407780bc817f0b1419d80f101d6024407780bf046208bc0e981cd04aa0b0c18783110422068418642c386760b0c04681f906850cee1a3800906ad0ab615d82ac8673043c07b42c586960cfa158c1ef023e0a3614682b08437031410d429b838e0a6c0204255858a095405c80bb069109561a680b506a508ee11d8254858b0ce419e80b7067509de05d806e81cb09dc0724273847609ca137c2c504dd0a6e14d8251858a09421a8c35101f10fd607d82c186a2014215fc2c1057d0d4612f828185320a02034c05500d10b0e0fc8350853f071c11082a705350496066803d809600f201fc16b03820a7c01f81d7024a0634081429f835a06bc081416583e607ba01fc16b02c9005602581b7002a00fa11cc239053e071a153c2c505850a5608f83ef00dd0a461328290844708a41114289858a0a52130c26104d70ae41534237846e09aa132c2b5051108d6132804f046a096a12bc1410205090e029825704c100b601c8037005a092c15c824287e700e401b4293855e0a4a1f8c0390059095e15c8256847b0ae411e426d855e09b2013c029004d0d2e004834a87df09a4146c29905190fb60978279824203ec14282b904f10fae03d813307d300e400943e7856a09921f2c08d00e1) (q (ReplayFast.packedGroup 6 0x3541e0404781aa011c028c0090709011e06e806300a20974136825b07ce028406f80b500be011a06ec00901aa0f32011c1a5004503560fd8009020e0f3c05383bf07a60354084800100e601d41ae836b01ba0f4209cc1fb054504de0d98182824f065407c411780120f12088c0090705041e0048005067e0de2071c1590245013e071804f01e700241cc40f180120f02027c04f01c600241c740e980120f32072c0050675038e00483eb03f60024027839681030204093812b033a04ea040c161012a04ec11a407b827e0442027c009009e01ec0fd83d280f701ec02781fb077e0dac07183ce80f7013c03d808103f6029e02283c4812f00141b940818106095c157830f012d01ee002833e809f0f3403d819d01d2013c1b6808103da0f5a040c0e907ba049c083813507fe0f7a027c0e900f6066c09383dd01020f7c031811507ae03940278259034200141bc819307c2029c1a14081843a03c40f3808102d903a603d819d025a03a41b683dd020e0f5c09b82010002033c1af40e987ba018c0a383df025a0f840f980e5028901ee09480f306da045c09682c307be01ec07483dc822f03cc1b6812d07ae0f74083c063070a028402883f504be05dc117801107d201ec1ef40f3825a0c341ef83dd01ca03a6031804f04b6071c14f83e081cb01dc1e040e380ea035206fc0df01ca00241c440df87d60e3a06ec15101dd035e044839e81ab018c12440cf833a066c0808119019d034e03a824281a3000c1ac409582be0252011c023038a058a05cc1f3011a027205bc0b7077e09941c540b7816e02e405d83d4816f0e3405b8390803b00e400e40b9817202d41e140cf822e03ca065c08d0361032609e816a818b052408b80fe817f07dc1d740bd80f20d22058c03904e203da057c029019d02b609f80b1020502ae0c88182813b01e40ba4099826600e41b040978572063404ac16101e5024e0fd83c0811f0a340b2406982b6023a02ec1770021012e04a8097003501260bc80108083054404380410109011e05a809c8083040c0fe81ea806f07ec1d04033816a00dc038401581c60242008c3f9017a005404c821d03fe02bc06580c3006602b406f8041002205cc0264041817a05c400a4011843a0fe405e81ff015e005404c8069002100ce10e84048023082401780110065008610b81c30429005610e81e707f202f406581ff015e083405f80c90186089c07c81af033e0fe410e81ff015e02f40f3820d019201a406580c3044e085400a80f9035e05a406f80dd015a03440ed820f037206fc06980930156011c0c480d5009206a4025804105ea0c7c19b8021045a059c0e640418452088416482cb0422090411c818502ae059c02082f080970c8c19783130442041c02e4047831203a415e82a704a209bc1448221018a035c02380410096061402e81570629035e11582d105e6050c17540c584560c9416d8143065102ae06580af0186034405580e9057a0a9c1288221065a0bbc18e8021008102ae18d82ed066a035c1954093819602bc06180d1027202ac0b7822105c20c641998331018a01740fa8049012505be16382c9057e07d402e82d503920c5a09cc32705d20c2c06b832081a704e40b78221058e0b2c15f824101d20bec17381d101a60bfa0b7c30506120c0418382d3031208ac0a1c167035504e618182e505ee035c17e40bf8272050c079819d017d032610e81ff0192081c10a40e9834e0862025c22b034e012a064c0bd01d203220a9c1cf03aa054a08dc09900990336004836c8097012c15f8218818f07ec1b740bd81e2033410e81e902de0fe410a80c70179035616f82e3059e0b5c16c80d50375033610e820703fd02f602680e9017902fe11280f8803b09dc05d8036801702fc0a88085010e0c4408b81190236002c00e80cd0079086e0fd838683db0c3c10081028223087407f80f102e2079a047c08f04aa0a640b2410d821a04441ee41c187aa06f60fb83cc81af035c0dd416b826e03ca08ac2af0106095c0b581148163086c100815f01610536043814d01e102b606380ac82d307040b480f281fb03f40c94115840203f40ce8128814f043c08a835e805700ac00c405d8156017405341bb837a00840f6822281a7034c0dd8040835701240d582a9039107360dd829a819f03bc0678018812708b4049408b86e2022c1ce40dd818e0374061403f81620b0c01f81cc828305040f2405386a2014a122c3e5079508fe0c08102846b066c094403784d208c401b421380ea0da20dac1fb072502b60da80ac827706d409d4201836a0b1203ec1b500f901fe0da807e83cb06d415a403f836a00fa079c1b501e5030e0da80c282e302640b841d9827e079a0e8c2f905fe008417341b5836a0d3c0048340839b04fc07f41b583f60d140048354836307cc0ba418f826209e208dc1030235036e0328056815b02b406d4179843a0b0410a81c3035a067a0bac1e500d9041e13982cc807b06d401e408b8116023c1dd40d984520362082c0290021032606480bc81f3087410940f1843a07aa022c04501cb07ec1c68009070d011607281fb008a05e4204404581ca011407881fb04c20e92072c04501e207ec1c180e50795011607881fb020a05e40228107048e073408780f9001209ec13e83ad06c606840e3800703e60764001836f025a06c41ac4107839a) (ReplayFast.packedGroup 6 0xe041b3803900f202f4134822f0462009c00940018012002c00081228017000c00c800d000600641ca804b00060ecc1a680070062007400580290772007c00a83bb076e039c055401d80060e9c1c4839d016a0ecc1a6838106ce006c00e83f3032a000c1d38389016a00b41dd83b902b204fa00ec003074e0e241c0824b03a608f4133809906920ee4039821d01b6075a00cc00301be011c1d98381074e02841a6800700620e741a580d3077200641b3400383f600941cd8025043607ec01e8025006e012c0cb802106fa000c1b1801d04660ebc1d58049075a02cc07183ef01d5000e01e8025006e012c0108007006200ac1d680e3051e000c11b83590032008c06b83aa806f00940228041028200da020c021007a0094022804107420dfc1ab83648083009401f804f03f60df41b18041016602ec1d7830f0006001c1ac80310212033c060821f012901060378269045e08c41f4802787e604b40ca81288043008401e81fb004a02fc012802b0006001c1ac809d0061008601e802500a207ec068803d004a07ec1c3802b0096065c1be81f7075e0eb40ac80e3050e0a2c15681d3075201041d5802703e6023c1b18107004101061c38041009208141b14051804a06d201ec1fb00a100860108030804f065c04c81330241003e013800e80570e9c02283a0803f0e741dd812d00820ee4081818101fe06341d3801f00ae0164039803d0036045402583b700d200c40c9802b0239007e0968389074e0eec02083b901fe042c081806100be01cc02d80a5007a007a02fc34904c6068413a83b680ab0d341d9403387ce0d2405a8071038e000c1ad83b700360eec026808b077201540ef803280ab03d401a83b701ee09ec13e81a1038e08ec1dd4051801e0e8a027c35300ee084a01dc03b0769012e15b83b4807704bc1dc403587620ecc08783b68063031c1b8402d805a005a000c001009d009e000805e804b07ec00740218112008a00dc1fb01b9003e004804700020e5a006c00101e500160338081041a003c10180a5006a089c0548187041500060008021004900060028147005200040138081041a003c10180a5003600c402a800c804f050c012c0270002001408a8024806707cc0f1837503c1009e0138145067a001c0584027828e009c000800501da095c07e8082800b00cc002402d81f20384160401780ce01d2002c0050002005c03d8024802f005c013c0f5004b002405340178002001407680ad002d00860fd80e4800b00cc00240178012025a002c005022e00241b583d1077e0f3c1e98135017100160a3800100120f340028373013a0fea000c01703f60004028401782220006000802c802b019c03e83f7006900060008021007600240268093002a00240008021027207ec1eb83dd07c20f7c097808d03e600140ba837900e6005c02d80ef014a06da00ac0090002024c01080010012052c0fd804107ba0f841ef808d03e60054158816505560acc092823703ba01b200ac1550236009c014802500960052026c21d010a0c44043804d03d2028c035404d843a0c44043814d03d2019402640018012029c00483cf004200041ae809700820f441df802907a602341e68023071a023c02581550122010c01240238052008c013403b801204ec00481c0804300cc004802106d60f2c1e281bd07aa051c033803b002205dc0c7819501f20b04070807580fe0fdc03a403b80120efc1e78021078a0f2c1b5813107a202e41e94021804200b60048244804300cc06480c30012032c0a483bf06d600041ae80c5071a00ec0cb8039016e00440108177016600b41f9809f03a6016c133809a819700cc1e8406780ce0a72064c033019200241df83cf0796032c1e940c980120daa061c03301d101d6061807f01b500d6061807d01b500ce01981fb01e100ce0198147006a002403a409d861e0794084813d012a030203ac1fb07ba02c41b6807507c20f7c046811f013900ce0fd80cd028e00d40a1800903f60e141f0808d02020e3c0628011007208040938032806b032400481f903f60f5c1b6838507c202341ee814f016a00e4149803304c609a40ca82ad04620a04094812b006a044c096815501f603dc0f8817d021a0362065c0790266032a064c1fb01920024080c3db07be0db41c2838f00f202641268348819300240fd80b107b60f5c1b68011043a04c40bb813703d603ec1f0807304a609f2060c1030202046406440b78346030405b82dc824f0894093414f808a0e3a0a5c00103f600241af414383f207ec0a14149829e08fa0a3c00900020d740fd835e826f054c09b409b80e601ba04ac1cb012900ae0a5802a80d7026c03541458542001c1fd414380120f8a08fc12d03c903b6076811e827f04cc142413b83f20fec1f1411f879207dc1e340a7814e0f32069c0b501a501d6062821d00e9046e0bd8378803b066400e40fd830203f2010c011043a008410040ab853e09ac08f40758156046c0ec401d80ea0072091c3fb01630f340fc83e2815f04d4058401982a200a40578018821305fc0c08201012b02540ce812a820f05740f7403f815a00fa02fc1fb00bd03b60fc81fb07b103760fc83bc813b07cc04e408f811e048a025c0ed009503560d6818a815704fc0f54063835a02aa02fc04701e50066081803d0031011e004804701aa0f72023c0470012))) (q (ReplayFast.packedGroup 2 0xe041c48035073a006c0038031000a0d9c00583b9069a0044000802d002e03540318043015200ba005c079015d0016001800100560ec41d98389076e0e7400d8007006200cc026827d06720d34002803a8013000c02a40018002000c1d3800b0012045400d4009800600041d38389073a02d4005803f0772) (q (ReplayFast.packedGroup 1 0xac0018381000a0e5405083b107660e24004801b00ba004401a839d000e093c02982bb006201840398367080e0a5c08240058006000401583b10766) (ReplayFast.packedGroup 0 0x7800100060e040158389000a0e54050800707720d2c1ce40078002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9862 : (runProg 5 (evenMask 217) (s9862,get4 s9862 0) p9862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h66 h69 h75 h85 h89 h105 h114 h115 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u123 (R u115 (R u113 Z2603 113) 115) 123)
  have u119 := (R u123 (R u115 (R u113 Z2612 113) 115) 123)
  have u99 := (R u123 (R u115 (R u113 Z2615 113) 115) 123)
  have u83 := (R u123 (R u115 (R u113 Z2616 113) 115) 123)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have good : Claims4 f s9862 := ⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1137,Z3639,Z1137,Z1137⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5396,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u122 Z2179 122),(R (R (R Z7220 u74 74) u83 83) u105 105),(R u122 Z2179 122),(R u122 Z2179 122)⟩⟩,⟨⟨Z320,(R Z3234 u59 59),Z320,Z320⟩,⟨Z1315,Z3763,Z1315,Z1315⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5680,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7578 u83 83) u89 89),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩⟩,⟨⟨(R Z749 u11 11),Z3380,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z3875,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z1957,(R (R Z6406 u83 83) u89 89),Z1957,Z1957⟩,⟨(R u112 Z2429 112),(R (R (R Z7653 u85 85) u99 99) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z989,Z3517,Z989,Z989⟩,⟨(R u96 Z1602 96),Z5177,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2018,(R (R Z6959 u83 83) u85 85),Z2018,Z2018⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7778 u99 99) u105 105) u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R u123 (R u115 Z3033 115) 123),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1148,Z3665,Z1148,Z1148⟩,⟨(R u3 Z1783 3),Z5417,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2243 48),(R (R (R Z7416 u77 77) u83 83) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨Z380,(R u48 (R u32 Z3274 32) 48),Z380,Z380⟩,⟨(R u123 (R u75 Z1405 75) 123),Z3813,(R u123 (R u75 Z1405 75) 123),(R u123 (R u75 Z1405 75) 123)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5704,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u48 Z2361 48),(R (R (R Z7582 u83 83) u89 89) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3420,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1547 96),Z3883,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z1962,(R (R Z6452 u85 85) u89 89),Z1962,Z1962⟩,⟨(R u112 Z2472 112),(R Z7696 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z3524,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u96 Z1645 96),Z5251,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2058 112),(R Z6966 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3108,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z3701,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1830,Z5541,Z1830,Z1830⟩,⟨(R u112 Z2281 112),(R (R Z7460 u77 77) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R u75 Z600 75),(R u112 (R u96 Z3306 96) 112),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1458 96),Z3824,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z1931,Z5849,Z1931,Z1931⟩,⟨(R u112 Z2378 112),(R (R Z7590 u83 83) u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3460,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1572,Z5072,Z1572,Z1572⟩,⟨Z1969,(R (R Z6520 u89 89) u119 119),Z1969,Z1969⟩,⟨(R u112 Z2478 112),(R (R Z7700 u89 89) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z3575,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1656 96),Z5308,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2073 112),(R (R Z7100 u83 83) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z3179 u58 58),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z3756,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1859,Z5571,Z1859,Z1859⟩,⟨Z2315,(R (R Z7532 u99 99) u105 105),Z2315,Z2315⟩⟩,⟨⟨Z676,Z3337,Z676,Z676⟩,⟨Z1485,Z3866,Z1485,Z1485⟩,⟨Z1953,(R (R Z6304 u77 77) u85 85),Z1953,Z1953⟩,⟨Z2401,(R (R Z7613 u83 83) u105 105),Z2401,Z2401⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3489,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1582 32),Z5136,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z1989,(R (R Z6807 u83 83) u89 89),Z1989,Z1989⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7753 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z1105,Z3632,Z1105,Z1105⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5338,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2145,(R (R Z7138 u99 99) u105 105),Z2145,Z2145⟩,(R u57 (R u49 Z2911 49) 57)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1138,Z3641,Z1138,Z1138⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5402,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R (R Z7239 u74 74) u89 89) u99 99),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z3236 u59 59),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u122 Z1348 122),Z3793,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5685,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R (R Z7579 u83 83) u89 89) u99 99),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩⟩,⟨⟨(R u75 Z767 75),Z3412,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z3880,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z1958,(R (R Z6408 u83 83) u89 89),Z1958,Z1958⟩,⟨(R u112 Z2430 112),(R (R Z7659 u85 85) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z993,Z3519,Z993,Z993⟩,⟨(R u96 Z1606 96),Z5192,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z6960 u83 83) u89 89),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7781 u99 99) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩⟩,⟨⟨⟨Z186,(R u123 (R Z3048 u121 121) 123),Z186,Z186⟩,⟨Z1160,Z3666,Z1160,Z1160⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R u112 Z2269 112),(R (R (R Z7425 u77 77) u85 85) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z383,(R u48 (R u32 Z3280 32) 48),Z383,Z383⟩,⟨(R u32 Z1418 32),Z3818,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5826,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u48 Z2364 48),(R (R Z7583 u83 83) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3441,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1556 96),Z3885,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z1963,(R (R Z6460 u85 85) u99 99),Z1963,Z1963⟩,⟨(R u112 Z2473 112),(R (R Z7697 u89 89) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z3525,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u96 Z1647 96),Z5291,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2061 112),(R (R Z6983 u89 89) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z3152 u117 117) u121 121),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z3703,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1832,Z5564,Z1832,Z1832⟩,⟨(R u112 Z2287 112),(R (R Z7490 u83 83) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨(R Z617 u74 74),(R u112 (R u96 Z3310 96) 112),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1466,Z3825,Z1466,Z1466⟩,⟨Z1934,Z5852,Z1934,Z1934⟩,⟨(R u112 Z2385 112),(R (R (R Z7598 u83 83) u99 99) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3465,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1578 32),Z5087,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z1972,(R Z6532 u89 89),Z1972,Z1972⟩,⟨(R u112 Z2479 112),(R (R (R Z7701 u89 89) u99 99) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z1095,Z3579,Z1095,Z1095⟩,⟨(R u96 Z1658 96),Z5309,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2076 112),(R (R Z7119 u89 89) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2841⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3182,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),Z3758,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5575,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2329,(R (R (R Z7567 u83 83) u85 85) u89 89),Z2329,Z2329⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z3339,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1486,Z3868,Z1486,Z1486⟩,⟨Z1954,(R (R Z6308 u77 77) u89 89),Z1954,Z1954⟩,⟨(R u48 Z2410 48),(R (R (R Z7614 u83 83) u105 105) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3491,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1599 96),Z5137,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z1993,(R (R Z6811 u83 83) u105 105),Z1993,Z1993⟩,⟨Z2734,(R (R Z7769 u99 99) u105 105),Z2734,Z2734⟩⟩,⟨⟨Z1114,Z3633,Z1114,Z1114⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5361,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2151,(R Z7157 u105 105),Z2151,Z2151⟩,(R u57 (R u49 Z2913 49) 57)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1139,Z3661,Z1139,Z1139⟩,⟨(R u3 Z1772 3),Z5407,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R Z2214 u11 11) u59 59),(R (R (R Z7258 u74 74) u99 99) u105 105),(R (R Z2214 u11 11) u59 59),(R (R Z2214 u11 11) u59 59)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u123 Z3249 123),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u122 Z1351 122),Z3794,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z1899,Z5686,Z1899,Z1899⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z7580 u83 83) u89 89),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩⟩,⟨⟨(R u75 Z768 75),Z3415,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1535 32),Z3881,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z1959,(R (R Z6422 u83 83) u105 105),Z1959,Z1959⟩,⟨(R u112 Z2436 112),(R (R Z7688 u89 89) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z1027,Z3521,Z1027,Z1027⟩,⟨(R u32 Z1642 32),Z5201,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2025 u99 99),(R Z6961 u83 83),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u123 (R u122 Z3081 122) 123),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1161,Z3668,Z1161,Z1161⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R u112 Z2279 112),(R (R (R Z7435 u77 77) u89 89) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u48 (R u32 Z3284 32) 48),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z3820,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1924,Z5827,Z1924,Z1924⟩,⟨(R u112 Z2375 112),(R (R (R Z7584 u83 83) u89 89) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3446,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1557 96),Z3886,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z1966,(R Z6492 u85 85),Z1966,Z1966⟩,⟨(R u112 Z2475 112),(R (R (R Z7698 u89 89) u99 99) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z3559,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1649 96),Z5301,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2064 112),(R (R Z7002 u99 99) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2807⟩⟩,⟨⟨⟨Z293,(R (R Z3153 u117 117) u121 121),Z293,Z293⟩,⟨(R u96 Z1229 96),Z3716,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1834,Z5565,Z1834,Z1834⟩,⟨Z2295,(R (R Z7494 u83 83) u105 105),Z2295,Z2295⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3322,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1483,Z3854,Z1483,Z1483⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R u112 Z2387 112),(R (R Z7605 u83 83) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z920,Z3467,Z920,Z920⟩,⟨(R u32 Z1579 32),Z5108,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z1977,(R (R Z6574 u99 99) u105 105),Z1977,Z1977⟩,⟨(R u112 Z2481 112),(R (R Z7704 u89 89) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z1101,Z3613,Z1101,Z1101⟩,⟨Z1712,Z5312,Z1712,Z1712⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7121 u89 89) u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R u122 Z3189 122),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z3759,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5576,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2335,(R (R (R Z7571 u83 83) u85 85) u105 105),Z2335,Z2335⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z3372,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z3873,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z1955,(R Z6348 u77 77),Z1955,Z1955⟩,⟨(R u48 Z2411 48),(R (R Z7617 u83 83) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z941,Z3493,Z941,Z941⟩,⟨(R u96 Z1600 96),Z5143,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z1996,(R (R Z6830 u89 89) u99 99),Z1996,Z1996⟩,⟨Z2750,(R (R (R Z7776 u99 99) u105 105) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z1133,Z3635,Z1133,Z1133⟩,⟨Z1749,Z5390,Z1749,Z1749⟩,⟨Z2154,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2154,Z2154⟩,(R u122 Z2991 122)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R u123 (R u115 Z3030 115) 123),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1140,Z3663,Z1140,Z1140⟩,⟨(R u3 Z1774 3),Z5414,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u123 (R u75 Z2225 75) 123),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u123 (R u75 Z2225 75) 123),(R u123 (R u75 Z2225 75) 123)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u123 Z3250 123),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1385 u11 11) u59 59),Z3810,(R (R Z1385 u11 11) u59 59),(R (R Z1385 u11 11) u59 59)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5692,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u48 Z2360 48),(R (R (R Z7581 u83 83) u89 89) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3417,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1546 96),Z3882,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z1960,(R Z6448 u83 83),Z1960,Z1960⟩,⟨(R u48 Z2471 48),(R (R Z7690 u89 89) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z1029,Z3522,Z1029,Z1029⟩,⟨(R u96 Z1643 96),Z5206,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2038 48),(R (R Z6964 u83 83) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3105,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1164,Z3670,Z1164,Z1164⟩,⟨Z1821,Z5540,Z1821,Z1821⟩,⟨(R u112 Z2280 112),(R (R (R Z7454 u77 77) u99 99) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R u112 (R u96 Z3300 96) 112),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1452 96),Z3823,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z1930,Z5837,Z1930,Z1930⟩,⟨(R u112 Z2376 112),(R (R Z7587 u83 83) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3447,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1559 96),Z5071,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z1967,(R (R Z6498 u89 89) u99 99),Z1967,Z1967⟩,⟨(R u112 Z2477 112),(R (R (R Z7699 u89 89) u99 99) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z3572,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1651 96),Z5302,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2070 112),(R (R Z7096 u83 83) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z3156 u117 117) u121 121),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),Z3719,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1857,Z5570,Z1857,Z1857⟩,⟨Z2313,(R (R Z7513 u89 89) u99 99),Z2313,Z2313⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3328,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1484,Z3861,Z1484,Z1484⟩,⟨Z1951,Z5871,Z1951,Z1951⟩,⟨(R u112 Z2389 112),(R (R (R Z7612 u83 83) u105 105) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3488,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1581 32),Z5113,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z1984,(R Z6600 u99 99),Z1984,Z1984⟩,⟨(R u112 Z2487 112),(R (R Z7734 u99 99) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z1102,Z3616,Z1102,Z1102⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5333,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2136,(R Z7127 u89 89),Z2136,Z2136⟩,(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u122 Z3190 122),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1307,Z3762,Z1307,Z1307⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5586,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z7573 u83 83) u85 85),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩⟩,⟨⟨(R Z721 u77 77),Z3378,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1516 u77 77) u85 85),Z3874,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z1956,(R (R Z6404 u83 83) u85 85),Z1956,Z1956⟩,⟨(R u112 Z2428 112),(R (R (R Z7634 u85 85) u89 89) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u3 Z953 3),Z3495,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1601 96),Z5170,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2007,(R (R Z6849 u99 99) u105 105),Z2007,Z2007⟩,⟨Z2754,(R (R Z7777 u99 99) u105 105),Z2754,Z2754⟩⟩,⟨⟨Z1134,Z3637,Z1134,Z1134⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5395,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u122 Z2176 122),(R (R Z7217 u74 74) u83 83),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9862 ok9862)
