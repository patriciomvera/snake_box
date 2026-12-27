import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s39549 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3490145) (lf 8560090982201348735014) (lf 1204363)) (node (lf 3892756531) (lf 9298239963929923944478) (lf 3892756531) (lf 3892756531)) (node (lf 43435743043599) (lf 1157562552718147598) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533773) (lf 1126015363751493640) (lf 8389533773) (lf 8389533773))) (node (node (lf 1187857) (lf 9371648630159615164432) (lf 9224443991430813040690) (lf 1187857)) (node (lf 12416639157) (lf 9298086850338686091310) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369477) (lf 909818389160312865) (lf 48933972369477) (lf 48933972369477)) (node (lf 65978550091828) (lf 9076689873965052117004) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 32437673631771) (lf 8043618169236979400728) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 9372080998813587701818) (lf 12819325087) (lf 12819325087)) (node (lf 14564384981) (lf 1044946175029739594) (lf 14564384981) (lf 14564384981)) (node (lf 68177976049722) (lf 8781541969884674048014) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 11879653543) (lf 9150566931048665137180) (lf 11879653543) (lf 11879653543)) (node (lf 57729796874249) (lf 91270269943816) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523604055) (lf 801722100888010760) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 9002920916466635718676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 9002902911963730853926) (lf 40134926016521)) (node (lf 11363716799950966136852) (lf 9150548923247225389096) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 131406606491851) (lf 1157552657516003348) (lf 131406606491851) (lf 131406606491851)) (node (lf 69276682272814) (lf 666609712409772044) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 12013707411) (lf 7527046280379342618640) (lf 9224317900536851087428) (lf 12013707411)) (node (lf 4228341787) (lf 9371864822732938641460) (lf 4228341787) (lf 4228341787)) (node (lf 134704470319301) (lf 882803394304573490) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 6567707501054132387854) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 8043492070646436053020) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564849) (lf 8855419052257054507084) (lf 1564849) (lf 1564849)) (node (lf 67626341195859) (lf 1071984265468428392) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372081034554964132026) (lf 9003083042754686468110) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11879686285) (lf 7379481342685233922078) (lf 11879686285) (lf 11879686285)) (node (lf 1044953874766045382) (lf 141303619682312) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 778329) (lf 130849265893384) (lf 778329) (lf 778329)) (node (lf 3473693) (lf 1125991174495322138) (lf 3473693) (lf 3473693)))) (node (node (node (lf 95117487743115) (lf 878304192388087836) (lf 9076843010646034153510) (lf 95117487743115)) (node (lf 65424767508531) (lf 8043699245025388494892) (lf 65424767508531) (lf 65424767508531)) (node (lf 5436448785) (lf 141300398063642) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 1071933684510310412) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 9150485859658302554128) (lf 9003056051943247773766) (lf 99516339658901)) (node (lf 1548349) (lf 9372026953419035902006) (lf 1548349) (lf 1548349)) (node (lf 65426915254355) (lf 891820489163980868) (lf 65426915254355) (lf 65426915254355)) (node (lf 135805995245751) (lf 1098956382188814350) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581619609742) (lf 6715398554930970476572) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1663171) (lf 9372026969911710318676) (lf 1663171) (lf 1663171)) (node (lf 138003676356811) (lf 1157562559563251828) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 7231871355800711905300) (lf 2089087) (lf 2089087))) (node (node (lf 105015105872015) (lf 8043600158137004769310) (lf 105015105872015) (lf 105015105872015)) (node (lf 129207314768011) (lf 1157540562351046668) (lf 129207314768011) (lf 129207314768011)) (node (lf 1777873) (lf 909824986230177800) (lf 1777873) (lf 1777873)) (node (lf 3522871) (lf 1107993268392067098) (lf 3522871) (lf 3522871)))) (node (node (node (lf 25840603766799) (lf 5829855753602429288464) (lf 8781541989675883348018) (lf 25840603766799)) (node (lf 12282388647) (lf 9371765740242601426990) (lf 12282388647) (lf 12282388647)) (node (lf 49483795300435) (lf 141303216979994) (lf 49483795300435) (lf 49483795300435)) (node (lf 16443662547) (lf 7748434228663000907788) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429708435) (lf 7600761203478323494936) (lf 9224416987425234813010) (lf 14429708435)) (node (lf 16980091061) (lf 8855364999165921312826) (lf 16980091061) (lf 16980091061)) (node (lf 14430134471) (lf 945864778902454305) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955257345633878072) (lf 7748434229762512535566) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 5839069255) (lf 9372081032898448162936) (lf 5839069255) (lf 5839069255)) (node (lf 14832853205) (lf 1125976880843948040) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099197104318) (lf 9224173758960495902740) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7583703081) (lf 9150485867354883948574) (lf 7583703081) (lf 7583703081)) (node (lf 114912724082829) (lf 801729253887852558) (lf 114912724082829) (lf 114912724082829)) (node (lf 65978214719528) (lf 945864778902454280) (lf 65978214719528) (lf 65978214719528)) (node (lf 3457359) (lf 1071972167417741338) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 122889) (lf 3457393) (lf 9224173768856100552742) (lf 122889)) (node (lf 102816485367955) (lf 7379517376979811090472) (lf 102816485367955) (lf 102816485367955)) (node (lf 61028197523471) (lf 1157522970701611028) (lf 61028197523471) (lf 61028197523471)) (node (lf 8322416716) (lf 1099009158747635720) (lf 8322416716) (lf 8322416716))) (node (node (lf 26939175854089) (lf 6862900443329807499280) (lf 8781541999571487998020) (lf 26939175854089)) (node (lf 12416622761) (lf 9298140893534214635566) (lf 12416622761) (lf 12416622761)) (node (lf 64327135158341) (lf 1157540564095877158) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 9224281840953506480140) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31887850700827) (lf 9372080980121890029592) (lf 31887850700827) (lf 31887850700827)) (node (lf 17114325175) (lf 9298077857433082495048) (lf 17114325175) (lf 17114325175)) (node (lf 14564368585) (lf 1157560357721391178) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140443) (lf 7748542316153569624078) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 15637815465) (lf 9372062967922403770396) (lf 15637815465) (lf 15637815465)) (node (lf 99135754527527676485861384) (lf 141300398063624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523603999) (lf 945837291111350280) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 9003083046053221351444) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624254603) (lf 3506557) (lf 8560199068592405823526) (lf 13624254603)) (node (lf 12685058227) (lf 9372062974519473537064) (lf 12685058227) (lf 12685058227)) (node (lf 122609439662223) (lf 1157560354097512468) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735759) (lf 7748299120674179547148) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161436819) (lf 9297933711458680799248) (lf 7748542346939895201862) (lf 14161436819)) (node (lf 8254873651) (lf 9372080995515052818484) (lf 8254873651) (lf 8254873651)) (node (lf 119311307415701) (lf 1157533967831318578) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975031351) (lf 8559955861018387841038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282853224588) (lf 9371657643955939688476) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 9372062994310682837068) (lf 1548465) (lf 1548465)) (node (lf 67626072694859) (lf 1126027460996972648) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615733) (lf 9224480000436622770190) (lf 8389615733) (lf 8389615733))) (node (node (lf 3288719399) (lf 9150368773764572102686) (lf 3288719399) (lf 3288719399)) (node (lf 49483258363979) (lf 141304022384648) (lf 49483258363979) (lf 49483258363979)) (node (lf 1056857) (lf 801731996492808200) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 945853783786012698) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112711552835723) (lf 927848736225869854) (lf 9224471006431507546150) (lf 112711552835723)) (node (lf 65425170161703) (lf 9371864818334892130348) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448525) (lf 141300532297754) (lf 14027448525) (lf 14027448525)) (node (lf 7584161873) (lf 7231871351402665394188) (lf 7584161873) (lf 7584161873))) (node (node (lf 810733705035423890) (lf 8855364976076177129488) (lf 9076870049835984470086) (lf 810733705035423890)) (node (lf 8389107771) (lf 7527172404258653405242) (lf 8389107771) (lf 8389107771)) (node (lf 12617996333166656897094) (lf 945863679390810145) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1117028513516011702) (lf 7231871352502177021966) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 270361) (lf 6862999529118679597084) (lf 270361) (lf 270361)) (node (lf 46184589230149) (lf 9150666042126304673878) (lf 46184589230149) (lf 46184589230149)) (node (lf 1126021967399051474) (lf 666609712007053320) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 69826975227999) (lf 8781397857995132813332) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 855780697969049742) (lf 7379535385880762466334) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8634058123378647646346) (lf 1098966829160628236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1712289) (lf 1098976173398310920) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 1044943972181000218) (lf 3375425) (lf 3375425)))) (node (node (node (lf 43433863667727) (lf 6346382602065745772560) (lf 7748542335944778924082) (lf 43433863667727)) (node (lf 135802505322663) (lf 9297996778346138517550) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410953392339) (lf 135250735710234) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 9076599801972504543244) (lf 16577880243) (lf 16577880243))) (node (node (lf 117658348617874) (lf 6862900447727854010392) (lf 117658348617874) (lf 117658348617874)) (node (lf 9298010295745849426076) (lf 8043744288718243676218) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16577650887) (lf 1044943976006484038) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360920) (lf 9076599803072016171022) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 100617059377319) (lf 7527172387765978988572) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583378350274) (lf 141300800765985) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832804045) (lf 801718802353078280) (lf 14832804045) (lf 14832804045)) (node (lf 1056893) (lf 9002893894868871446548) (lf 1056893) (lf 1056893))) (node (node (lf 11879702673) (lf 9371864810638310735902) (lf 11879702673) (lf 11879702673)) (node (lf 114912724033677) (lf 1157536164438687758) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803241) (lf 1107994367903711240) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424597) (lf 1071984262045827098) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 581647) (lf 3375481) (lf 8560172046994641551398) (lf 581647)) (node (lf 1089971177462849682) (lf 8043618178033072422952) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912858300615) (lf 891794094777704468) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 1126035154961088520) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072136) (lf 8855148803294062952464) (lf 7748542345840383574084) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 9372026949020989390894) (lf 16711622825) (lf 16711622825)) (node (lf 64327135043605) (lf 1071947979437228070) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 9224317869750525509644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944730714125) (lf 6641539521041959993372) (lf 15944730714125) (lf 15944730714125)) (node (lf 516157) (lf 9150548940839411433544) (lf 516157) (lf 516157)) (node (lf 14564270233) (lf 1071972167417741345) (lf 14564270233) (lf 14564270233)) (node (lf 140204578857147) (lf 9224281842053018107918) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 3892690988) (lf 6862963501421172195358) (lf 3892690988) (lf 3892690988)) (node (lf 128107132035271) (lf 115459526115336) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587355) (lf 1125981278890524680) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 882796790993436698) (lf 3408153) (lf 3408153)))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 9224281855247157641254) (lf 24740957921293)) (node (lf 134702322573461) (lf 9297942734051098345516) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125297806) (lf 91270269943834) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 9224038646573628030988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 9371765723749927010320) (lf 9076707920249398837318) (lf 46732801155093)) (node (lf 138001394393267) (lf 9150485880549023481910) (lf 138001394393267) (lf 138001394393267)) (node (lf 134704470204565) (lf 1157540564901183538) (lf 134704470204565) (lf 134704470204565)) (node (lf 65978684325942) (lf 9224038647673139658766) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 52228882915343) (lf 8043537106642709839900) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 9298140911126400680014) (lf 1515681) (lf 1515681)) (node (lf 104576584825608357357961290) (lf 1099009159620100206) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389566557) (lf 891794094777647124) (lf 8389566557) (lf 8389566557))) (node (node (lf 3154436111) (lf 7527082316872943042590) (lf 3154436111) (lf 3154436111)) (node (lf 120410416455883) (lf 88520081489932) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827033) (lf 945847186716147720) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 1107983372787269658) (lf 3457321) (lf 3457321)))) (node (node (node (lf 774704907479523466) (lf 1144021519950659638) (lf 8560172053591711318066) (lf 774704907479523466)) (node (lf 101717107957927) (lf 9298140892434703007788) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 115459526115354) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074417) (lf 8560036924712169029644) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087519273109) (lf 8855419019271705673744) (lf 9224480031222948347974) (lf 954862087519273109)) (node (lf 8389107757) (lf 9298059835337991585850) (lf 8389107757) (lf 8389107757)) (node (lf 14564384979) (lf 1157552660737228868) (lf 14564384979) (lf 14564384979)) (node (lf 66528440393833) (lf 8560036925811680657422) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319065) (lf 6863008536317934354460) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 9298239996915272777818) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369947) (lf 882782497342062600) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186097745982) (lf 7231925398996240449556) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8781505959783715618958) (lf 7896044219945569435678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5167996997) (lf 1157506477624295438) (lf 5167996997) (lf 5167996997)) (node (lf 1990851) (lf 909834881834975240) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 1126008766681628698) (lf 3506497) (lf 3506497)))) (node (node (node (lf 113810124955787) (lf 7379400270195359711248) (lf 9224281861844227407922) (lf 113810124955787)) (node (lf 3825655849) (lf 9150485876150976970798) (lf 3825655849) (lf 3825655849)) (node (lf 133605361377491) (lf 801732003941990438) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 7748515293456293724172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 8855148807692109463576) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 9150566947541339553850) (lf 8523341883) (lf 8523341883)) (node (lf 8120901719) (lf 1157555959406379078) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 8560172033800502018062) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12215238823) (lf 8855355975473992138780) (lf 12215238823) (lf 12215238823)) (node (lf 1646665) (lf 137449759055994) (lf 1646665) (lf 1646665)) (node (lf 14832738461) (lf 945833992576417800) (lf 14832738461) (lf 14832738461)) (node (lf 2105597) (lf 7748524305053594992660) (lf 2105597) (lf 2105597))) (node (node (lf 16174686381) (lf 9298086841542593069086) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989769868) (lf 1071945231530573838) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136355549880488) (lf 1071967769371164680) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391835) (lf 1108016358136594458) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 4899086345) (lf 3473785) (lf 7453376409769309945894) (lf 4899086345)) (node (lf 31339638579221) (lf 7896107275837910876200) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858267791) (lf 1157536164841340948) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 7748272099076415275020) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850316) (lf 6641602564839673528336) (lf 9224281871739832057924) (lf 7674638256168252850316)) (node (lf 4094124059) (lf 7822257255745224917044) (lf 4094124059) (lf 4094124059)) (node (lf 134704738771155) (lf 1157560355305472038) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982863540) (lf 9076897039547911536652) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 85835946946058649289785356) (lf 7526983236581629083676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 466993) (lf 9372081006510169096264) (lf 466993) (lf 466993)) (node (lf 51133398278171) (lf 1098993768604794962) (lf 51133398278171) (lf 51133398278171)) (node (lf 138004481663163) (lf 9076743918260092289038) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 130849265950728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14967038111) (lf 108856348983304) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 1044926379994693658) (lf 3522841) (lf 3522841)))) (node (node (node (lf 24191134990349) (lf 3539327) (lf 9076743931454231822374) (lf 24191134990349)) (node (lf 16443220149) (lf 8043618180232095678508) (lf 16443220149) (lf 16443220149)) (node (lf 7583965263) (lf 141299189956634) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374702) (lf 891789696731136012) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46182978256917) (lf 9297996761853464100880) (lf 9002956972751445442630) (lf 46182978256917)) (node (lf 1126004373065261234) (lf 9150512902146787754038) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9002984002601856041108) (lf 1157559256599134258) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204444672183) (lf 891790796242763790) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798350) (lf 7527046286976412385308) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9372026966613175435342) (lf 2105505) (lf 2105505)) (node (lf 138003542139091) (lf 1157562559160598638) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 1071938082556821524) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 61026049777679) (lf 8855247890182446678046) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410282221707) (lf 1157522970164740108) (lf 120410282221707) (lf 120410282221707)) (node (lf 1810649) (lf 1107976775717404680) (lf 1810649) (lf 1810649)) (node (lf 3391797) (lf 945863679390810138) (lf 3391797) (lf 3391797)))) (node (node (node (lf 918828892453732493) (lf 1080977173353726030) (lf 9224254840246463135794) (lf 918828892453732493)) (node (lf 16577405111) (lf 9372080991117006307372) (lf 16577405111) (lf 16577405111)) (node (lf 14027399313) (lf 127552006717466) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731607728) (lf 9224119711366920847372) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12282224793) (lf 9372080975723843518480) (lf 9224317903835385970762) (lf 12282224793)) (node (lf 12685107357) (lf 9150503897146556252218) (lf 12685107357) (lf 12685107357)) (node (lf 122609976631495) (lf 1157559257807093828) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440295481) (lf 9224119712466432475150) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12081004712) (lf 7600896313666168111132) (lf 12081004712) (lf 12081004712)) (node (lf 116561924366530) (lf 9372081016405773746266) (lf 116561924366530) (lf 116561924366530)) (node (lf 6241820701) (lf 1044912086343319560) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889919) (lf 8560090972305744085012) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3288719377) (lf 9297996769550045495326) (lf 3288719377) (lf 3288719377)) (node (lf 5436448837) (lf 141296773840910) (lf 5436448837) (lf 5436448837)) (node (lf 66528037642281) (lf 1098986069003108360) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457353) (lf 1098989367538040858) (lf 3457353) (lf 3457353)))) (node (node (node (lf 927828394321764490) (lf 7895909104260166680592) (lf 9224317890641246437426) (lf 927828394321764490)) (node (lf 8120639541) (lf 9298077843139431333934) (lf 8120639541) (lf 8120639541)) (node (lf 8929188018558074372242) (lf 1157532867514368038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 7748524300655548481548) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107194376) (lf 6862999526919656341528) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 9298239979323086733370) (lf 8523341871) (lf 8523341871)) (node (lf 5973385241) (lf 1126008769299300422) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 9224254820455253835790) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57728185999369) (lf 8043735265026314502172) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 141296773742600) (lf 57729796874311) (lf 57729796874311)) (node (lf 6376087631) (lf 1107963581577674760) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 9076689878363098628116) (lf 3449251) (lf 3449251))) (node (node (lf 1466419) (lf 9150566932148176764958) (lf 1466419) (lf 1466419)) (node (lf 61028331806795) (lf 1107974028549603342) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846282987) (lf 1044950569250865160) (lf 16846282987) (lf 16846282987)) (node (lf 3375457) (lf 7231925408891845099558) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1597579) (lf 3514795) (lf 8781451911086266007590) (lf 1597579)) (node (lf 102816619602099) (lf 9372026940224896368670) (lf 102816619602099) (lf 102816619602099)) (node (lf 61029271330891) (lf 88520618360852) (lf 61029271330891) (lf 61029271330891)) (node (lf 8389533741) (lf 1071984262045827080) (lf 8389533741) (lf 8389533741))) (node (node (lf 9346855575561) (lf 6346391609265000529936) (lf 7453376426261984362564) (lf 9346855575561)) (node (lf 12416639145) (lf 9371873826633658515502) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610195) (lf 909818392851595302) (lf 64327403610195) (lf 64327403610195)) (node (lf 68177573347380) (lf 9224263826554996965388) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 50029859676187) (lf 9371864807339775852568) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 7822338331533634011208) (lf 17114325179) (lf 17114325179)) (node (lf 14564384969) (lf 1157552661139882058) (lf 14564384969) (lf 14564384969)) (node (lf 69277487677498) (lf 9002902898769591320590) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 12416524455) (lf 9298140883638609985564) (lf 12416524455) (lf 12416524455)) (node (lf 57730333745161) (lf 141298384551944) (lf 57730333745161) (lf 57730333745161)) (node (lf 6376054815) (lf 882786895388639240) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 8560235087493820203028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 9076689888258703278118) (lf 40134926082057)) (node (lf 12416622771) (lf 9298140890235679752232) (lf 12416622771) (lf 12416622771)) (node (lf 122609439694991) (lf 1157555956050935828) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735787) (lf 6124985642184786214924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 7822194185559232315408) (lf 8781695121958818873412) (lf 14161191059)) (node (lf 8254906427) (lf 8855364995867386429492) (lf 8254906427) (lf 8254906427)) (node (lf 117112149942421) (lf 882803392157089842) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511255) (lf 7231790287708884205582) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 121508719730837) (lf 8855148809891132719132) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564833) (lf 9298140910026889052236) (lf 1564833) (lf 1564833)) (node (lf 52232909905947) (lf 1157555961688080488) (lf 52232909905947) (lf 52232909905947)) (node (lf 9298289549712696230074) (lf 9224443971639603740686) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12684992653) (lf 7600842271570151194654) (lf 12684992653) (lf 12684992653)) (node (lf 1044953874766045380) (lf 135250735710216) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 778321) (lf 134148203429896) (lf 778321) (lf 778321)) (node (lf 3490077) (lf 882803388063301658) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112709673787531) (lf 981891931620196380) (lf 9003083055948826001446) (lf 112709673787531)) (node (lf 65424767508519) (lf 8855355984270085161004) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 108856349040666) (lf 7583965257) (lf 7583965257)) (node (lf 7584211049) (lf 1098955282677186572) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108525703317) (lf 8043699229632225706000) (lf 9076843028238220197958) (lf 117108525703317)) (node (lf 4094124085) (lf 9298276005921082507318) (lf 4094124085) (lf 4094124085)) (node (lf 52232641470535) (lf 891820487016497220) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310192311) (lf 1107963581577773070) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1318945) (lf 6862972507520915324956) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 9372081013107238862932) (lf 1728707) (lf 1728707)) (node (lf 138003407855819) (lf 1126035157578367094) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243729007) (lf 7305658332095684329492) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 131404458746023) (lf 8855256897381701435422) (lf 131404458746023) (lf 131404458746023)) (node (lf 8634058124478226456770) (lf 1157552656979132428) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105561) (lf 945853783786012680) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 1126007667169984538) (lf 3359035) (lf 3359035)))) (node (node (node (lf 43432789811215) (lf 6346364587667236257808) (lf 9002902918560800620594) (lf 43432789811215)) (node (lf 135801968418983) (lf 7600896323561772761134) (lf 135801968418983) (lf 135801968418983)) (node (lf 5772050515) (lf 134148203487258) (lf 5772050515) (lf 5772050515)) (node (lf 16443662515) (lf 8560090967907697573900) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905043) (lf 8043483061248158040088) (lf 9003083080138081812562) (lf 14429905043)) (node (lf 12684992669) (lf 9298086856935755857978) (lf 12684992669) (lf 12684992669)) (node (lf 16577650899) (lf 945864784204152902) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554793) (lf 8560090969007209201678) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839118407) (lf 88520216551438) (lf 5839118407) (lf 5839118407)) (node (lf 14832853197) (lf 666610811518697480) (lf 14832853197) (lf 14832853197)) (node (lf 9445881518900173848766) (lf 7305793440084505690132) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7583703057) (lf 8043699237328807100446) (lf 7583703057) (lf 7583703057)) (node (lf 121509793849541) (lf 1157522970298957838) (lf 121509793849541) (lf 121509793849541)) (node (lf 61579698176040) (lf 1044943972181000200) (lf 61579698176040) (lf 61579698176040)) (node (lf 3490127) (lf 1098993765584617498) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 319497) (lf 3482023) (lf 7305793449980110340134) (lf 319497)) (node (lf 133602810945683) (lf 8855256902879259574312) (lf 133602810945683) (lf 133602810945683)) (node (lf 100948774286038799349235726) (lf 882786895388745748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8322416684) (lf 1126030756914511880) (lf 8322416684) (lf 8322416684))) (node (node (lf 44531361898505) (lf 7379409277394614468624) (lf 9002902928456405270596) (lf 44531361898505)) (node (lf 12416622745) (lf 9371927869829187059758) (lf 12416622745) (lf 12416622745)) (node (lf 46734814781461) (lf 1157552658723962918) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 8560235083095773691916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 49481915793435) (lf 6198817663272125448220) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819226783) (lf 8855365006862502707272) (lf 12819226783) (lf 12819226783)) (node (lf 16711885013) (lf 1157562556744679498) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163835) (lf 8560199055398266290190) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 15637881001) (lf 9372080982320913285148) (lf 15637881001) (lf 15637881001)) (node (lf 114912455614661) (lf 108862456250376) (lf 114912455614661) (lf 114912455614661)) (node (lf 4649007398023202455582) (lf 1044916484389896200) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 3490065) (lf 9076870022348193775636) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624270987) (lf 3539325) (lf 8781559997477323096102) (lf 13624270987)) (node (lf 103915996995733) (lf 9372080988917983051816) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405532684431) (lf 1125988427461771284) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 8559955859918876213260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 9371720687753653223440) (lf 8560199086184591867974) (lf 1220629)) (node (lf 67623924949019) (lf 8043618185729653817398) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704738771093) (lf 1157536166854606898) (lf 134704738771093) (lf 134704738771093)) (node (lf 69277286588502) (lf 8781316789903305113614) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 8117414157133615890572) (lf 6346436651858344083484) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548449) (lf 9372081008709192351820) (lf 1548449) (lf 1548449)) (node (lf 50033349713947) (lf 1157562558757945448) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084797) (lf 747678904554307604) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3288719375) (lf 9297942726354516951070) (lf 3288719375) (lf 3288719375)) (node (lf 5235114059) (lf 1157503178955145228) (lf 5235114059) (lf 5235114059)) (node (lf 729121) (lf 882796790993436680) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 1044932977064558618) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95118293082253) (lf 981891931754414110) (lf 7305793456577180106802) (lf 95118293082253)) (node (lf 11437260579666835947558) (lf 8855364991469339918380) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14027448521) (lf 111061479538714) (lf 14027448521) (lf 14027448521)) (node (lf 7584161841) (lf 7305658327697637818380) (lf 7584161841) (lf 7584161841))) (node (node (lf 954848893111279762) (lf 9298086833846011674640) (lf 9224444002425929318470) (lf 954848893111279762)) (node (lf 4094074909) (lf 7600959380553625829434) (lf 4094074909) (lf 4094074909)) (node (lf 12618104422856315822150) (lf 945863682545041476) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144050661371592886) (lf 7305658328797149446158) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270353) (lf 7822230220953321111580) (lf 270353) (lf 270353)) (node (lf 5100863557) (lf 9298239994716249522262) (lf 5100863557) (lf 5100863557)) (node (lf 1126021967399051466) (lf 76967558873096) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69826975227967) (lf 9002758786880050085908) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1071961176731410598) (lf 7527109338470707314718) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8634058124478159274122) (lf 1157560353560641548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9445732885817342951584) (lf 1107983372787269640) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 1071965570347876378) (lf 3408193) (lf 3408193)))) (node (node (node (lf 96217938927759) (lf 6641530507245635469328) (lf 8560199075189475590194) (lf 96217938927759)) (node (lf 16577454263) (lf 9371783754641110941742) (lf 16577454263) (lf 16577454263)) (node (lf 118211795902611) (lf 141303753916442) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 9224173754562449391628) (lf 16846315731) (lf 16846315731))) (node (node (lf 117659959230610) (lf 7600770210677578252312) (lf 117659959230610) (lf 117659959230610)) (node (lf 4228341815) (lf 9298122885732774887482) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061571270) (lf 1157552660871446598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 7305793436785970806798) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 100067236446375) (lf 8043681221830785957916) (lf 100067236446375) (lf 100067236446375)) (node (lf 113263121064130) (lf 141302814277665) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980353237) (lf 882783596853706760) (lf 16980353237) (lf 16980353237)) (node (lf 1056889) (lf 9076680871163843870740) (lf 1056889) (lf 1056889))) (node (node (lf 16174686383) (lf 8043708244528061857822) (lf 16174686383) (lf 16174686383)) (node (lf 121509793800333) (lf 945844441963970574) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 1126008766681628680) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359063) (lf 1099005860212703258) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 581671) (lf 3408249) (lf 8781532975879558823974) (lf 581671)) (node (lf 1089973376486105234) (lf 9297996775047603634216) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 131405666967755) (lf 891801246838079508) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 6124958620587021942796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849055752) (lf 9150296708473952649232) (lf 8560199085085080240196) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 9372062977818008420398) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400632852) (lf 1157555957258895398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641074869) (lf 8781695091172493295628) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537051025429) (lf 6715326497336932417564) (lf 33537051025429) (lf 33537051025429)) (node (lf 516153) (lf 9298239987019668127816) (lf 516153) (lf 516153)) (node (lf 16711884953) (lf 1071972170840522834) (lf 16711884953) (lf 16711884953)) (node (lf 140204578791643) (lf 8560235084195285319694) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 376876) (lf 7527046288075924013086) (lf 376876) (lf 376876)) (node (lf 128107668906183) (lf 141301337702408) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967070879) (lf 91262015455240) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 891803990382395418) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42333143965709) (lf 3441023) (lf 8560235097389424853030) (lf 42333143965709)) (node (lf 12416622741) (lf 9371729710346070769708) (lf 12416622741) (lf 12416622741)) (node (lf 8781650092566125265038) (lf 91268122460186) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 747674506507796492) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46732801187861) (lf 7527109330774125920272) (lf 9224281872839343685702) (lf 46732801187861)) (node (lf 138001528610995) (lf 9371846809433940754486) (lf 138001528610995) (lf 138001528610995)) (node (lf 9003002018649834406084) (lf 1157552659529269298) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69277219209270) (lf 747675606019424270) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 52231030431771) (lf 6715389547731715719196) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 9371927887421373104206) (lf 2105529) (lf 2105529)) (node (lf 104576584825608357357961242) (lf 1157559260625666158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566525) (lf 909808493555564564) (lf 8389566525) (lf 8389566525))) (node (node (lf 7449468967) (lf 7600869293167915466782) (lf 7449468967) (lf 7449468967)) (node (lf 129206509478091) (lf 141296639623180) (lf 129206509478091) (lf 129206509478091)) (node (lf 1827025) (lf 1044926379994693640) (lf 1827025) (lf 1827025)) (node (lf 3506473) (lf 1125997771565187098) (lf 3506473) (lf 3506473)))) (node (node (node (lf 918820095555379338) (lf 981891933633462330) (lf 8781532982476628590642) (lf 918820095555379338)) (node (lf 12416639155) (lf 9371927868729675431980) (lf 12416639155) (lf 12416639155)) (node (lf 16174948557) (lf 141301337702426) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 8781397853597086302220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671562899) (lf 9298140877041540218896) (lf 8560235117180634153034) (lf 10671562899)) (node (lf 8389107741) (lf 9371846811632964010042) (lf 8389107741) (lf 8389107741)) (node (lf 135804250415303) (lf 1071964474259128388) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393817) (lf 8781397854696597929998) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319057) (lf 9371765730346996776988) (lf 1319057) (lf 1319057)) (node (lf 954875284611965122) (lf 9372026973210245202010) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241869853) (lf 891789696731021320) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711701987074490430) (lf 7305712375291212873748) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1071961176664227982) (lf 8043618172535514284062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 42336231399437) (lf 78067540377614) (lf 42336231399437) (lf 42336231399437)) (node (lf 16242262210) (lf 945863679390810120) (lf 16242262210) (lf 16242262210)) (node (lf 3522881) (lf 945866977925742618) (lf 3522881) (lf 3522881)))) (node (node (node (lf 113811198697611) (lf 7526974222785304559632) (lf 8560235103986494619698) (lf 113811198697611)) (node (lf 3825655833) (lf 9371846805035894243374) (lf 3825655833) (lf 3825655833)) (node (lf 133605361344659) (lf 1157522971909570598) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 8781532961585907662860) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846101) (lf 9150296712871999160344) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309023) (lf 9298140900131284402234) (lf 4228309023) (lf 4228309023)) (node (lf 5973401625) (lf 1098987171535028294) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 8781532962685419290638) (lf 2056315) (lf 2056315))) (node (node (lf 1384489) (lf 9298077833243826683932) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 88520081375240) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980353181) (lf 1044913185854963720) (lf 16980353181) (lf 16980353181)) (node (lf 2105593) (lf 8560181044298291658772) (lf 2105593) (lf 2105593))) (node (node (lf 11879653521) (lf 8043735266125826129950) (lf 11879653521) (lf 11879653521)) (node (lf 990906280989720716) (lf 1157555955648282638) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131957033337000) (lf 1098989367538040840) (lf 131957033337000) (lf 131957033337000)) (node (lf 3473755) (lf 1126030756914511898) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 4899151881) (lf 3506553) (lf 7748524314949199642662) (lf 4899151881)) (node (lf 64325255864371) (lf 9371846801737359360040) (lf 64325255864371) (lf 64325255864371)) (node (lf 122609439695047) (lf 945837291111456788) (lf 122609439695047) (lf 122609439695047)) (node (lf 69276749652046) (lf 8559928838321111941132) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 936845490254913678) (lf 6715389541134645952528) (lf 8560235113882099269700) (lf 936845490254913678)) (node (lf 67624059232283) (lf 8043618184630142189620) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311307530389) (lf 1125991177113255974) (lf 119311307530389) (lf 119311307530389)) (node (lf 1117027414004367540) (lf 9224470992137856385036) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 85837127663781805736280084) (lf 7600770212876601507868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 8855365009061525962828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 51133398212635) (lf 1157559258746617938) (lf 51133398212635) (lf 51133398212635)) (node (lf 9372081034555501134042) (lf 9224317870850037137422) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 401453) (lf 9371720695450234617886) (lf 401453) (lf 401453)) (node (lf 972891882211819716) (lf 130852689133576) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114587343) (lf 111055640674312) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 1071947978161569818) (lf 3375389) (lf 3375389)))) (node (node (node (lf 41783321034765) (lf 878288798419763216) (lf 9224317884044176670758) (lf 41783321034765)) (node (lf 16443154581) (lf 9297996777246626889772) (lf 16443154581) (lf 16443154581)) (node (lf 5436465169) (lf 107756703195162) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913600174) (lf 909804095509053452) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 86321931657363) (lf 9371783738148436525072) (lf 9076743949046417866822) (lf 86321931657363)) (node (lf 137451705696443) (lf 9371900852629469298742) (lf 137451705696443) (lf 137451705696443)) (node (lf 9003002017000365523092) (lf 1157560356110778418) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775308983) (lf 945833992576516110) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960982613844549646) (lf 8043555121041219354652) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 9372062995410194464846) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003542139083) (lf 1108019659557224564) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 1107966880112656404) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 91277957943850287122137102) (lf 9150395795362336374814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 129206375243915) (lf 882794047046451212) (lf 129206375243915) (lf 129206375243915)) (node (lf 1810641) (lf 1125991174495322120) (lf 1810641) (lf 1810641)) (node (lf 3424565) (lf 1044942872669356058) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171471) (lf 1144046259834699888) (lf 7453376416366379712562) (lf 1171471)) (node (lf 105015642841255) (lf 7896026214343152943150) (lf 105015642841255) (lf 105015642841255)) (node (lf 16174948497) (lf 141302814277658) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 7231925394598193938444) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14429708441) (lf 5829873772398985314328) (lf 9224471026222716846154) (lf 14429708441)) (node (lf 16980091067) (lf 9298077849736501100602) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068499) (lf 1157560357318737988) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528306077785) (lf 7231925395697705566222) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1409192) (lf 7822257242551085383708) (lf 1409192) (lf 1409192)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 8389369933) (lf 1071933684510195720) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824415) (lf 8781451901190661357588) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7583703087) (lf 9371783745845017919518) (lf 7583703087) (lf 7583703087)) (node (lf 5167947789) (lf 747675606019481614) (lf 5167947789) (lf 5167947789)) (node (lf 62129453998121) (lf 1107993268392067080) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539273) (lf 1107996566926999578) (lf 3539273) (lf 3539273)))) (node (node (node (lf 927837190414786698) (lf 8043483056850111528976) (lf 8781695112063214223410) (lf 927837190414786698)) (node (lf 3825541145) (lf 9371864819434403758126) (lf 3825541145) (lf 3825541145)) (node (lf 8929206032956583854226) (lf 891803996489564198) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329169461) (lf 8560181039900245147660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416393365) (lf 8043591147639215128600) (lf 12416393365) (lf 12416393365)) (node (lf 8523341855) (lf 9372026955618059157562) (lf 8523341855) (lf 8523341855)) (node (lf 8120901705) (lf 1157562556476244038) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 7453376396575170412558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10920724719606218145800) (lf 9298113862040845713436) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 57729259986953) (lf 88520618311688) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604059) (lf 1125977980355592200) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 9224263830953043476500) (lf 3482023) (lf 3482023))) (node (node (lf 31889461510195) (lf 9298140884738121613342) (lf 31889461510195) (lf 31889461510195)) (node (lf 44535523139599) (lf 1157560353694859278) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 1071972167417741320) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 7305712385186817523750) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1597587) (lf 3539297) (lf 9002812839971183280166) (lf 1597587)) (node (lf 100617462112403) (lf 9298275992726942973982) (lf 100617462112403) (lf 100617462112403)) (node (lf 52232104534031) (lf 1157516373631746068) (lf 52232104534031) (lf 52232104534031)) (node (lf 7583932461) (lf 1108013059601661960) (lf 7583932461) (lf 7583932461))) (node (node (lf 26939175854093) (lf 6420178585559972954128) (lf 7748524331441874059332) (lf 26939175854093)) (node (lf 12416639129) (lf 9150548926545760272430) (lf 12416639129) (lf 12416639129)) (node (lf 51132995625029) (lf 1157536166049300518) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320661) (lf 7748542315054057996300) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 50031738724379) (lf 9298086838244058185752) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 8855355999663247949896) (lf 12819292335) (lf 12819292335)) (node (lf 16711885015) (lf 1157555959674814538) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140467) (lf 9076689875064563744782) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 15637749927) (lf 9371927859933582409756) (lf 15637749927) (lf 15637749927)) (node (lf 99135164195684672269221896) (lf 97867339808776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523604047) (lf 891794094777597960) (lf 8523604047) (lf 8523604047)) (node (lf 3408145) (lf 8781695095570539806740) (lf 3408145) (lf 3408145)))) (node (node (node (lf 324281165013975049) (lf 3441021) (lf 9224263840848648126502) (lf 324281165013975049)) (node (lf 101716973740181) (lf 9371927866530652176424) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405532717199) (lf 1157559254585868308) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 6567707499954620760076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1466515) (lf 8043555114444149587984) (lf 9003083072441500418116) (lf 1466515)) (node (lf 67624193450011) (lf 8855419039062914973748) (lf 67624193450011) (lf 67624193450011)) (node (lf 134704470319253) (lf 1157532868319674418) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827109511223) (lf 7305577264003856629774) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 990879889489035404) (lf 9150296715071022415900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 2105535) (lf 9372026965513663807564) (lf 2105535) (lf 2105535)) (node (lf 52232909840411) (lf 1157559260223012968) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372076526007534436538) (lf 9076897040647423164430) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 103365905588364) (lf 8043564129339985739806) (lf 103365905588364) (lf 103365905588364)) (node (lf 1663051) (lf 141303753916424) (lf 1663051) (lf 1663051)) (node (lf 778273) (lf 135247849275400) (lf 778273) (lf 778273)) (node (lf 3522845) (lf 891810587452260378) (lf 3522845) (lf 3522845)))) (node (node (node (lf 95118293049483) (lf 878297595452440606) (lf 9076870032243798425638) (lf 95118293049483)) (node (lf 65425170161715) (lf 9150503889449974857772) (lf 65425170161715) (lf 65425170161715)) (node (lf 5436416017) (lf 108862456250394) (lf 5436416017) (lf 5436416017)) (node (lf 7584211025) (lf 1125976880844062732) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136316053) (lf 9371864802941729341456) (lf 9224416980828165046342) (lf 117110136316053)) (node (lf 4094124077) (lf 9372062982216054931510) (lf 4094124077) (lf 4094124077)) (node (lf 65427317907539) (lf 1157533969039278148) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144050661371822294) (lf 1125977980355690510) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270367) (lf 8043564128240474112028) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 9298140915524447191126) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675210) (lf 1157562559697469558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243663455) (lf 7453232284685629177876) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 131403384938639) (lf 9297978755151535980574) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043708269824413548682) (lf 1071945231396356108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1777825) (lf 1044932977064558600) (lf 1777825) (lf 1777825)) (node (lf 3391803) (lf 909835981346619418) (lf 3391803) (lf 3391803)))) (node (node (node (lf 43433863553039) (lf 9297843639466133225488) (lf 9076689894855773044786) (lf 43433863553039)) (node (lf 16577388723) (lf 8043618181331607306286) (lf 16577388723) (lf 16577388723)) (node (lf 6040485971) (lf 134151224066074) (lf 6040485971) (lf 6040485971)) (node (lf 16846348531) (lf 8781451896792614846476) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429905055) (lf 6420178589958019465240) (lf 9224471030620763357266) (lf 14429905055)) (node (lf 16980091053) (lf 9371873833230728282170) (lf 16980091053) (lf 16980091053)) (node (lf 135804653068487) (lf 945864782056669254) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554745) (lf 8781451897892126474254) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691372583) (lf 9297996768450533867548) (lf 3691372583) (lf 3691372583)) (node (lf 47284235075655) (lf 88520619204628) (lf 47284235075655) (lf 47284235075655)) (node (lf 16980353243) (lf 78067070517256) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 7453367392674450538516) (lf 2105473) (lf 2105473))) (node (node (lf 11879702701) (lf 8855355976573503766558) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 891801246435426318) (lf 112713566560397) (lf 112713566560397)) (node (lf 65977744687144) (lf 1071965570347876360) (lf 65977744687144) (lf 65977744687144)) (node (lf 3539279) (lf 1108000964973576218) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 581641) (lf 3506545) (lf 7453367402570055188518) (lf 581641)) (node (lf 837769598330101906) (lf 9150404808059149271080) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 100949364644900102929465358) (lf 882794047583322132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7516815404) (lf 1108019656671526920) (lf 7516815404) (lf 7516815404))) (node (node (lf 82209907356971112272592904) (lf 7600770206279531741200) (lf 9076689904751377694788) (lf 82209907356971112272592904)) (node (lf 16711622837) (lf 9150666020136072118318) (lf 16711622837) (lf 16711622837)) (node (lf 64327135158293) (lf 1071947978161569825) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 8781596011980690964492) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 49481915809819) (lf 6346391615862070296604) (lf 49481915809819) (lf 49481915809819)) (node (lf 17114325167) (lf 9371873840927309676616) (lf 17114325167) (lf 17114325167)) (node (lf 14564368537) (lf 1044950573076250706) (lf 14564368537) (lf 14564368537)) (node (lf 139105067032763) (lf 9002920913168100835342) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1044936280432255142) (lf 6862945487022662680606) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 119310502125765) (lf 141300532297736) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070935) (lf 1098959680723648520) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 9224443974938138624020) (lf 3522833) (lf 3522833)))) (node (node (node (lf 111060205011083) (lf 3359103) (lf 9002920926362240368678) (lf 111060205011083)) (node (lf 12148170901) (lf 7600842279266732589100) (lf 12148170901) (lf 12148170901)) (node (lf 8781650092566125297862) (lf 1157562553120800788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 8781316788803793485836) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 29139004497941) (lf 7379481334988652527632) (lf 8781560015069509140550) (lf 29139004497941)) (node (lf 8254873627) (lf 9297996782744185028662) (lf 8254873627) (lf 8254873627)) (node (lf 134705007206597) (lf 945853783786012705) (lf 134705007206597) (lf 134705007206597)) (node (lf 69277286588470) (lf 9002677718788222386190) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 1302559) (lf 6862945485923151052828) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 9150548944137946316878) (lf 2105533) (lf 2105533)) (node (lf 67626072694811) (lf 1099009158747635745) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615709) (lf 801722100888059924) (lf 8389615709) (lf 8389615709))) (node (node (lf 7449485359) (lf 9371729702649489375262) (lf 7449485359) (lf 7449485359)) (node (lf 6040420427) (lf 1157506477490077708) (lf 6040420427) (lf 6040420427)) (node (lf 106390194915959185433296928) (lf 891803990382395400) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 1071954575231434778) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112711552868493) (lf 1080971123556745246) (lf 7453367409167124955186) (lf 112711552868493)) (node (lf 11437512784544570728498) (lf 9371873825534146887724) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16174948559) (lf 141300800765978) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 7453232280287582666764) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954862087250813074) (lf 9298113855443775946768) (lf 9076897071433748742214) (lf 954862087250813074)) (node (lf 8389107765) (lf 8043681238323460374586) (lf 8389107765) (lf 8389107765)) (node (lf 119311441748167) (lf 1157540566109143108) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280234678) (lf 7453232281387094294542) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319071) (lf 8043591149838238384156) (lf 1319071) (lf 1319071)) (node (lf 5637734469) (lf 9372026971011221946454) (lf 5637734469) (lf 5637734469)) (node (lf 6241869909) (lf 747674506507681800) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634747966) (lf 9076545763175022510100) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1071953480082833550) (lf 7600896314765679738910) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679437) (lf 1157562552583929868) (lf 1679437) (lf 1679437)) (node (lf 1990891) (lf 1125997771565187080) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 1098987168514752538) (lf 3440961) (lf 3440961)))) (node (node (node (lf 113811198713999) (lf 6715317483540607893520) (lf 8781560004074392862770) (lf 113811198713999)) (node (lf 16577388711) (lf 7600959373956556062766) (lf 16577388711) (lf 16577388711)) (node (lf 133605361361107) (lf 137449758998554) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 7305793435686459179020) (lf 16846315699) (lf 16846315699))) (node (node (lf 117659959279768) (lf 7822131139562495524888) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228341807) (lf 9371909862027747311674) (lf 4228341807) (lf 4228341807)) (node (lf 5973401685) (lf 1071965570347876385) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812229816) (lf 7453367389375915655182) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11678318759) (lf 7822338307344378200092) (lf 11678318759) (lf 11678318759)) (node (lf 117661167575234) (lf 141303216980001) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832803997) (lf 891790796242665480) (lf 14832803997) (lf 14832803997)) (node (lf 1056881) (lf 9224254823753788719124) (lf 1056881) (lf 1056881))) (node (node (lf 11879686313) (lf 8855364983772758523934) (lf 11879686313) (lf 11879686313)) (node (lf 990906280989769924) (lf 1157540562485264398) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835670185) (lf 945866977925742600) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408215) (lf 1126027458379579418) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1677860873) (lf 3424633) (lf 9002893904764476096550) (lf 1677860873)) (node (lf 1089973376620322962) (lf 9371783751342576058408) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 114912858300559) (lf 1157533965818052628) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 6567680478356856487948) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015053) (lf 9297870661063897497616) (lf 8781560013969997512772) (lf 97316511015053)) (node (lf 1531963) (lf 9372080992216517935150) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400518164) (lf 1098969576328445985) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664330421) (lf 9003083041655174840332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 51129237069845) (lf 6862900449926877265948) (lf 51129237069845) (lf 51129237069845)) (node (lf 516145) (lf 9372026963314640552008) (lf 516145) (lf 516145)) (node (lf 1794139) (lf 1071972168693039186) (lf 1794139) (lf 1794139)) (node (lf 140204578791611) (lf 8781596013080202592270) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 475180) (lf 8043555122140730982430) (lf 475180) (lf 475180)) (node (lf 128107132035269) (lf 127554154201096) (lf 128107132035269) (lf 128107132035269)) (node (lf 14967038159) (lf 97859890528264) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 909818389160312858) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 8781596026274342125606) (lf 42334217707533)) (node (lf 16443187381) (lf 9371765739143089799212) (lf 16443187381) (lf 16443187381)) (node (lf 5436465229) (lf 141298384551962) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 801717702841548812) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46181367611413) (lf 7600896307069098344464) (lf 8560235114981610897478) (lf 46181367611413)) (node (lf 104466222637234) (lf 9371864823832450269238) (lf 104466222637234) (lf 104466222637234)) (node (lf 8117540287063797563540) (lf 1071954575231434785) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775538391) (lf 801718802353176590) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551816850933027127310) (lf 6862963500321660567580) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1450145) (lf 9150666037728258162766) (lf 1450145) (lf 1450145)) (node (lf 104576584825608357357895706) (lf 1157560360137310318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 945837291111399444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7449600047) (lf 7822230222052832739358) (lf 7449600047) (lf 7449600047)) (node (lf 113813212455051) (lf 747674506507853836) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105567) (lf 1071947978161569800) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 891820483057057818) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828891648401546) (lf 918844288233209928) (lf 9002893911361545863218) (lf 918828891648401546)) (node (lf 135802102669491) (lf 9372026947921477763116) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432081) (lf 127550328414234) (lf 14027432081) (lf 14027432081)) (node (lf 132506789224625) (lf 9002758782482003574796) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282175635) (lf 9371927853336512643088) (lf 9002956974950468698186) (lf 12282175635)) (node (lf 12685107381) (lf 8043699252721969889338) (lf 12685107381) (lf 12685107381)) (node (lf 14564384967) (lf 1157555959272161348) (lf 14564384967) (lf 14564384967)) (node (lf 66528440393785) (lf 9002758783581515202574) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12148121769) (lf 7379535384781250838556) (lf 12148121769) (lf 12148121769)) (node (lf 112163609419970) (lf 9298276025712291807322) (lf 112163609419970) (lf 112163609419970)) (node (lf 6241820749) (lf 909804095508938760) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889967) (lf 7453286327881157722132) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1450033) (lf 8855274911780210950174) (lf 1450033) (lf 1450033)) (node (lf 6241755211) (lf 88520215707662) (lf 6241755211) (lf 6241755211)) (node (lf 1908841) (lf 1044942872669356040) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 1044946171204288538) (lf 3547567) (lf 3547567)))) (node (node (node (lf 113811198828687) (lf 7600761199080276983824) (lf 8781596032871411892274) (lf 113811198828687)) (node (lf 8120639543) (lf 7600977388355065577518) (lf 8120639543) (lf 8120639543)) (node (lf 8929206034056162730178) (lf 882796790993436705) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 9224254819355742208012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028833030774804) (lf 9297870665461944008728) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341879) (lf 9371927876426256826426) (lf 8523341879) (lf 8523341879)) (node (lf 5973385289) (lf 1157559257941311558) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 9002893891570336563214) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727112241161) (lf 9371864809538799108124) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 141296639508488) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826911) (lf 1071934784021839880) (lf 1826911) (lf 1826911)) (node (lf 2105585) (lf 8781541973183208931348) (lf 2105585) (lf 2105585))) (node (node (lf 16174686377) (lf 8043744273325080887326) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 1098966829294845966) (lf 1695823) (lf 1695823)) (node (lf 136355079848104) (lf 1107996566926999560) (lf 136355079848104) (lf 136355079848104)) (node (lf 3490139) (lf 1126034055449444378) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 22541666230281) (lf 3539321) (lf 8560181054193896308774) (lf 22541666230281)) (node (lf 64325524299827) (lf 9371864816135868874792) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532717255) (lf 945844442366623764) (lf 131405532717255) (lf 131405532717255)) (node (lf 69276749652014) (lf 8781289767206029213708) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 936845490254913676) (lf 6862963493724590800912) (lf 8781596042767016542276) (lf 936845490254913676)) (node (lf 4228341811) (lf 9297996781644673400884) (lf 4228341811) (lf 4228341811)) (node (lf 121510330785989) (lf 1157562554328760358) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041812513849524) (lf 666610811921399822) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663781805736280076) (lf 7822131141761518780444) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 9298113888429124780108) (lf 1564861) (lf 1564861)) (node (lf 67626206978075) (lf 1157560358258262098) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501134010) (lf 8781695092272004923406) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 499757) (lf 6641611579735509680158) (lf 499757) (lf 499757)) (node (lf 1044949476249747652) (lf 141303216979976) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 14966972575) (lf 115454224056328) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 1098969576328445978) (lf 3391773) (lf 3391773)))) (node (node (node (lf 41784394776589) (lf 981891930814890000) (lf 8781695105466144456742) (lf 41784394776589)) (node (lf 9002857885867424759956) (lf 9371783753541599313964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 107762944606234) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 945832893064888332) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117108257235091) (lf 7527172381168909221904) (lf 9224317901636362715206) (lf 117108257235091)) (node (lf 137451571470514) (lf 8855401025763917086774) (lf 137451571470514) (lf 137451571470514)) (node (lf 9003002018649834291348) (lf 1157562555134066738) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310421719) (lf 1044913185855062030) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095695) (lf 9297933718055750565916) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 9372081009808703979598) (lf 1614019) (lf 1614019)) (node (lf 122610245066955) (lf 1157560360539963508) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609606779068) (lf 1125981278890573844) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 97318524477583) (lf 9297969747952281223198) (lf 97318524477583) (lf 97318524477583)) (node (lf 129207314800843) (lf 1157532865769537548) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105565) (lf 882803388063301640) (lf 2105565) (lf 2105565)) (node (lf 3359031) (lf 1071964470836232218) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2080514063) (lf 1144052856904466556) (lf 7748524321546269409330) (lf 2080514063)) (node (lf 12819292339) (lf 9150404811357684154414) (lf 12819292339) (lf 12819292339)) (node (lf 1728595) (lf 130849265950746) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 7305712370893166362636) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905049) (lf 6641530511643681980440) (lf 8781695129655400267858) (lf 14429905049)) (node (lf 12685058221) (lf 9371864826031473524794) (lf 12685058221) (lf 12685058221)) (node (lf 14967038163) (lf 1157562556342026308) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955258445950812216) (lf 7305712371992677990414) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1474728) (lf 7896044218846057807900) (lf 1474728) (lf 1474728)) (node (lf 47834058006599) (lf 9372063014101892137072) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241755165) (lf 1098955282677071880) (lf 6241755165) (lf 6241755165)) (node (lf 140204578824383) (lf 9002812830075578630164) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3288702993) (lf 7600959365160463040542) (lf 3288702993) (lf 3288702993)) (node (lf 100344237589254090412032012) (lf 747686058359308302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500509225) (lf 1126007667169984520) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 1126010965704917018) (lf 3391821) (lf 3391821)))) (node (node (node (lf 927837191354318991) (lf 8855139796094808195088) (lf 9003083062545895768114) (lf 927837191354318991)) (node (lf 8120639529) (lf 8855364992568851546158) (lf 8120639529) (lf 8120639529)) (node (lf 8929206034056095482002) (lf 891803994342080550) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68177774944340) (lf 8781541968785162420236) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 14563877013) (lf 9371765728147973521432) (lf 14563877013) (lf 14563877013)) (node (lf 12819325111) (lf 9298276008120105762874) (lf 12819325111) (lf 12819325111)) (node (lf 5973286937) (lf 945866983227408458) (lf 5973286937) (lf 5973286937)) (node (lf 69277555056730) (lf 7748524301755060109326) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 89464347826477860678582280) (lf 8043744272225569259548) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120437257) (lf 141297176444936) (lf 44535120437257) (lf 44535120437257)) (node (lf 6376087583) (lf 81365605449736) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 7748542319452104507412) (lf 3514795) (lf 3514795))) (node (node (lf 3624304691) (lf 9371927861033094037534) (lf 3624304691) (lf 3624304691)) (node (lf 52232104534087) (lf 1125977980355747854) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846250187) (lf 1098993765584617480) (lf 16846250187) (lf 16846250187)) (node (lf 3440993) (lf 7453286337776762372134) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 13020315786) (lf 3375473) (lf 9076599816266155704358) (lf 13020315786)) (node (lf 133602945179827) (lf 9372080983420424912926) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028197556239) (lf 801729254290505748) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389238829) (lf 1126027458379579400) (lf 8389238829) (lf 8389238829))) (node (node (lf 44531361898509) (lf 6641539514444890226704) (lf 8560181070686570725444) (lf 44531361898509)) (node (lf 16711622839) (lf 9371909855430677545006) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045651) (lf 945847192018108454) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320629) (lf 9002920912068589207564) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 50031738740763) (lf 9372026936926361485336) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 9150503904843137646664) (lf 12819292319) (lf 12819292319)) (node (lf 14564384921) (lf 1157559258209747018) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140459) (lf 9224263827654508593166) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 128104984289447) (lf 9372026939125384740892) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 107762944606216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6375989279) (lf 909808493555515400) (lf 6375989279) (lf 6375989279)) (node (lf 3440913) (lf 9224416953340374351892) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597722763) (lf 3473789) (lf 7748542329347709157414) (lf 9597722763)) (node (lf 134702591025331) (lf 9372026945722454507560) (lf 134702591025331) (lf 134702591025331)) (node (lf 131406606491847) (lf 1107974028952256532) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192090799) (lf 7305577262904345001996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1728659) (lf 9150359758868735950864) (lf 9224444001326417690692) (lf 1728659)) (node (lf 3959840795) (lf 9372026952319524274228) (lf 3959840795) (lf 3959840795)) (node (lf 134704738771141) (lf 891810593559330866) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 7748299121773691174926) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224596) (lf 9297870667660967264284) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1548473) (lf 9298276018015710412876) (lf 1548473) (lf 1548473)) (node (lf 67626341195803) (lf 1157560359734657128) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 9224470993237368012814) (lf 2072701) (lf 2072701))) (node (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 50033081294923) (lf 137449758998536) (lf 50033081294923) (lf 50033081294923)) (node (lf 761945) (lf 137447140966408) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 909824986230177818) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112710479093899) (lf 878304192522305566) (lf 9076897053841562697766) (lf 112710479093899)) (node (lf 65424633258023) (lf 9298077842039919706156) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965201) (lf 108860308766746) (lf 7583965201) (lf 7583965201)) (node (lf 7584210993) (lf 6567788564747913576460) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136348821) (lf 8043708236831480463376) (lf 9003083073541012045894) (lf 117110136348821)) (node (lf 4094124061) (lf 9372080996614564446262) (lf 4094124061) (lf 4094124061)) (node (lf 65426781003847) (lf 1157536168062566468) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371822262) (lf 6567788565847425204238) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 270365) (lf 8855220867485170778140) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 9371927891819419615318) (lf 46734412161093) (lf 46734412161093)) (node (lf 999920078253867210) (lf 639588113840177160) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 69827243663423) (lf 7748380189865518874644) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 131404458745999) (lf 9371765731446508404766) (lf 131404458745999) (lf 131404458745999)) (node (lf 8634004080183119200394) (lf 1157555955514064908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105553) (lf 1071954575231434760) (lf 2105553) (lf 2105553)) (node (lf 3522875) (lf 945864778902454298) (lf 3522875) (lf 3522875)))) (node (node (node (lf 3154370575) (lf 5829873768000938803216) (lf 9224263847445717893170) (lf 3154370575)) (node (lf 12819292327) (lf 8855274920576303972398) (lf 12819292327) (lf 12819292327)) (node (lf 6040502355) (lf 141303619682330) (lf 6040502355) (lf 6040502355)) (node (lf 16577880275) (lf 9002812825677532119052) (lf 16577880275) (lf 16577880275))) (node (node (lf 100066162573458) (lf 6641539518842936737816) (lf 100066162573458) (lf 100066162573458)) (node (lf 16980091037) (lf 8043735281518988918842) (lf 16980091037) (lf 16980091037)) (node (lf 14967038151) (lf 1157540566243360838) (lf 14967038151) (lf 14967038151)) (node (lf 136905775456473) (lf 9002812826777043746830) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29689901285415) (lf 9371783744745506291740) (lf 29689901285415) (lf 29689901285415)) (node (lf 118211393167559) (lf 10805583898) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853149) (lf 747675606019325960) (lf 14832853149) (lf 14832853149)) (node (lf 1056895) (lf 7748515297854340235284) (lf 1056895) (lf 1056895))) (node (node (lf 11879702697) (lf 9298077834343338311710) (lf 11879702697) (lf 11879702697)) (node (lf 121509793849485) (lf 1157533965415399438) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803273) (lf 1098987168514752520) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391829) (lf 1126015363751493658) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 319503) (lf 3539313) (lf 7748515307749944885286) (lf 319503)) (node (lf 1089973376620331187) (lf 9371765736944066543656) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 100949364644900102929432590) (lf 1157532866306408468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8322121772) (lf 1126034055449444360) (lf 8322121772) (lf 8322121772))) (node (node (lf 82209907429036952849072140) (lf 8043492064049366286352) (lf 9224263857341322543172) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 9298239972726016966702) (lf 12416524441) (lf 12416524441)) (node (lf 64327672045637) (lf 1071947981584711718) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 9002956940865608237068) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 6420178592157042720796) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8855401035659521736776) (lf 17114325151) (lf 17114325151)) (node (lf 16711885001) (lf 1157552661676752978) (lf 16711885001) (lf 16711885001)) (node (lf 140204578857179) (lf 9076707889463073259534) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 3959808045) (lf 8043537107742221467678) (lf 3959808045) (lf 3959808045)) (node (lf 128106595147973) (lf 141300800765960) (lf 128106595147973) (lf 128106595147973)) (node (lf 14967070927) (lf 1107966880112607240) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 801731996492808218) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155085) (lf 3383707) (lf 9076707902657212792870) (lf 1155085)) (node (lf 16443154611) (lf 8855220876281263800364) (lf 16443154611) (lf 16443154611)) (node (lf 8191291231262545068174) (lf 91262015512602) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 9002677717688710758412) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 7822230214356251344912) (lf 9002920943954426413126) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 8855337975369133785142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330671253) (lf 945853789087875122) (lf 121510330671253) (lf 121510330671253)) (node (lf 567519531733008438) (lf 9076464695083194810382) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 34636696870927) (lf 7822176177757792567324) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 9371909873022863589454) (lf 1515697) (lf 1515697)) (node (lf 67626072629275) (lf 1099009161767583854) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615677) (lf 882786895388688404) (lf 8389615677) (lf 8389615677))) (node (node (lf 4228243495) (lf 6862999530218191224862) (lf 4228243495) (lf 4228243495)) (node (lf 6040436811) (lf 76968028749836) (lf 6040436811) (lf 6040436811)) (node (lf 1827037) (lf 909818389160312840) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 1098976173398310938) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552966797) (lf 1135014319085289502) (lf 7748515314347014651954) (lf 112711552966797)) (node (lf 11437512784544570728486) (lf 8855419034664868462636) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027448465) (lf 115454224113690) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074449) (lf 7748380185467472363532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087519248530) (lf 8043744265628499492880) (lf 9224471024023693590598) (lf 954862087519248530)) (node (lf 4094009373) (lf 8855337977568157040698) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415315) (lf 1044942876494856260) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 7748380186566983991310) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 9371756723147742019612) (lf 1319069) (lf 1319069)) (node (lf 5637767237) (lf 9298276023513268551766) (lf 5637767237) (lf 5637767237)) (node (lf 6241869901) (lf 801717702841434120) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634616894) (lf 9224119715764967358484) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1071961176731410574) (lf 7822257243650597011486) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448843) (lf 725160913396727822) (lf 5436448843) (lf 5436448843)) (node (lf 1925315) (lf 891820483057057800) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 1107994367903711258) (lf 3473729) (lf 3473729)))) (node (node (node (lf 96217938911371) (lf 6862891436130552741904) (lf 9002920932959310135346) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 8855337970971087274030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410819158163) (lf 141304022384666) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 7453367388276404027404) (lf 16309182643) (lf 16309182643))) (node (node (lf 117659959279762) (lf 8043492068447412797464) (lf 117659959279762) (lf 117659959279762)) (node (lf 4228341791) (lf 8855419042361449857082) (lf 4228341791) (lf 4228341791)) (node (lf 5973401673) (lf 1071965573770756166) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302006923448) (lf 7748515294555805351950) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12215189671) (lf 8043699236229295472668) (lf 12215189671) (lf 12215189671)) (node (lf 117661570228418) (lf 141304022384673) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980353229) (lf 909805195020582920) (lf 16980353229) (lf 16980353229)) (node (lf 2105599) (lf 7453376399873705295892) (lf 2105599) (lf 2105599))) (node (node (lf 11879686289) (lf 9150512888952648220702) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 1157552657113350158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355549880520) (lf 1044946171204288520) (lf 136355549880520) (lf 136355549880520)) (node (lf 3359067) (lf 1099009158747635738) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 2751602697) (lf 3449251) (lf 9224254833649393369126) (lf 2751602697)) (node (lf 1482805) (lf 7527172394363048755240) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 909815645347594260) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 7305550241306580729868) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059469) (lf 9371657637358869921808) (lf 9002920942854914785348) (lf 114908697059469)) (node (lf 4094124083) (lf 9371765743541136310324) (lf 4094124083) (lf 4094124083)) (node (lf 119311307530437) (lf 1157559255793827878) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982863572) (lf 9076870017950147264524) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 33537051025421) (lf 7379409283991684235292) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056831) (lf 9372062992111659581512) (lf 1056831) (lf 1056831)) (node (lf 51133398278219) (lf 1157555960211685458) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578660539) (lf 9002956941965119864846) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 475182) (lf 8855211861385427648542) (lf 475182) (lf 475182)) (node (lf 128107668906181) (lf 141302814277640) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114587351) (lf 107756703137800) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 945847186716147738) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 9002956955159259398182) (lf 42334217805837)) (node (lf 12685058197) (lf 7527109346167288709164) (lf 12685058197) (lf 12685058197)) (node (lf 5436465225) (lf 97867339808794) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 882782497342177292) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46182978224149) (lf 8043618164838932889616) (lf 8781596043866528170054) (lf 46182978224149)) (node (lf 1126004373065261234) (lf 7896134305132256542774) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9003002018649834406036) (lf 1157555958064201778) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672215) (lf 882783596853805070) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960982613844549658) (lf 7379472334386467536924) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105521) (lf 9298239990318203011150) (lf 2105521) (lf 2105521)) (node (lf 121510733439179) (lf 1126030759531855982) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 1044916484389945364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7449468943) (lf 8043591150937750011934) (lf 7449468943) (lf 7449468943)) (node (lf 129207314784459) (lf 1157516373094875148) (lf 129207314784459) (lf 129207314784459)) (node (lf 1826977) (lf 1098969576328445960) (lf 1826977) (lf 1826977)) (node (lf 3359023) (lf 909834881834975258) (lf 3359023) (lf 3359023)))) (node (node (node (lf 918828892453707914) (lf 1144026468625399884) (lf 9076680887656518287410) (lf 918828892453707914)) (node (lf 12416639143) (lf 9372062976718496792620) (lf 12416639143) (lf 12416639143)) (node (lf 16174948553) (lf 127554154201114) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731804336) (lf 9076545758776975998988) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14429659283) (lf 9372026932528314974224) (lf 9076743951245441122378) (lf 14429659283)) (node (lf 12685107373) (lf 8855355991966666555450) (lf 12685107373) (lf 12685107373)) (node (lf 16577667287) (lf 1098986072023400516) (lf 16577667287) (lf 16577667287)) (node (lf 66528440295513) (lf 9076545759876487626766) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12081004712) (lf 7527109337371195686940) (lf 12081004712) (lf 12081004712)) (node (lf 116561655931074) (lf 9372063002007264231514) (lf 116561655931074) (lf 116561655931074)) (node (lf 8389369941) (lf 945832893064773640) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889951) (lf 7748434233061047418900) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3288719405) (lf 9150422816960100646942) (lf 3288719405) (lf 3288719405)) (node (lf 5167996941) (lf 78073982828558) (lf 5167996941) (lf 5167996941)) (node (lf 66528037642313) (lf 1071964470836232200) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424585) (lf 1071967769371164698) (lf 3424585) (lf 3424585)))) (node (node (node (lf 783713206245908618) (lf 7822122127965194256400) (lf 9002956961756329164850) (lf 783713206245908618)) (node (lf 3825639449) (lf 8855355985369596788782) (lf 3825639449) (lf 3825639449)) (node (lf 8043744303020015894674) (lf 882796795087323174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 7453376395475658784780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774792) (lf 7527046284777389129752) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 9150666026733141884986) (lf 4228243487) (lf 4228243487)) (node (lf 8120901717) (lf 1157560357452955718) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 9076680867865308987406) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727649128457) (lf 8043708243428550230044) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 88520215609352) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376087639) (lf 1098956382188716040) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 9002902902068126203924) (lf 3416479) (lf 3416479))) (node (node (lf 16174686353) (lf 8855419026968287068190) (lf 16174686353) (lf 16174686353)) (node (lf 44535523139655) (lf 1157559254183215118) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621220008) (lf 1126010965704917000) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539291) (lf 1126035154961088538) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 40133852274697) (lf 3375485) (lf 8781541983078813581350) (lf 40133852274697)) (node (lf 64324987412501) (lf 8855401018067335692328) (lf 64324987412501) (lf 64324987412501)) (node (lf 113813078204559) (lf 1157540562887917588) (lf 113813078204559) (lf 113813078204559)) (node (lf 61580100878382) (lf 9002650696090946486284) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 1220755) (lf 7379472327789397770256) (lf 9002956971651933814852) (lf 1220755)) (node (lf 34638576115739) (lf 7527172400960118521908) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510330785941) (lf 882803388063301665) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982617780) (lf 6124985643284297842702) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85837127663781805736230924) (lf 7895918118056491204636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 9371900864724097204300) (lf 1564857) (lf 1564857)) (node (lf 52232909905995) (lf 1157562557281550418) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034555501002938) (lf 9003056021156922195982) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 368653) (lf 6862972508620426952734) (lf 368653) (lf 368653)) (node (lf 1044953874296258756) (lf 134151224066056) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17114587295) (lf 127550328356872) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 1107976775717404698) (lf 3440925) (lf 3440925)))) (node (node (node (lf 41784394874893) (lf 878288799225069596) (lf 9003056034351061729318) (lf 41784394874893)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 107760797122586) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696787118) (lf 1044912086343434252) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136283283) (lf 7600959357463881646096) (lf 8781695123058330501190) (lf 117110136283283)) (node (lf 137451705688242) (lf 9150666024534118629430) (lf 137451705688242) (lf 137451705688242)) (node (lf 1761367) (lf 891820483057057825) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 1071934784021938190) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14966579343) (lf 9371720694350722990108) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 9298239993616737894484) (lf 1630403) (lf 1630403)) (node (lf 138003676356819) (lf 1126034058066739316) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609204125884) (lf 6567788569145960087572) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 131403519221927) (lf 6863008537417445982238) (lf 131403519221927) (lf 131403519221927)) (node (lf 120410416439435) (lf 945844441829752844) (lf 120410416439435) (lf 120410416439435)) (node (lf 1810593) (lf 891810587452260360) (lf 1810593) (lf 1810593)) (node (lf 3506487) (lf 1098986069003108378) (lf 3506487) (lf 3506487)))) (node (node (node (lf 3154255887) (lf 5756068777307456864272) (lf 8560181060790966075442) (lf 3154255887)) (node (lf 135802505322675) (lf 9297978763947629002798) (lf 135802505322675) (lf 135802505322675)) (node (lf 50033618231379) (lf 130852689133594) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 7453286323483111211020) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282224787) (lf 6862891440528599253016) (lf 9003056058540317540434) (lf 12282224787)) (node (lf 12685058205) (lf 8043708259921224646714) (lf 12685058205) (lf 12685058205)) (node (lf 135804116164807) (lf 1157536168196784198) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 7453286324582622838798) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1474732) (lf 8043618171436002656284) (lf 1474732) (lf 1474732)) (node (lf 5302198343) (lf 9372081028500401651824) (lf 5302198343) (lf 5302198343)) (node (lf 8389369885) (lf 1107962482066030600) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 9076599806370551054356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288670225) (lf 8043681222930297585694) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 1157516373229092878) (lf 114912724082885) (lf 114912724082885)) (node (lf 65978214719560) (lf 909835981346619400) (lf 65978214719560) (lf 65978214719560)) (node (lf 3359055) (lf 1044950569250865178) (lf 3359055) (lf 3359055)))) (node (node (node (lf 927837191354310794) (lf 9297861653864642740240) (lf 9076870038840868192306) (lf 927837191354310794)) (node (lf 8120639513) (lf 9150512897748741242926) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 1157533967026012198) (lf 1744981) (lf 1744981)) (node (lf 68177774944308) (lf 9002902897670079692812) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 972878685320454292) (lf 7822257240352062128152) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325103) (lf 9372062984415078187066) (lf 12819325103) (lf 12819325103)) (node (lf 8120901657) (lf 1157540566511796298) (lf 8120901657) (lf 8120901657)) (node (lf 69277555056698) (lf 8560181040999756775438) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 10920940896786848227336) (lf 8855419025868775440412) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 57729259970569) (lf 17247191048) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376054863) (lf 747678904554258440) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 8560199058696801173524) (lf 3547567) (lf 3547567))) (node (node (lf 3892740147) (lf 9150666011339979096094) (lf 3892740147) (lf 3892740147)) (node (lf 61028197556295) (lf 1125988427059118094) (lf 61028197556295) (lf 61028197556295)) (node (lf 137454927306954) (lf 1108000964973576200) (lf 137454927306954) (lf 137454927306954)) (node (lf 3473761) (lf 7748434242956652068902) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p39549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180451a8ab52426483c90483f3005e013402788b112a6052c0f1855f05a6480c3c287770f3a047408f920509fe482c47e52138ede1dd45608771158e180c51a8773158a484613e8279141e055454b520f8ede1dcc5628abb0ee22b1c33a87751582180c51a8b9717421a7c906c1550be1480e017804d1162052c901520b8ede1dd45608771158e21442e385c30b7a0ce419980ff017a180c3008007146a2ad402483f2a4131dbc3ba8ac10ee22b1c1a892078c022ad2902c76f0ee62b143ba8ac10ee22b1c3b285c70b8616f419c832d015612f4093867312a61b8408888150c0618043bc8a35156a1e1c1f9804d1162078c901c447012548062978cfea3ff1e4407a51fd92a6013c09551fb84fe47da8fcc823104147de07f88fca3eb171c19c8337009a02728f9c7730eea17c28f8c6610ba547be40b88248f331dfc3cc4c2998521b4461051ed99660aa469551eb8b9a47a63b9877104761a628f3c55f023d47966a082a91971478e2de8339065a04a28f0c76f0eea2b043b88ac7066e0cb430181a51469477e5fb876f0b8e0ce419b8ba10136020c45851dd865a0c9410482b8a3b733ec1ff8d38a207198c88151af8eea1dcc3b791af0c6d47661e983aca3af13848e651d58332064a8e9c76f0b36172a8e8c5670251473e8e782c9058a24f28e7c93505a225928e6c33f06dd46768ce811ea34716d43b791a2a3970c942da8140a38f16b48e3874ea39316b43a991c7a32a1fe28e2c7b90441470e4ee8546a383197c2e951bf83ca06928dec509096d2ef619e844b0b1e46dc8d385cb076214241ac465b8eea115c32d4bbb97762ef419d51bb8b6a16dc19d51b98eea196a8dbc5610ac60d628dac3b1085d46ce3e5831aa363190c30f51af8b9a1b128d6c2130cde198c25b51a78896469c2e549dd88ee11e4335854a934327740328063134127764ee806114d946ae19e8356a32f465c18d51a98cba1b1a8d3c38d085d469619f8006a34710bc21985fb0c7146863bf8804a33f1de440a519d8b5a1e7441187faa337053c2b8804f0251466641187e690031df440085aca32f1f248cac82f1059464e1d88546a323088418d87b910461f2a8c7c50f0ddd46362dc83a2a3170acc336825b041d4626159825b230f19b410a51858bda1bc28c1c3510965460608f82210f3e205c3dd517f8cca174a8bec351074545ee3ae8638a2f30bf415a5177846645d60c1815ca2e708b4064517184b60cea8b7c1a303420cea8b6c7550d991f0e41787c2a2d717e42e95169867e0da23a9c7670ea5459e3b4855f0636047c3e5916590461e728b1c76d0c9a0c6c404880b0f9d45863b4876d0c15457e2d687ef105e1fe28aec6690ba51fae41787ea900f201c8adc82f0fbd456611d815e94f31dd43b8876f167a185459b4a318ee228c453c51578b7a16d40548548a2a30cdc19285fb0395441e3339106a25f06c40cb4a618eea1dcc8a842098026298410485f90ee21dbc336871b0a2a05843ba8337064a18dc31c83f50392109421583af19bd448e27080ee94c308242fc87750ede18dc19282090bf21dc43b7832d14c208248978425083a448a8aac37b1749454e32f8696a25f0c9410485f90ee21dbc2de85b5065a44bc2a34abf8eea1dcc2ed85dd157d45462ed85dd169144be335912ea29f029c003512d8bf2445e3ba876f0c6d298615a872084131dc43b7832d064a082453087210e3619b415a4ac38c0628d2530cac30b7a16d48968547068214541048161066e0c948a781cb0ba619b465b81610ee61dbc19983250cca19b465d826f0366298488b8466a29f32c48a6c66d0ba5452e1a083e506b145262448464a28f02fc00351458222042a8a1c4bf08cd450632485dea26719dc0ff4ac3a25a44cc32f866515862e4e0058b92a27f0e3c2f74ac39586319c69e9135854e4482561c5bd0b6a151c89a816103f20c94199826f158544f60d98192a27712241a74ac38a2a1dcc3b881fd15861192530c7730ede06cc5308a5d22731a8c2335137813e001a89ac2471a7a1454232834108fe12242468cdb1852027c1ac83b9000d44ce0fc820922631dc43b7832d064a44be15a871ca25b082487ac66b21e944ae0098cdea25334d41ff8cf6958719e433d8ac2a24f0f5c1d65125822202e2891c00f00262f9a890c2470401447e05184a3019d447610f81fea23706640ca5119804e01ea88bc6a722231aa4549510d8d4e2cea881c7730ee208bc34c510187fe0eba518c7750ee2440c51850f58686174a104c7710ede17342fe82090e3e44042de85b50a8e14540b08325066e072c2e785cd075a0f5c88b81b3036244345e38bf3004e001c88890f4a22f440c0c9511587a20eb2889c7730ede137c3625111815232dc887c2a7040144363b9876f047e1b1c69a8247196e442e0548214a2130d441f651078ee61dbc882c4e30d89440e3ba87710c0a181c54751018b7a16d42a385cd189a34140d9819703260a9c0cc8cab015208540ad823f02e6059a518ca310c0228ba104c295065a0c9415a90eb041143fe1ff861e84130a542e78197032a06c40cc819f17e62f1c013815f0412001a87ec0a5000d43ee1eb90f9822200fa87bc027000d43d60d98c60a1e73184682852b1a2d43c62e785cd21df138423e50ed8c0a181c5a850eb8366065a874c1b31a45439e68b81b31911) (ReplayFast.packedGroup 6 0x28742ec80bf22060784659876f065a0c9469582b705522b720f0c7730ede2ca43ba8b25009628742ec80bf12a61a3442b85d30bf2348c8ea81a712e902fe4a98a0f042e1dcc3b78b290eea2c940258a1d0bb2215c3b88b2b129e19d458f89e90e521ccc69581e114f602fc2fc85d30cda19943358cb31a4e271c68740bf866e0ccc19683250396073c013816f000e02fc102823c83c31dcc3b78b290eea2c940258a1d0bb2069c0f085f91a4625d60d9816d191507860d387730ede2ca43ba8b25009628742ec8b6b12a6078413e8a0f005e215c3b88b2b06660cb42e986390cda348c11e81b50156031c8b3897495430a540ca49e98ee61dd402585f0929f1dcc3b78b290eea2c94025894e92a7012c0ae48c58ee61dc42e185bd0d321a7c33084b48097283c3b7877316521dc459585bd06720cb402586770cea2a8458f81550f72031c09347b98b8e0ce419b805900ae009c04d404b941e00bc3b9876f16521dc459585c70b860ce419b83330f72231404d8027009625d402b855f05a605545508279120602ac4a94903828e4602025ca0f0ede1dc45958775164a012c52447b98ede1dc45958775164a2ad43ba876f164a111c0f1814b141e00bc3b98b290ee22cac3b285c306720ccc55082cd04f22aec48180ff015608843dc87bb0eee1de43c287cb0f3e023c18d89e923ce25d24f4c05b0ee61dc43b783390186472c34f89e9025e319a55dc76f0b7a0ce41968abb015602b4093897495771dcc3b78b2909fe09e43b88b2b059a052c11087b90eee47fa55ac1551493180c5244ab38eea1dcc0c285f0952f091c05e4a358be206145d0800b192d283e19683370ede1dd459287711656180c0d28a48938f07f4353846292a702b407f89028d1b1984687876f10ae08ec610868d06b22c7c2458cd0929f28742ec85f11a4923f63ce88230f2120263bd880891632e345c48375172d1f6640587d890a302c4057894e817b1dd43b8876f158e2b04561876f0eea2b043b88ac7017a481a3dac0ab097902f63b78773158a214447e827f029202f455984fb0eea2b044e387b5009a22c40f1920924051ed64e3876f0ee62b143b88ac712a619dc54b885111fa09fc3ba8ac1017a2acc2eb84fb0886171c2de83f3068a05541c48a0f0fb607840bf877f0f69254e3b78773158a214447e827f0eea2b0405e8ab30bae13ec2218771158e1d942e385bd0dc2180440c8ab50ef61f644e3838912a60d141f949c78ede214447e80bd1566007c8fa88b090a32aec3b7877515821dcc56280bd1566175c27d8771158e1d948fb88510156031454b82cd04f21b844098777238921463b7877515821dc456389c70c022ad451a8abb10a2170c2de84b7014e001c02491e0a3ef28d44e38abb017a1dbc3b98ac50ee22b1c42885c30b7a0cdc199832d0cee2a5c06284bd047a43f41aa91df8092069251ac76f0eea2b043b88ac3158d271e3ba8773017a17bc51a4953805e1dbc3ba8ac10ee62b1405e8ab30bae13ec221876504fe1b8440a8779138e05243c38953009622c40f18092938f00bc3b7877515821dcc56280bd1566175c27d8771158e271c30088b1009a2ad251ac6730ede1dd45608773158a02f455985d709f61dc456385c70b7a180c3008a35156a477c1f9802f009a013c45889532422271a8efc76f0eea2b043b88ac70ee62b1405e8ab30bae180455a8603146a19cc55d84fb0b860ce419984b123be00bc026804f1162254c8fd89c6a3bf1dbc3ba8ac10ee62b1405e8ab30bae30843b88ac70c0628d42e185bd06720ccc196812b12a647dc3b7877515821dcc56280bd1566175c27d876504fe02b43708a97103205543bd8a0f0f620784011817e95771dbc05e885106ae1dbc55d85bd0b8e1dbc3b88ac70eea2b0405e8ab30c022ad41f9802f0ee62b142eb8603146a013402788b112a648448ef519d8eea1dcc2f740bd8ede1dd45608771158e481c3ba87730b8e170c05e919d06a217c41d1519d8ede1dd45608773158a02f450785d904fa48143b88ac710a21d942e385c30b7a0ce41998abb0cea13dc2ab86e110261ddc3f38603146a47d4458801d11fa03fc055809f092a0d141f683f3228f00a400340bd8ede1dcc562877515821dc456388510b8e170c2de8603242628d48fa88b1233a0fb41f983a3005200bc02785d512a6477c55d80bd138e19cc33b84bd228e2a5a05ec76f0ee62b1442885c306720ccc27f88fd01fe02f400349c78ee21dbc56382d30abe1dd4560844703c6052c3b98ac50eca0ce44e351df8ee21dbc56382d30abe1dd4560844703c6052c3b98ac50eca0ce433a84f7138f1b8440988150eee1de43ce87870ffa047404785ad0262016c8e589c6a33b1dbc3ba8ac10ee22b1c3018a3524261dcc56287650b8616f419c8333065a0d141a88abb0cea13dc2ab919d0baa1b8440987770fce125405580ff11fa02bc8fe519d8ee21dbc56383511576155c3b98ac509ee19d43ba8ac10c0628d48fa88b1088e052c3b28339066e0ccc196818d02aa05c454b869f059a34943218d33038a06945fb91df009e254c0598c672396467409889c6a40b1dbc3b98ac50eea2b043b88ac70b8e170c90285d50bb2283c1d186030c0228d455a815506a22a5c34f8677174148263c387790f2603da902c76f0ee62b143ba8ac10ee22b1c2e385bd0c06)) (q (ReplayFast.packedGroup 6 0x1d9405e817105e6477446b81dd003e482618d80f70f9a481e40b8792a3bb171c19c833700da026a3dec8510ede1dd442d90fd10a21dd43b7885b0f7a037c00347bd817a21443b7877510b61ef400348fd930e157c0568b1f11fa03d28c0c7cd06351ef63b787730eea2d743de86a701c22d32428c339004e472a3ded13302c21dbc3b9877516ba02ec483827f09fe1dc45af87650b7a0ce41968325013e21440938673130e1b742af82d31022204c3c087770f7a2084127873505d61bcc15c8afaa2671dd43b7885b0ee62d748998007014a460450180df01c202f45a686cb0d4e31ac64c8cbb041247746a282ab15f546063b8876f0eea2d7c196885b2266001c2de8339013e049c4c382d30176241c4288673014a1dcc5ae827f09fe05243b2833706660c9490387770f221f2c40980f70dc21b742ea86a1031a09bc51380bd02ee4602903c7710ede1dd45af832d10b644cc00385bd0672027c093898705a6157c05d890710a219cc0538149005e1d942da879d1042047439a8103240b1bcc2a48b52a2671dd43b78339066e0c9401391330392472c5488a0300c2235c02180412347254c02548518ee21dbc3ba8b5f0ee62d742e185bd06720ccc196809f014a029c11e84b7024e2a9c5a088510cee3092899c7710ede1dd45af85bd0b6a0cb4192802700522f7c10482bb0a96300457d86f916a51fa63ba876f0b8e468c31e47c1829203e4049877d8f26205c3c340d78a5e2d4a05dc02f01761dd43b7877116be216c3b98b5d0b8e16f419c80070efa009c014894f0156472c4c38a03028e157c58f879f0ef21fa4069824b186a02f406080dd07da2d341a284b109e212545a040d38ee21dbc3ba8b5f0ee62d7433a86771682031455340bb8eea1dbc3b88b5f0ee62d743b280d30176035c06a80a51406261c5a680bd0d9613c4353827505e631ac65d810122662bec36e91dd103a093c3bf87c08efb00bc3ba876f10b616f42da8339066e0cb41928007004e00a44a791cb130e280c59c824b017a03745a685830efa040c0808b5315f6152c15a82090e3209840e48bdf152218e4901c1b719251df63b8876f0eea2d7c169855f028e1d941968325023a1e6c3d187810efa1e9c41481370e6a0bbc37982bb15f5092e3b8876f0eea2d7c169855f028e1d942de85b505e6092c08e879b0f461e043be87a7105204dc39a857d0de6152c5a9424b85e61dbc3b9877516ba09d43b88b5f05a6157c3b285bd0b6a0cb4192810302022d4c57d854b056a1bcc10481f90e6a092c40f91ff905e1ef261ac7710ede1dd45af82d30abe0ce48e58a030ee62d743b285bd0b6a0cb41928c6717ee040c080812f16a62bec2a582b50de608240fc8735192e207c1308781017a1ef413a824a96731dbc3ba83392396280c3b88b5f10b61dcc5ae85c30b7a16d4199832d0ce619d433b8b41154e12dc11e866f167203bc23e82610406152c57d8209020230d259cc76f0eea0ce48e58a030b8e16d423484e116a610bc0818b3917b231342008c48817716f419c832d0176049a4a7c7710ede1dd45af8047008a253c02551fd8b8e16f48fd802907d947ee3ba876f0b8e16f419c8337065a0fbc1dc802b076a2d4c04c812923962ce446b89871406018c0818bd8a3ef206c8fac8030f2d43a68748c8aa3df31fc0d98cf0a3cf33540d98c78a3c300ac00340218bb600828e2c7750ede071431c518185e60c6a66dc26d0d8d2c7e169811e9163028c23c45dd91622c7a061c7750ede030c2eb85dc81871dd43b780c3162902fe2ec80be97732dac3fc4b8d8f26205c3fe477b8ef61e225b5c82f0f4d2ca68f787e8964b027c0654b1f998a33441bd8b888183215c0604add867205c4073806f23952b1e11f86b2958b0ce48e680e900e2472a561c2ab04012aee3b9876f0cba1b1455ac4bf08c527a63b9876f13d12a5e130821094f71dcc3b78333064a09bc32e89e989d21b124e3c3610699215e19e88568183012c0608a7b152e22c42e185c7073627a2458c8b106fe271a54bc0c114f6170c2e3839b00962e246628cd106f627a253dc5c30b8e0e6c8ce49e98eea1dc43b78b190c022c52060c7750ee61dc41998325067e03042f78371157629ec55a823b0d32197466d8ab304de2a5c63c49538eea1dc43b7895313d22d7a55ac23b0ee61dc455a869e958306940af4a7b957629ec6524abb8ee61dc433182310d3129ee0258a7b156b11fc1a64a7b8ee61dc42de85b50d3e1a5c11885cd0cbe19841ed83d1177232ac01485490791292629484669437027446b40c18096171c2e183a30182286a2eec5dd144d030619b832d01820cfc33980ab0ee61dc42de85b50476057c34f869906da129432f80dd017a069401785491492156c30087750ee61dbc5ae8987154e09d4169890294931dcc3b8876f16c22aa45ac898b04ea0b2c2a9890294370cfc19b832d0476057c04f8007019201140d240c38bb2286a060c7730ee2030c060869e804300845cb4a1d8ee21dbc3b98b610eea2d7c2e385c307462c642eb801f172d27a63028a5892a71dd43b78952938f0ddc67549758eea1dcc2fb876f16ba241c5138b150bba008c5cb49538c02253e3038a5490af12c41ac468d84da1b2a0f0c77f0f1902fe00e8b9680971dbc3b88b2b0eea2c94524804b0ee61dd42f887730ede2ca43ba8b250096) (q (ReplayFast.packedGroup 6 0x2243b8876f0f3a180c46c8a95167a00c40328baa8f3b02243b78a4d1466266c529861702063182045c5c70b7a022a3c8cbb317b2020c5bf477981121dcc3b78aff0bb228523bbc105020227f227bc6430111125619b832d034911061568194844308844408037115508860198035127d02ee6458d27048e32ca044c5bd01760cb419c876f0eea0224094898683af31341eb8bb2823f11a425a40d7865a0c942fe82ba81a70694045c3f12345022604487770f3a1dc43b7877516be157c0a380bb0ee62d742e38339066e027446b80d31682075c3398677154e047c58f803114aa05540458b1512ea031406b408b81761dbc3ba85c7066e0ce404e88d70ee22d7c2af814701121ddc3ce81d70ce61dcc5ae8677154e047c58f8033141e034c5a085c3011645f208fc7750ede034c5a085c7066e0ce405d809d11ae1e742e185bd066602ac08f80ff097a088448341d78eea1dbc044877701a62d042e38337067202ec04e88d710421e743b88b5f05a6157c3b285c306661cd40eb80ab01fe241c0568aa7023e022c1d1822186a2012c019895316ea055400e8a26823f1dbc3ba83390666170c05580ff120e02b455385c7066e02ec04e88d7162a25d408f8155006229520ebc6f30ede1dd42e38337067202ec04e88d70ee22d7c169855f028e16f42da8b1f023600cc50783f306a22c5406b84b10946152468d852d16a5035e3b787750b8e0cdc19c80bb013a235c2e1833301fe2df400f890681a71dbc3ba85c7066e0ce405d809d11ae1f9c3ce877116be157c0a3877316ba16f433a84f701ae2c7c24a8033068a034a06bc7750ede170c19c8333015602bc06b411f8ede1dd42e38337067202ec04e88d70ee22d7c169855f028e170c199811f16ea02ac00f80d781fe241a045cab30ede1dd42e38337067202ec04e88d701121ddc3ee879d0ee22d7c169855f028e16f42da808b068a0d440258033088204745db83dd04120e945e6854b01ad022e559876f0eea171c19b83390176027446b80890eee1e743b88b5f05a6157c2e185bd0736022c01980d387e6283a045c1470b8616f419c8333023e02ac07f84b5097a029c270910314f603aa044c7710ede1dd45af814701761dcc5ae87650b8e170c2de8339066e1e444098089154e022c48384ff04fe03dc07a80ab015e02745a088d7003a007c5138b1502aa29540eb83a301a612f20ebc35103ad034e33985d50dc1022e05d876f0eea171c19c833714361dbc3b9877516ba1eec5a684f10ff61ea43b88b5f0abe051c05d876501a60c4c13a80bd01b2280c2c185ad0276022c0438b7481a7204c3b7877501122a9c3b98b5d0f762d3427887790f961dc45af82d3028e1d9419683250636088406986dd0d4e02f406c8a0305de2bec10182b48ef31dd43b787788f771dbc3ba8089154e1f2c3b88b5f05a6051c05d877316ba1d942e38339066e036c06e8a03017a09d4179831b013a235c3bcc1df03ba289c0aa8a548443170c19c833301fd02263e587a90f221dc43b7877516be0b4c0a380bb0ee62d743b285c706720cdc13c817b120e08842d084f1169a036c06e8a03017a0bcc18d813b00b6026446b80890eea1dbc18a80850276036c50140898ede1dd43b98b5d044213c45a685a10f2205ec48382790f961ea43b88b5f05a6051c05d876501b6037450180bd05e60c6c09d808916e908863b787750ee62d743c8817b120e170c19c8333044202ac07f42218ede1dcc3ba8b5d04f21dc45af86770eca204c370879102f6241c3fd85c306720ccc07f87bd0baa1dbc3b9877516ba09e43b88b5f0cee085c169855f028e043c05d885b0eca171c2de85b506720cdc04f809d11ae00cc50788fd162a11142d680cf000e08848fd87bb09461de43cf882502361cd4293920491fb171c2e183a306a2033a3dec76f0ee61dd45ae82790ee22d7c33b82d30abe240a0bdc279028e13fc05680f481771dc43b7877516be1dcc5ae802f0176241c0a484ff04fe05ec55388fd0b7a0ce419681270ede1dd442d894f226d092e0a4855f015a2c7a0ebc607009505ee3b78775065a075c2de833910b605ec8998b39014a001c0938987005219cc3de8a03005e092c13080bc9673075c0bd876f0eea216c59c90fd0ede1dd42de8339065a009c0148127186a261a59cc17b03ae1dbc3ba877116be216c3b98b5d0b8616f419c832d0cea2d0425b80a9000e43dc01481271672261a614cc2918491f363b9876f04c619a436341d7845a05ee8998ab322661dd43b781d70b8e1f342e183a102da05bc513913302c21dbc3b9877516ba02ec483827f09fe052442d91dd11ae00740ef80f702f61e543d8c80b0f6147762e38339066e026c8ee90f71523038c8e647cd817625d20ebc76f0eea1ef450191330ee62d7405d890704fe13fc0a4877116be1d948fe80ab02aa2954168809f01ea039c3c981690ef22a443e682f703ae0c6a8fec76f0eea1ef45019133017600bc2de833906660cb411e8ab302aa19cc52a91fd241602f40738001024e261c02b83e5049546a63b9876f235148463b987710942198434b520b8ede1dd4899832d064a05a4548818f056a2bea8fec76f0eea295442d85c70b860e8c58a85dd06d60db49058953009647f4907c0e3000d482e3b8876f0eea2d7c16887bd140644cc3b98b5d0176241c13f84ff0292) (ReplayFast.packedGroup 6 0x4e458c808116fa309400e8a2b07ba2acc1c78c05097a303c5a184890cf2307c554823d015219bc003847b005208242a543dd804630943b8876f0ee62d842e185bd066e0ccc1968c29031a1f3411e8aa90cf22d0c25b80bf8cce444a040c7710ede00bc09c8b1906720ccc2e180ff1212020408c80230ee62d8404485bd0f52262c0578b43097a0e3c3cf80be82731dbc3b883390666170c07f890900461dcc5b08089003e1e345d0878b16f900863b7877106720ccc2e180ff1212008c04485bd065a04ac09c898b015e02b45a18aa9097a0f74018803314b22cac0aa8351145647cc01043dd868a1dc43b7877316c202245ba878d003a2c6451583510f7904663b787710b8e0cdc19c809b11b2170c192811907422acc1ee81c90fd1046608c876f0ee2171c19b8339013623643b98b6101122c642eb919d17de2e5c0418bc282732eb45be808317a104663b8876f067216d419281190282281a08cc7710ede21743ed81390fb602ac3b8876f0f96262c01780890b8e0cdc19c809b11b2111c0f187750b7a16d42178b3d00c604645f4810302022d64580854b17ce0ffc38c863717e51f761f2802900a51f6e3b8876f0f96262c01785c7066e0ce404d88d90ee62d8404485c3066603fc48487dd068a1e3458c83a10fb60074515879f182a004c5598c048fb71dbc3b885c7066e0ce404d88d90f96262c3ee85c301121dcc5b0802f066603fc48483450f1a2c641d0877516fa1e7c2f8478d89fe111c0f1814b0bae007c04983890f1a1f543ed47dd8ede1dc419c83330b8603fc48480230b8e16f41cd84bd16322d0c00f80af16f91f2e3b8876f10ba1f2c3ee80068f97027c3e547dd8ede1dc40448045008e29643028b2a8f970ce42de832d024d1ea619c85bd065a02ac093479f8ee21dbc4c580af015a2d0c554835102aa01623c5c0230ee21dbc2e185bd068a12443c543dd8b8e16d419b832507b91e2e25e8b4287bb10cc0e883118ee21dbc59e8089152a185c3b8876f167a1dd454a863d00ca2fca0bdc80d0183200c3c5408b83c6111c04740238046175406086730ee21dbc3b98b610eca0ce42e385c3066603fc48483110f5205ec1cd808b0ede1dc4484885d0672170c2de832d024e262c0578b43096a029c270800710a203a20bdc7710ede1dcc5b08339066603042e180ff121213fc13f8673004617543b286e11036200c3cb814901ee0c4440a88170ffa204c41187dd0b8e16f419b832d068a48443cf835116560f74095809d131623640bd801d155228ac3dec15523450f76044843f0ee21dbc3b283390b7a16d4196802f024e262c2ae85ad07ba0e942a38b590a3e1494629479f8ee21dbc3b286730046175419c83330182170c07f89090ee62d843d485bd065a2d0c057812713150c463b980230eea17ba011c33901820cb42de8127004502fe05f8a2a80471dbc3b880c10ee62d8442e80890672171c2e183370666008c07f83a312122c6450e85d70bba2364188808b01361e26013914e86231dc43b785c30b7a12d41888b4280471dbc3b8878915520304908879f163202243b8876f0ee62d842eb8d0f0672171c2e185bd0b6a0cdc19980ff172e2424011801f145623640aa809d0f720f943d3cd030a8e316c2958b588f3f48441a2876f0ee21e24554898b028e0304339877316c202243b283390b8e170c2de85b5066603fc1d08909011609fc27f802f0f3e2cac3dc843f0aba055451585d91a1e1b8440988151046205c3ee87fd07ba16b462d83a50a46151c5ac479fa42203043b987710ede16f42da835107ca2d0c34b80af0cbe307c6168c190a8a14a45ac47898ee21dbc4c580c10672170c199878901fe24223c4c7730ee2085c34c865f0cc60304462869f05961dbc5b08279028e02243b284ff015a30846048c2d0bae2c641a88b2b0aba192c07a87970f26200c40b87d10f3e0c6c08d829f0dfd0c466108cd10916343a09cc029226d03068ac81390182171c2de831109620fca188c7730ee208ec34f4139818201243de41198296018c2c3808f0f061e24417880b0f4e1e8409c831102311ef63b8876f10ba44da010c02116311eee27080e88f5b197455d847f0d2d1ea60a4827f09fe03d48fb86e08f4720a43c8c8030f451e0632e85d28117022c196832522060ad23bbc777130a259c08389288eef1ddc4ed810315e9026619f85d2811716f4045833f0ee61dc42da80990f021524330869708de001a3c0c5bd065a1dc43b785c7066e197c38e85fd01a502663bf910301311dfe3b8876f0cbe1c7a04cc5bd065a0ce4094876f0b8e0cdc3bf83b915ea1e0404c91cb1176276c08187908f031dbc1dc8af50b7a0cb419c81290efe022c3c08c6f0f523134294849518a51ea619f87730ee2171c2de841f078a0f2c2e6836b0d2e1e761a883f28f03016c3b7877116020b4c2af8af50ce60d6c0448765092a1e7468f87350a56148c40f8d0b0f02107c3ef8ae50872102a3cec33f0a5e14b467f8bc1083e04441e591eb183d125619f80a70cc243ba1dcc3b9055a12523bfc7710ede262c4c289670df20ee424ac2a71979022e19b832d034a022a1ddc77f0f590ee663782a91871022e1dc802b01150ee619b8325092a022c8d183b9076a0eec88b81cf0b7a0cb419c812901121dc43b7879d1316180c49f479d8672472c2e383370132)))) (q (q (ReplayFast.packedGroup 6 0xcf41a9436d867e0db21b5c33f06d511ee1a1847a88fb0d0c23e43c386820f0a1e5c341079503fe0a880fe878b0d041e243c986820f2239fc7710e7d1bc63b986f08ec71dbc3b146ef8ee61bba376c7730dd91bae3b986ea8dd31dcc3744b2f814e43c20a0c14d02811d863b787608ebf1dbc3af473d8ee21cf239dc7710e752cb6171919a86d30cfc31d83690c820dc42ef47af902e1eba595c7270e452c8e32083f50c751f4e18d85ad23421f4a58cc6b308ce1d0428a8b18905b1d0428a851f0e4a1d4414a882d032a20bc0ce87c98f920c6a58fc31b0faa1f4a58cc5f90e421c9c3058b178c8218e21b7c33f06dd2c562f18b118c8218ea1b7c42b06dd261e100898708cd074e29483ae839b073419081d292eb25d43f4879e95cb2b9464947b7905e1eda587c00d17392c360088be2960300345c14afb80222fa2576c52b075d294e38d8515075d25d605e87730ede294a27bc74309ed008e3b8876f0045253e4a7898512e92ae63b9876f15712b8604487750ee22b82575c7291a4925d63b8876f12e92b8657086f7166d2b9665b82471a692b766788cf719d633ec55f874301112b1633d8b4e957319a44f0c2650d8d030e4f080c2817b1dcc3b78ab9221a02f255cc6a30d522ae255fc64319e12af636886b094131ca433e49e19412278255bc7710ede150c38d4a098d522822558c6a90401294e5298b2e955f285469a4a1f99f6287c6a24a1994323262554cceb1a4e131c6874aa7865a0c9410482ba952b1dd43b88a7d0c062a02538c1b12405286663f84c7191127863b989e1143129860088cea943f131c68f4a1599e2131c68b49e18ee6287c5308a149183278453880611181286650f8b110bb22862543ca872402314a543c52d0a523132512c7730ede02245ab85d914492a163ba877101122d4437b8aee95071ca438047bd8eea1dbc3de4a0f8ee21dbc507898515da1bd45754a7f8e861c0a53dcc5b1a0629b629783ae941f1dc43b78a0f15d1296e296846694b3282c3654a55967629fc30a8b3494a72adc3528b2c945f1dd43b98b490d4a2af250fc775143d28b60d3819694430fd40d3863c943f287c5308b0e81871dcc3b78089018628842ed8b16945718540cb4a0d8fd21dd43b78ae10c2a2b92505c23f040128263ba877314122afc55785d9156128263ba8773141628342eb8a0894531dc43b78a831502289e37a83ae94431dcc3b780c3145128763a186208f3f1dcc3b7879f143a1a943518a5a943b1dbc3b9879f017a1a9c5434a1b9a6a06cc64c4a158bae2882507cb450dee2d1a4c5c295032d261e3548702930b1bec37c802092eb253c59986f7166123f63a188fc92a70ab40cb494f8ee21dbc56f8ae50dea2b8a49fc77100962b6c37a8ad492130f44620490780263272481c01319f523f63b7802115161be453548d7820628e2462ca2f0c2628b245fca37126a00cc44e48ab95ae21763018ada90b70f341d54851a2563212412c375069520860cf8bc6902b28e437b8a508fd3186430b80888fcf31842978d388fbf31841568d388fb7018c03289a48f9714bc1d6404396462c843018a40808321443ba877114fa27b459b80611192010c0208b1b0c0e292a3deca6d161a185458547a9934222fa3d3c147015e09ec07c46898d12174a3cfca5d22222a121cfc25d042a0c04073439d873a17041cf4797889246d23c9c4510ac6172a326c76d0c991e363b8828d0d221bb2095c14f02551e2e33480a908f91a362d785b307e10f7628185950896172a19cc145086a01a4188c5ad177204ea13ec147058e041408d41b984fe13fc2d68b8d01e9034e01483c48047199438e40218042008c013802b0b8e16f419b832d01a5008e3b8876f10ba001c04f827d00461dc43b7877316c20ccc1968c2503722d0c33c8aa9014a08f213ec7710ede0ce42e18333015603fc48481b9168602bc3d4898a8373008c2e185bd014e12da08cc22d019d02063ba8773227d00863b8876f0ee62d8442e80890672171c2de85b5066e008404d88d907ba027c0038119163246742eb8bef01062f0c04080290f4e343a08cc3dd023206e40058bde837300241ee41198b8e0ce408c85c30b6a0c9455983a304fa0d9c0a08ab303721dc43b7885d0042027c00383dd0b8e0cdc19c809b11b2008c3b98b610112281c077826d03a2020c0308a9502d228ac0ae815b0bb203145e1804906b109f6559811903721dbc3b885c7066e0ce404d88d900461dcc5b0885d167a0dbc06d84e9140e018c0e8cbf717de1b445fd41b98ee21dbc42e8021013e001c1ee85c7066e0ce404d88d90232242400f801d163228ac0dc81d106ce0c440b48adc83a3027c56241b98ede1dc42e383370672026c46c814b004202ac3b98b6109fe09fc07a8793102e1e1c3cb8803101a0f7400e8a2b003e2c6442e809f000e022422381e302321d942da8333064a06342ea838f0c9a09f4308808b03a22a5418881b9086200a45db43dd82322de41ee8ab3001e2e0a1eec02317421dc43b7877316c2022419b8333172e17643688a2b174a0634274868c84fb00bc3b8876f0b8e16f48f183f3131600cc595413984fa05fa040c1190ee21dbc42e836d09c20462010c7710ede0ce42e383370042026c46c40218232008c3b8876f0ee62d8442e83390b8616f42da8333065a03fc4848021005e) (q (ReplayFast.packedGroup 6 0x3f346179062952f17e432f91c1186a001454b83d1075a14ac22f834923c70dfc6cc4a979f6a30bc825822f152d477610b91a78da21a02878c4bf0bf22f441b691cd06e20fd421583af075614ac22f83d116c23b047df800923c5101620291a7217e131c878518b860a0cea8b7c22f046a462c8b7815ea34f101487884bf239a0fd41d7852b1fd143c64118fe8880b17e490c840523ba43c48fe8823038a469c7e450f188ba1a842638aa919d243c482f522387a244ea90ec47f08c5486e1588212a3bb10142fc9175098e208c8fe81c5234f004475e5175985e3f2262cd0871f922d761e886eb8a560eb2353c65f0bf21c94391875d0e720cea11ac23522e910162fc833f080a48741fa91cd097e486a202cbd10bf21a9c4118c551fd631648ee819b033a10148fe846308ce091412081c50906121c28f87d31d7a0fec90f46a797a2486425f836d239a196c1fa842708560eac91186a10c0a469c11f86a70d5205c40b7863503061bac5ae522387ea0eac8be91a787ea2bb47f591a71e6e472e10f81fca1e319b425f91cb014a098463e81c301d6084415890f0a443144c066521b8bf2486a357c23702bd1016411819d03362f4419f92190bf231547f58c59230a3cdc911836b0cb618ec31b81c50e82080475e829d244a0fec20286af0da61b549105225875618143038b370e0a174a911c3f5084e10ac8d383aaa4431f4c28b83d50759487e1d583af07aa0f3c28f87d2a437208c90d521d875e14ac90dd14d1f55469e62b8c5b074a0f341e88fbb234e0d62409c81323f21cd290cc1bf242f06040b651a786aa12bc8d3521587d60d62909c21702ad482e1e884890691481623181fd08fe085c34d5203807a01941d552018d5617843a086410c0a2d6431b51fd82e205b411f86b30e8218fc31c91fb889a47ca8fbc6b1047e05bc0b985e50bc20dc430287c596b20daa2d2c6b30d621d9c17886d9055e1f0c3e287c9106216943a851f383ea46e28f5c3d109160d3a563c741158d2c5e35685e10e822c5a8f1cc351b4547760ca8193052a069c58c91d1847e05c28e5c4c721de417a8dbc3d117060d3a8dac823171b0ebc25f8b8ca34307140b6519d86e20d2a8cdc42b06d52c8e0c983ab0c1a069c591518f85ca1cfa8c2c48d08c545f611f916782e245060d38192a26708fc0cb81a702e144ae1b8911387ea0daa888c65f0e6e1c8a588c1930c1a069c588510d8916118a878c28b067543be130817099230a5463ec66d014a098410a4c4187a20eaa61cc1a702d930d619e91c0985f0a9c610c1ff032a302610b8c1497a317e4595c33f238120b6595882d17a23e6c29583ad08ca0f341e8847f06b2404a5e8c5f917a2208c7c7866d181230842314c2d85ae0692610c82308fe30847ce86d1091a1ac4795823f014230a61168210984308bc34e87270c1e30560cc815e981f12242314c0990460f447c88be7867a174a5e8c4c717a22ede7c98b758a562dd2416c82d19223e6c29582a710460eb41d7810d032e13042628be6905b1bcc604882308c6119c6178c330a3e145c6078f93105a3e74368848309121ac43558f91048a1d445db8b52905b3024411846308ce147c28b8c0f1f2611fc6198c2f0bf2197c60a83ab07ee306441686cf0dae1b6434b869b0b5a1c9c10b860f03fa06741228b1e905b1bcc35886ab048a09044164c198c96066c3064c1587a20e9c5a98f90981f11fc6198c2f0bf21bcc19f91c11f3a1b4424184890d621aac7c8824506ae1d441b8883722822002604c4c7098213145e88c059f2631f429582a7075a0ebc086819717cf0f5417b833897a312fc2fc833f23820db48e6837107ea0ebc1d5852b08be2d847ce4bc3900220da5dcc37106d52ede41b83f710012eb61b8835697572c7c24185ac97431aac2ef87410c8218da5c6c3f523992e0e22f83ac96fb0f441a74b79833e0f5c3074b75875a11941e683d108fe0d648054b618da219f430085de96bf47345acc3f507552cae81e8b2b10463e625a9c36507562d361b88b47879a0d52595c4bf098e40748e6842b16563b425a2c67b03fd2d0e1eb83aa965700246d94a2f87a20d2a40bc23f102d27763a086aa905f19b40528214904714ac23348178d66119c3a085150e49202e28a8b2a837305240dc480586862772401c14722cd1e9e27c87a6873f02941cf47ff945e02223eac77323091b863b586e08dbf1dac36f411d828e047208dc14702351d3e3b3874e8ea31d9c3a8474d8ece1d32046c14b01191b763b586dc8127052c049408f8296023a07cc14901f103d60a480f481ef052407b47358ed21cd23e3c7d50f8d1e963ea87a48feb200c3fa47e390061f8a3d5c8030f551f8640587e08faf205c3eb47f190461fc23e2c8230f891fbe41787ee8b5b20142d647fd8ffe16b23fdc7fd0b591fe63fd85ac8fa31fe42d6431b8fa20c6a3e7c7cf06352d0619e90f6826f051409b4135828a04d2048c14b012104ee0a2813a8f2f163c3cb4b3d8ee6463a3c5c3430f15034e1a080d296770b5c8df408b8296022a13ec55304f922c61a188b096730cf48db4b31829e474253cc7e914f102760a9809c8137054c04d4127829e049a1aac33d06a904960a781248253053c09443c786820f1a32cc7750cb1195e3ba865686b30cf41ac4479868611e223bc34308ed11d61a1847486a7) (ReplayFast.packedGroup 6 0x84297bd22f00163682979cbd125e64be497b83d118820fd41b583ad06e214ac1a484891d814be62fc842b06d6473431d850308ae0e8a97bceb7236b14ac8da52f5897e4732979cbd10bf24bac1e6835525e218ec215922f25dd4bc632d81f503e2056a977cebd16c23b02976cf1d16c23c82975c3ab16460fd40cc836b0c76056c0fa865aa5d317e40d892a5164638540c79120a5cf48bc7c952e58a2a1192971c0091b594b862488b7ca5bf067c01e52dd9f223e74244834925b7118c96cc371097e0db296bc3ab0c0a187a969c0a716814a5e94b92d303254b561e8835b0c8649ac2f0837109f60dac1c283f50e92186a969c605252a187a968c3f50c32473425f86b2a59f1b5c5dc85dea59b0dc49355001a0023e62940c0a525014b2e7678b411c9d4b261e892a2a58f11fc5be52c589c2475c1b6844b06da49fc1c98538882f105c92c52c38cd611e423d84cd0a2a0eb41d783d107ea334c66a836b072214e2960c0271de54afe392871b05b61cfa95ec2e10e7d4aee14386eca573105c1c8836aa56f02a410952b586ee28ba959c375145d4a161c7928506d54ac68e6836d07ea0dc41d586050bbd4abe0068dc2a55b1b4458bc16d02e205cc11f8b16a55708fc0fe52a98cd64a82953c2a722394a962fc819f07ae2c8a951c3ad0a2a4a8623d847f069d4a7e0538478a53b12848d5529b89b2172a94cc4e106d94a5e1d5929587ea475a949c38f06a92e863688ba0a523004c842528f801a36c2946c0a708f54a2e0098d528a7314e429f85caa513029c93f5287804e43f2942c3f510b60d52800c2a720014a0e80781b11ddd4a067cb82a71ffd49fe335847ca4fb17e48e0527b84ae05ba8fbc35b07a249b492791f70dae0e1293cc21703f949de1ff83aaa4eb113432c52738da247da936c193032a069c14a8171047e1acc3a086190c2a49b41d7527182e649aa563c3ad032606543078515034e0a543938171158e1c7a937c5f9186949b628a871f0e4e182a935c6430bc5061e0df818702d949a67df848d1e5d499e37685f0a4cb1d6c21752638a561192930c47f08c9497e1b88348a4bb1834304819d0e692d7e25f8b5ea4b7190c30e83ad032e18243a08515052a1c9c38f525987160daa92bc38f06d54956304861d0e431c9c3a0871f8e42173438f52358366064c30292350c3d1aa6354861ca4a706dc0c9525188920d52927c51f08060eba1c2c643249649340cd819d07aa0e12926c1b50e961872925c643032a064c305860d05da06b42ad82c9070b0f3c3e987fd0db21f642ef85e102f20e12602c193098e1304262901f036e3b2c6028e4b24930f5c9205247801a3532922c37106c9490e1ff8364a4830eac30b860c980b2d0460280a51ff548fe3d5831aa47b19b45f3523b8492090c3e947e1881e1f843fe5239871e0db291bcc411f2148d61d38466a46746ac1aa85010ad2172a918c5050dd946de0048daaa1e314ac7c84ced86e211fc8d54817902e0852631c295041d317628a83ac975b1ac4355876705ea2f0c3a845db898e46dc84445a5880a0ce4012922f1f96131c5a983fd17320eb428b85db1f96131c2d24b99879a0e9c1ac847f08c1176e2ed819902b605cc91886d1218e003470445db8c1a43c42eb85db24611696379865f18320cf462e819902be056c10b822f02e648c4367876b0db2118c36b847f175a06742f1864918c6065c2d282eb0fa633b40068b98a4630cf42f28371243b48741ab522f8a560eb4232922d879a48ae23f8358a407067c1eb9203032500960128c099812208c7de922987a2489e1d5920587ea45f61b5911186e228ba604c4bf239a0fd41d783ab0a560f447de40259812208c0128fef0da21ac48fb917ca1e330648b08193032a183430781a705da1924164816d02e6179465ac6d10dae1b6469687d2804b3024379865f185208d441186a1075a0eac60c851f0a2e0fd462e836b033206748fb8371167a057c0ad876b0dae1b6410b822f02e6178c3248c63032e169417587d3029605240128b988b4b48142d24c63834e063c0b8823f0d6607ec17c8cb50fa5317660c8193032a069c0b8823f0d621b3c902860f05921692614c3cd243a0d62604c4bf09820db48e6837107ea0eac3bf9161032606540d382ed02da05cc2f285e30db2192c14a83af0a56317490f8c7d052e3eb23bfc199152e0fee0b9815a867310142fc92190672208c8fe81a7038607140c98197033e0a541fd8c630ed61b4436b86d918121dfc7e680111d811dfe0cc91c122b2000c11a815f02b608e40b98c29075a14543bf91110676049c0a980511761302619e8c3518123b02631c6b1240208fc0b9816e985306641e683d10c0a2eec2f180550bba054c19d43fb8bf247f40d38197052a064c0ce819b038a208c19f8bd123ee1dac36886d70db2318c7608c091f7e0f441d683ab0a3e145c1fd87d318fa0a747d74c0998c606740cd81990ba6056c33681731f5e2a5c14e83ad07560c6c28f851707f6200254bc3cd0c0a0d541b885e28673131c26084c521e22a5c5888339075a14ac22f834f1f690ce61ea83d12116330c7da852b075e11942468f63013e0ce4825866d04c230a219cc2a7040204340cb824506712c4626385f9067a174c33692250da22d841d683ab08be0fd43408c0916212d861e6835906aa11fc1b88b60a44b))) (q (ReplayFast.packedGroup 6 0x12243414ca383320f443038605210e422c36885e10cfe05cc9094c9f835e1fb458886f30326065c0cd819d052a003c991817302ce08fc1248247048634441d583ad07ea14ac1b582af06e220bc3e1834b1946327c3e44d1187a21814688836b06e220bc2f19050a64706640ad5321848e07f298fc6d10cfd4c762fc865f17a247040028b83263705cc0c9819702ce066414a823f048e456410a8f53263347ac82553179886311c3e451bb848e059a588c7ed035e46ec58883ad0a5617e419e85d30cda2e0c0b98167048e3e92989c6d124012c461e6835908fe48bc58852ffa5e207d41aa92ef88a646e28ddcb8302c246ec0f392eb8326066497f51bb8bf24bac2fc83cd06aa4bc431d842b186a48bc00792ee970747540ad47ed8bf20e941608b8323761fb40c3818515662c5e0e1816f262e05740ad8b1704460b7433691bf0676174c2df85c9029e054c0019312a62f2acc0c291c1000605740ad823505ba46fc19d93158b7e17240a7815326270fb402952e7833e064a3f6cbb70bf20cfc2e9866d24521fb28ddcb830bf21a8461a923d25ce4a140c381851566070c0b7815d02b60b7414091bb067608f40a8814d0b8a027c656c4eb01d12e0e4ee92e7195a2e0a973d28525cd4c461eb83d11cb5486e2448f4a96470f5c1e88e48962f05740ad828105ba08f419d809f02a216fc0a785c50966032a19cc66d0452486a160c339105906be0d782c1162e2c8c0d389dd206a004c85b530b83e21962591c1a71646004c4ee930b201e4ad46d8530b93ba17e491e92259ffe48766178f969647069c4ee9265203506be0d38b17058206bc591801313ba47f60068db496472c8c9194f15a4f20572591d22f1f9513161179302835f069c58b89dd058206bc2628013098e208c2fc8f9107a247ac5918f2b033245642318b1989123e723f0c00d1b5513161608b17035e069c58c8b831812344c2958823075a130426287e0981331041d78b998a563ed25c1c9dd176d2c660d389dd03624b8a0d7c5f9034e0cf40d784c716a60fd45cc863b164606640ad85eb243906be91785f9186a48f40d389dd1f2606bc0d48c4718863e949128247040207f414a818f052e086c58c8b230636130426283d5079e200258bc2c1034e2e0c58b930b0bf2302400993091e2a2c568fe816d02e62c54987cc41261b00346e94c09a16a3024842530ba1ba42dc959909ca2bf457c2994b1587ea0d7458a5309a1364ad46fc53079e264acc7774f15a01e4acc8194c09a60a378258bc2c117062c5c85b8fe11812004c81a4c09858242dc0088f1518122d04746819f032a0a541538c7d20e930260528c2f20e92c5e19e82c11706069c9528c0900222c5c00992dca5f3002c6e152f39d163c4c97480a516812c5e2fc91c10ba619b49748b170da23f8c6179076a5d33f7c6179072a5bb393c7cb8ecf168202946178ffe981317e419e81a7216a3f1c604901b226a4ab68a6905ca4cb002c6f04c098bf22c5c8e086d121712e0e5c18c092466131c4118fe925663ef2919cfcb16ba4222604cb830b4a20b491780131f952e0e6048339105a06c45c18823002634528f9c3771b3d345662c8fb5260a36625c1c4c70982131462c8b830a560eb41d787e187aa0f441e78cbf19861f825c1cfb523c60f445c1834898130ce4604882c9a27002c6cc4c09867a17e40d383a51812344c1fa863b25e20d5c1aa856908a60fc48dc81f72231344e91783ab079a0d6423f8b1188c617e419e91c1098e2c447e44c098bf20cf42e9866d034e0e946048355079a0eac9748b2307ea0fa40cc863b23e6056a604c5f925e218ec31c844b24c90b060d382c113ba302468a8d131a2e40d40d88f15246648a484e5233a4ae48e41c78419085248ca68ad285067e17e42e9866d034e3454914904f226a3ee268ac9dd201e0f446208b2307ea066431d836b0bd6056a604c2c11a2a3022941c44d06d530269428c08a32f48a48094d15834e27749428cad0362277419f85f90ba64a1465692290cda17e468891cd0c7e12fc3a088230d66091c7d14d1187ea10ac1d7852b1d6d32b619f85f90ba619b45e887ed07a20eb429592dc93bb06140b647ed9ff20da66178f9085834bcc1b482c10aeb40d40058dfa85834bcc1b48d1521ba34440d3816d02e205cc0c081830aea0f44160909c8aeb069c0b8823f02da05cc37983ad075630642bc83f506d647341b884bf0bca2b1c35986d9033a0be4278d1970ea10b0668b8d151a22344c1e683d5079e2d843bf835906aa438c0ca8509095a0dc41c582ed0b9617942f185750db21b5c0ed87d305820a5c8dd825b20e90da60d385f917a213240b081b109e24be49418f131e2e310436883f506d218fc25f89dc89e34bac1e6835525e218ec2158f1316c23c5a264cbd10bf2132495683d118820fd41b591cd0c7618fc1b884bf0c821d041a486ab23fa182433a903689932f442fc833f06b61bcc97585d3079a0f541e7866d06aa4bc431d863907ea1d041d792fd02e247f411f85770d5a1dac27884c90fda1fac3f887d10a6630bc65652fda06e2d8481952ada01e426c956909ea5e74bf401292f2a60b0dfc517530382be084c0cc8aa0a60306640ad92ff82be0a240c64025804a101297ec33925e74bcc41652f78756118c1fa84bf22d14bce0d881a725e64bdc60452fb845e) (q (ReplayFast.packedGroup 6 0x128411e4cb5814e11ec23f84a1234e410c74a81b116823c823f7cb19152e009433582950fde32d482980a9098a4adc10a90a5042e08fc36886b10d0212fc23f8478996b2c646908cb4958f2b1c0c94cb5875a145414a8a97004a32d40c9819902be029c697c66b08f649fc24e84a1097e4af438f87410d561acc368823f221641f265ac3ab075a15e428a8c19052a2a5c012818f05da4584307860d0e4e154416486490e3e1d04053866b08f649fc25084bf196a1aaa690cb19152e00941e683d70efe2d841ac81930942069c74a8d331a5e41f4054918b1682410c0d892ec8fdf2a5c1538fbd054e2a5c0128d2107560eb41fa85790fde2b1c0c9819f1c82029c8eb8b411f96100475f4ac7875a14540c78ac7191b12fc94447ef98320a7414b82a7052a11743f78199031e056c0b9881fa3763e6a3f7c5150de6458430787270aa21c7c29987410fde1fd440f87350da21ab41238241191a0c6a690c3cd16c20d642508fee96332a5c6908d23004a19ac1a190fb21460f441d685151fd22c640cb8195034e067c74991fd20f602a48c58007207a009c0d88f1ca3fb44d410091d120792c661538b1920f5462e0b681710306462a87dd0fb23f948060f2815aa3fb2a5c6908d23004a19ac0c981970332067c14a815b02be3a4c1448fe9054e41ec054821516823c748c5800f207943ee54b8d211a4600940d390fb032a06640cf815b02be3a4c1448fe9185e41ec0548b411e3a06c481e91fd02e143ee0d38a971a42348c012866b06860a540c78fe9185e41ec0549303042a08b400382231f0a47f481e81b11e3a009c87d8e92a3fb05b48c5c181223145ee0cc815f042e0f34303917186b211fc341511981520ce48b850f58cd60d0c2508357071a0e2c59e85390d2e11d439b929aa1c7003c77a50dd9f3a0a9c8024e299e6e0a9c7ac4d318b3a05021fdc19907f534b6009904a994730540ca4c9f80263baa5e0c66b0ba52efe1a18e490f123b225d5c0112015131605484c496bf07b40d24b1981524a8258bd29518812a5e01285db8bf243d204ad119012a06322bac2471dc64b4c73141af85160a040a080e6830f002c6f34025835e00940c385db21ba2a5c2ba4b1585ba079419d4a97830a2e0a2edc187004a06bc0c9819703320a542ed903502b605cc0b3823f048e20bc83a45db830e00940d78193032e176c84e93051bf5176e6fd85db001a42da2edc77f07560fd40cc815f239a12fc93990e3045e41d41538fe0830f00940d781870326065c0cc829502b605cc0b3800b047e091c264c82f1b85090e00990b8830f17e401283a5048613242ed8187030a2acc58b89dc902f38a42488e8e8bb7403c62083f51b6228bc1b8837706d6406a041c08325bd132612185f9004a06bc26481730326176c40b8a97163231049828de1162a10040e2930696332a5c8428b15261e10040e28eee952f4c2485a481797a21fb45d5909f260a37f23f6d2292135176e819900f07a231041fa85db104a406a2edc5f917a2473481b84bf262513260d78b82882f1c9438e85652579090e01281af04864a140c98197033213240ad8185251d090e01281af102e065c20b84c9002206640ad815f05124bfc0b9819f067a17e461a85d30cda2d7c90c8243163208f42ed87ed20e5176e54b83ab07ea18ec0e28f170bb635c25afc19902b605cc819903725fa1b441d5920106ba1792264c33d0bf23f1c15392ac882f065c14a819902b6057c14492ff033e0cf42fc8bd10992105c2e981e70cda4bac12181c501362c6411e832d06560b8416f8b5f1d163a3c5d5d2730da212fc9584b5f882e01641e683eb075a0eac28a83f50e3e47341b5875b0a06172a58cc237105a0a9c6588caf06752c465e08bbf067520b66298c510675205e0d78192900f201c32647ed9d16068c0af821703fe0a9c7ef42438bf2070c8bd4025835e090c3f68025002648cc19f8193033a067c0cd819902b6057c007817302ce091c40b882d07a231041a7834b075a12242408485086e147c6968d31247520b67398ef3250e414a40bc22f0476414c8f58f5a8fdb00949178193032e066414a815b02e646ec0b3823f105e3eb2353c6590be1009601286a70fda064c0cc815b030a404c95a8db48fdb009435385a51706061480983d116be208c7cd440585ba334c80989dd02de079420246a7a50a16940c9819902b606148fe45a599de33c480f818513ba056c0ae816f03ca0b74202c2812315009641685a5004a101491945db8da20dec2f24405880a4acc2d280250bb6208c7de42c18da21792121c24300260b021fbc65f0d2a1c8a160c243035e0b043f684c70bf2064c0cb88230332066c0ce815b030a062c0c4923707ea0ff41fb9117052a131c41185f902be085c3538b11163219b42e98005102d2c666d492b51ff12c464118463053a07f412084670a2e2c6463b8c7517564052353c4670a2a30c435347eda45e064c0cc815b030a1f0e0068d92848706bc3f682430f862c442fc8c9f0016373c9118de6993f064c0cc865f2382001498d815a962317e419f85d30cda2f440c9819902b605cc0b3800b048e37249118dbc8f8717e491e9285032606640ad8173237609260058dbe84872c443f681af0de64c7464f8193032e06640cd819d19460eb4295815b02e6059c124824704860abc3e193169a23) (ReplayFast.packedGroup 6 0x13041e88c7518ee0e148084d219a5e356c1ff8d210332056c0af8c2f02e6085c7cc81fd03fe190c2f0818f0d4a18726adcc4121e20eba697c1b32642064c8dd8217033205cc0ab4d21a49e064c8b0924107a20e9c63a901117af119c260838497a7446c0ad4bc78b3610b22d2c37106d9132628380fe8433009420282190b4a2f1c0cc819f02b605cc0c28bd317ae132496e4bd3a45e4a145e98d0d8f863e4a627cffb180b00346d44bc78c2206540c981a7036649044ee83cd06b20d5423f838f2502301423145a584320094202833d000e16940cc819f02b605cc0c28bc717ae306c264c1b3032e059c0058295047e132260dce4f004e3b3a5ebcc2f1f2e06cc8dd4bc7a45e4a145e38bd38026344a5e3ce33004e3aca2d2c4050c22064c0d381b3248227741e683d706aa0dc41c792cb180a48bc9218f928433009420282190b4a2f4c0cc819b033e06740ad8173178e4bcc321877f0bc2496c926860907560eb43b586d90dae063c2a8840307f21f4c0a281470212313a5e3c33d245e493c5e383ab075a0ffc1fc8517178a190c93585e1249a0dc43b586d90dae0d5c3e9847f25ee310a5e9c5a500020864012833d0c221bcc3509161032a064c14a81a7036606d40d69241079a0f5c1ea835906aa11fc1b88bc717a6190c9358b610bbe182c0b986d905921cd40ae882b042e44dc58f81470172306a5e9d0731d1640cc6868d0f014245bc8de85af167215ac38f876304b605c25e3c3cd06aa0dc41ac847f245e118c23283a7152e2f160528faa975f0b2458c45a584320094202833d000e16940cc819f02be056c0b98baf004e2f149178e8b1cc2190c2f0822f0da23a3a5e2ce351c7e08bc32185e10da2390a5d7cbaf245e3c4c77086430bc208bc3688f16975f3ad475e822f0c8617843688ec08b4b0cf40038219004a064c92083d70b4a009c5d7922f1d1639845b0866d260608bc7474baf9c6a38fc336930316c208bc72145a58326490420285a51e263b845b0866d260608bc78b45a5879a0d541b8835908fe1014917846308ca3af41d38a96843300940fc8c2f043206640cf853302be085c0ff818f25ae0fd41ff8e3f25d2315c62d8fc9239a0dac25f84d509ce0e2c23185cb08fe485210cc33d0b4a001c01286f3032649041e6835506e20d6423f83d5035a06cc0d38195053a0a5c8b08c2f013e08647ef8c4f0c862d842ef860b0db22c6639a91f92365086614e829703f2118c23284c1074e2a5c8008e2918aa05c490f823f043207f254bc6430bbe1a8c30d45a5804a2a5c2d28c2f033e14cc71f4a97804a1694617834522c2064c92083cd07ae0d6423f8e3d1c7e2ebc9278463098e1fbe260924a8b4b30bc20286f3004e3aec5e98bd71d7a493c3218533032a18343058297079a0f541e78b6106b21cd423f882908c61304400453383321dfc0af925b042e063c0ff4405880e06dc0edd2d7032500f601e8019069500960ed85330fde2a5c012866b080a003c0ca8199033e057c0ad818b031208242d28b19075a14545e38bc501520ce4117822d08f649fc28080ff097a16fc1cf833a978b41848298dc706ee2f125e3cb1907560fd41a1836b06e22f140548007258611fc1a492c11ce52f1651790528b4b1fbc0078a97004a0d0c1d2846b0b4a02a40038d2f1ab6009c85145a580264182202c1db0a661fbc54b8025068610142d28195032e067c0d389dd2006394c05480070022009c7694ac7830a05ba202c197034e27748018c8f192602a496241db952e2b1c83d8ac703b614cc83e87ef152e00942d2840507a231041d68401020a2f1c14a8bc521452f1e0cf803e958f14cc83e8a97004a2b1c0078b1907560fd41b583710696002c6eb4b1986860f5c1e890531ce643ec7794ac78a6641f43f78a97004a465c58c8bc7033e2b1a5e3c295068619ac2e983a51a422f16053866b0686001c0138e65178a2f1c72992b7044608540c289dd24024462690d1d7165e138429f836d072210c20edc5330fde175454b8025068611743798d2103b6003c7d68e411d7e43ee05490f69a433e6c0c28ab313ba05bc0ad8d2102b941f63f785d5152e00941d2846b20fa43ec0cf83d7075a041401f50fb874a11ac697801121464b4c6adc00d1ab5428e0068d749a5f34bc2d2507d88ba1bcc0ed8fad1f963904054801116823afa0edc19f07ae0eac0ed83ac903f17b434d47f389420d62299c7ef152e14cc0ca8197185e06640d3815f13ba085c7cd824703f51a9e0cf81948a671fbc2ea8a97004a117437982a70d4e0eac1d681db0332063c0ad8173030a207a0edc5790326183c306855103b610e4299864d10121fca353c3cd07a23ef40fc928506b20d5425084a3072a41f40ad815d05ba08f4197828d0d4d41f60c28f9b20f7004c697c00b1bc9348618282dd03ca0a0462f833a880b3354809818502b610140ae446b8686495c91c838f0b2a0d5c1aa846b093a11241f88b4108612c661e683d116320614559815b02ba4a4c2024b1987a2404c1c78b468fdf2c643f74cd3941605c265ac22d256d2c661e883ad004a029c28a92a88fdf2a5c01283430fde065c0ca81a70332067c6108b1919a633548298e730152462c0039013004e06c47794b19834e2c6454b80250cd634840af815b075a085c1448515196a05c4053866b1a5e11ec16a82030946))))) (q (q (q (ReplayFast.packedGroup 6 0x326281fc48908c14046054847ca0032acc6124e8f832e1fa41d74e3f95ea289c5794e2981ca01fa6adc985032d349e8fc87f89a4320243d04c2998520eaa68acc3b195529be96c85e494ab29bc3ba87730ede2952547c613151d34464c28194993b31648e64c25993a002c5d44c1f993a35141238cbc94cf299c68d848b1849299e2448491183d298e5338a6298cf32e41538c6699d713a48e64a678eea1dbc5338a6a99a713a41b64ccb9a3a1d0c68f4a678c26299a664cd2b0e86349a661c2a9224132fe8778c92992b13a43654c5981ca01f262ac1b703662f7a514d1ef145233ea462c7750ede231261fc01319092a4e1d0835494ef145414a871e8f7b0e843de4a738da233da537c7e90eea1dcc3b78a8d0c262a4a526cd0319be0dd46634a4b99f633741ba8d2a9467184c53b48c5949623145194a4b8fd21dd43b78a4b0c2a29323dec7750ede1ef43f48a6f0c2629ca61dc2a904012e5e675800d172d0c6614386ee8297052c3fe87fb0ef6481c048831901f10496092812905be0332604c5b90b62143428391c2978b15842a54bbf80ea0fe25a9c09f23c1279e33680a1045a084a482c2e30349186e0f586588aeb279c080897288d707340e781e702dd0fe6185814084830a3c07f41b58a1214048b441678c86183204ac095004a101410c8343036a059c0d981db07fe3bac7da9135209602a4003802725ce39b20b3d00b07fe059c0ed41b5812a0864012929702cf10140d981672482067c5df416787ae2efa04ac2190cd6009404a81db07fe101c0da8193032e06640cf829502b605cc12081672376002c11f910b1b7d09067658e4b16823e4c0548c2f1ff506d601282190c220e942358025012a076c20382190cd6064c0cb8199033e0a540ad8173036a059c11f910b0aea1dfc92d41b5812a00940c9819f032e076c20382190cd6090492d90011da239440548b40812b0fe401281b70366086404a83ff1d963e4c6178ffb01522d04725819f2491025601282190cd60fe404a81ad036a06cc30883a5075e0eac28a83cd07aa0f3c1ac83550fe611fc24b849d09460e54262917b032a458414a8bc502ba057c0c580ff231e1c7c3a0861b0c021a0c33e82c304f21b4c5e3890502921f4c2bb852516a63e4a5e2c217257a1a0c38f860116c31d0430d44c5a042100e0068db6812b06dc0d981a704820eac92083f507fe06640cf8ecb02b6057c725828901290fe61d28219004a184423581b70366069c33586f30d4209041d59241075a0fd420183f90c2e18643f48199033e1454304815b02be15440b9828916c213145e28bd7012a39425ebc6d10bc12f163048769207e497464a926b0bc220a427d8800898b19ac87a84c504720c8c0a7814d0b6e30c415a87630eed2d863508bdd1da243d42f086d11da909061e683d70fe609045b0819522f61dfc81f4b61879a0d6423f87f3052a2d8405492b71682085c72891a71ca92d868008b6121b9090676a8b611da108661208219170706144ee81a717050e1603f807903d307a404e4219804a0e1410c8c4107ea0ffc5e2917d24c92f168be901a84330e1410c900f0d67002c6e94385804a0e141e88c4123d60eb41ff85150a561acc0c9819703320a5492a86032452057c10b8d111e6245647e646b3870a0f4401283ad0a5631041ff81b3240a3e4a1c2c02504320e140c992d707fe1acc54bd00b0fdb002c6e746b3804a0e140c992d707ea08648e684bf10463e44260c00b1b2d0e1601282190366356c1fa83ff2016473425f88231f21090610c802504821acc1c283d118820ffc260925b0fd9130662083ff0fda4c142608de08fdb1fb485a43858d66009410c82412136332c6648643152e187c92d83f507fe100c1c292cf21092a5e6648ccb0fde42141ff930e8fdf069c0b8816d047e05cc96892d507551ace01282190482101435983d118820ffc3f7925b0326065c85a8fdf1e26067c153833f1d164a1c83946b3a136403c3598643036643fa3f7c1b320664c146d846b3a136332c664900f0c8606cc30f925b08060e1436b85e102ea374a260d2d1034e4742120c2190982009412086b307560eb41ff852b1a291ace1e886b307a2493c1ff83a718b232fc6618bd68d6730241d7852b0d5300346cb424184821aa40cf8025080a0cfc35992d707ea473425f88230fde496c71f8fbb1d7a3eac01391eb000e028479b47ef87a23eec61d8c3f23ed1ace0d3816d02e205cc11f92d1075618141e883af0c3614ac3b38fbb18764b52354c025249e064c0ca916124820a541e886a90d660ffc1d38c59197e1fbc23346b3875e14ac63e8fa28d5300940c9924107a249b425f91cd06da0fd41b883af152e14ac7dd4241804a090435986a9032e4b5c15383ff18b23ed41e8925a8d6709040ca82a717890906012924f19a6066c0ce86a9032e4b5c14a829d054e0fd41fc91cd097e118c233854d0a2a0e9c92a925b0eda184c7dd8c550d66120412087d299a700940c9819524da069c92082a7097e05b41e8836d02e64b347dd4c77a482064a63ac00d1aa12f16012819324da490426383d11f691aa60d3818f19a5130601282191a4213040d98197052a064c0cc815b02e6059c11f86a9075a496c2958fab178a461a354c1b30326181435492348983356c1ff84c11f323e449828d928983493c2958823075a) (q (ReplayFast.packedGroup 6 0x321434c816f0fdf085c0fe826119551f163ba876f0b9a18dc68286430bbe022436887431a0e197c685474b8d620fd466f84430eea1dbc2de85b5065a0c943a585cd0cca19a433386371a160adc2a28d0524e21de23a5c7730ede1b1c009826d19091ac666f84430baa1dd43b987710ede171c2e185b50d6210b4682864301122c2c59a8859166e0e643a587c50b9a1fbc68486c5097e0d923f7c6a306c91f162e98c3513151d2e6828d0b0bfe1d0c39485d31a12197468346b199be2bec3588d0b002632140e28171047e098468a46b18bf2471461f44438eea1dbc2e385b5012a110c35885f90c7218dc0d383f5085e471452588508d63025416885c70b6a10b43a584430d6229540d387750ee61dc43218b5b24b6181c0c9474b812a289467846b199be0dec5c744438e9602561b88443012a1ac43e28d0a8d630f341aa8b2082c70db425f84e90d62351204ac371012a1dd43b785f90c720db425f911707ea069c0b18a4b142633fa04ac163012a345c539837106d60fd41b684bf188230a466a409585a20dc43219113012a46c42f081a702e605b40d987ef193129ce1b882d11a0a444c32191b10bc2069c0d9817302da32120b1c66b14ee0b441b88a73012a009468240958c86444c1b691b10bc212fc0d381730d6205b40b18c8518820252539c66b14ee02fc53986431a6929de19f916a94e70cfc33580bf05a20dc42f085d302e617e469a91132362069c0d9907a949b29c45f94a4b8ee21dbc0cb8a77075d284e3b8876f032e1b0653b84668c67145438f42d18c660b445268443184a14543b8876f0e3e1b043f7c66513d11b06196832504120ad464c91030da245f2319c2d106e20dac1fa833f149a145422185c70b6a1b040d38a4b086218cc2e987ef1a162f444c5c66514251fbe3b8876f0fde262c38f47ef86e21fba525c6c1034e0b441b8836b07ea110c2158a4b1a16076c69c4a4b8ee2293428a876f0e3e0a5451686c185a20dc41b585c70b6a292c360843094970b441b8836b07ea110c3ba876f0c7217e468587ef97520dfc1d58b4719b91b06168817106e20dac1fa836d088610ac36084e104c22a1a360c33f0eca342c5b785ff1a72174c0ed86c10fde3512511c5bd065a009c09442d18e961dbc16886650ee61b1c5118ab9150d288e3b9876f05a21d2c33291048e97110c67d837b175117769088a2285a3175c044844306e217541688a4b1a8a46ac36886a308fe350490884631a3d0b4652685150bae02243b8876f0e3e0a54168865f0cda2a9436886a509f7080465c437994e633d2168c771149a14543b7871f052a175c04487730e362a9436886a505a233d434c8217220607ec65442d18bf22a941bd83790bae1b6452684fb06e2175416883550bb90b46044857b0eca0f346638b691a0a182460c860d0e96154416887d2998f0eac1ff8b9c954b455467b4a878ee21dbc2de85b5065a151c8bc871e949b175c22183710baa2a9430483cd06aa2c8452683af07ea0dac2ee4a4d8baa0dc41e683550eea1dc45a88a4d198e0d1c59f836d097e11a45438cfe954b0dc455283cd0c0e0d548c58b5787a2064c1d789890fd23352590cd0b07a23372552c3ad0886342c2eb83710b8e16f459083ed235611fc5528d072422119467f4aa588fe1dcc3b786730da219dc68486650d8e1b1425f8aa508c233fa552c7750ee21dbc199832d08d2128c38f8aa5040608f2590c4431a16175c1b885d50eea1dcc3b88b2106aa2934663836d097e2a1c67f866b017e11a434b8a1394263422543c7730ee2118481f847f22a6341a221ca870886022437a86f30b7a16d419683250a960aec5424ad98e8634ca484c90918992a1e22186f30eea1dc42de85b515b215145438b5096ab2dac09b4ad988860dc4304860b253217543bf85dc8887110c5aa85d70c86180c394860122c21bdc37a8b570de60cb41928ad922060ada56cc6f30ee6171c2de85b515b245bc1f692110a89458637985c70b7a16d4196832500960fb45ab910324220adc2a2916096af295c6994b558886175c37983710ee61dc42e385bd0b6a2d5c3218605164e0fb48d591970a8a2d542948d111a2d465e23f85c70b7a1dc43b98b2707da484433e8d331a231dd43b783ab075a0fd44c28a2d0c792d5e321860f079a0f441aa8cd514af34444c4c7750ede064c51083ae8887462c5b485d708861bcc1b887730ede1d942e385bd0b6a4744301872d0e5e1ca430091971a0e295c025921123560fc467f854508fe00bc0278b57131214b4290811d08c6459427787f8a3a3175c37983710ee61dc42de85b5235611fc33e8d07242215145aa898506aa0f34307819902be440c10b81ff1955465e37a87291a0e484467f92612355462e663837f171d461e1548196a2fb325c1048d4094a71dc43b78a52944b0dec5ce4a239576347a509c6d11a0d1de65098779130a2892509c7750ee61dc451189850dea2be457e85d91425288e3b88a8522de176451186f7142145be3b9877116aa1bdc57851618ee61dbc5ab898515fd446e19683250575446619b832502de072a569c9850ee21dbc56986f515a143fe3ba876f066e0c940e581c9084a18da011c32d064a0ad401150fb8da21aaa55bc66b156d43d6270847ca1e3483c0b750dd8eea1dbc20e8636a1472fdc0088cf4a0fb0f341a5507b82da) (ReplayFast.packedGroup 6 0x170c1d385291a1e02fc1d186f30eea1dbc9088d250e5200846648d230c7a069c319446f8eea23f40d3876f149a058423787e721d218f41fa8a9f14f634aa47ec46f0fce2a7c6958a73032d1f9e54f8a4d0fce069c0098cfb12a631223f3c5bd153e16d42a58a4d154e171c3ba87730bde170c1cd81610f9a1f9c308842d0bfe1e145f383b90cd223f40098a2891fb18443f491db11fa44a23f3c5bd153e16d42a58a4d154e1dd43e687710ede240c1fa863d0fce34e43ef8a8515e618041d64903955e293454f8902955f1f345268a9f0b7a16d42a58aa70ee21dbc55782ad0a5e38fa557c00b16fd2a7e1048a4c952733ec0068ba894e70ab462d4a4d949a11bc5cb4a4d95662c0463f47ef98aa29323e6ca930f9a11bc53947cd8fde341454f8d0308862a4c3e68cab154b49ac0b98aa382de29f611f8f148f9b1f348818d068f9b1fbc6828a9f1a06190c2218a9324d6177c0b986d102de342411f87cd02ba49e465547ef95261fbc539cab31a051fbe3ba876f14e618e42fc8d0b088617345498171047e05b40b985e50fde34243e68d148fdf08fc54987730ee21b4468387ef0d3129ce5398a7714fa342a539c1a714e619b46558197054e3132539ca731a152a7e5598a93990a002c5c74a8f8ee61dbc64a4a8795e604044c14a7d834e29ce0cb82ad1899299e516863894c7181440a40438eea1dc40214a57866e0ccc196832507ae0f445dd4a5384c2039a521ca431497184c1d54a458ee61dc459386031489289e8cf87fa944b2ee41a64a1f89120d3250bd295075d283e3b9876f19b5278601087750ee22a3c540498b811218040104989842e11fc34f4907811200843218aea919300ac03f485d8ee61dbc4f048558ede16f42da832d064a1bcc29682ad0a920aec57a8a2b150921460db81968f7b1bd44ed4785941a298a3a5c02907ca0f1a358c60510b90f3e1d1836c835b1dd43b885c70b6a0cdc1928431039e29543218089166e29f451381ad18aa216c58d83cf07aa0f5c30388c501362324047878502da47e40aa8aa30cee0b3439a44b58e661f4a237c5d50b8e170c35884b508de1d2c42887bd0ede1dd431b85f90c7a069c42a80110c66300242ac76f0eea18dc2fc863d034e0714319890690a312d435885d507ea216c2e385c315251d2e25a85d50b8e170c3a587bd879a2a4a3a5c46f0d621dd43b7874b0c6e17e46888cfa8e972d6435846339ab60eb2237c5c70b6a10b423784b50d62110c2ea87750b860e841aa83cd0c661d2c58746338eea1dc455f8cf116262c2c39487e924b6476a237c5d50b8e170c1d0846f096a1ac45a3863319e91d2e32183ff161518ce3ba876f07560fd41ff8d331a2218dc2fc8d40896b1ac423784430baa1dd43b985c70b8616f41f68399096a12fc3198cd907a22c140258b070c861a8c6998d3d16b246ba319c5c70b7a0fb42e185d5073218cc3de87710ede2d5c28a8195052a261438f8b20896b110c2e385bd07da170c2ea839908de1ac425a88510c660f44662874b0f7b1dd43b887bc8e972d5c1d383648c671dd43b98771160a2c2458386330cee176451f874b153d21461a185c30b8e17541cc8337065a0c9467a8cd907a218cc0088a3f17ee069401380070152319c15a8ac8896b170c2e385d5073216f419b832d096612d467a8cd907a221543198011160628fc5fb8a67034a1f1604f90f6896b170c2e385d5073212d4673920b198912d61b284b5145e333225ac7730ee2119c23183a7161219d4583446f888617543ba87710b8e170c2de846f096a48441f683990c661ef63028607162518ce3ba8771160a180c58444b58ee61dc422186b108de18cc34b847f096a46a41368abb19ce004c64444b588861ac423786330ee61dc434b9103096917762638462896b18cc23f85d50eea1dc42e385c30b6a1f1421685dd0a66190c25a8b371616181c1cc8351163514ce68b8aaf08c512d62e185bd07fe32a429991e9096917762de85b5065a0c942a282b70f7a2b741ff85dc8f8b1dd43b785bd0b6a0cb419287c507ea18f488b81a70bf2151415b819710a2261468888598c0a2a12428cd1f143e118a3e2c7bd0bf2294a3dec5b50b8613ac3ba8771065a0c9415b83ab0c0a181c1d78b4b15f2261450f46338eea1dc43b785c30b6a0cb419285cd0cba197c330866309d60adc31986370c720fd40d383ab075e065c3028607130a287c5a546338b7a16d42a285d50b8e10b456e85dd0c860ffc9218ae1143d17762da85c309d61772237c4430eea1dbc2e385c30b7a16d4196832508de173432e865f0cc2198c2758545056e064c0d38639085a1ef42eecaaf141e34e2237c6b108861dcc3b886970bba0d0c90885d30ee21dbc2e385b5032606540d382950c6610b42ff87bd0e3e335423792c88c671dd43b785f914ae18f45908b588bbb1dcc3b8869708fe1ac422187750ede18cc52b8193032a26240d382950a2a18f438f83f519f60eac1b28b210bba287a319c7730ee21a5c23f86b10886171c2da842d0f7a345c0ca82950c6633541a4c3d1069118ce3b987710d2e11fc3b7833d0ba617fc31984648f7b17542e385c30326069c3de474b82aa285a358c44319be1d2c68486b107ea1f144288d050eea1dbc31e8013190a00440e28be890a3110c3b987710c8649ac04485df02e61a9436880131a0e))) (q (ReplayFast.packedGroup 6 0x1dc48818d3d0e5211bc5a891570782001a237c61100821dc419b83250c8618543098cc91566072c54083bd151107ee30880410ede0cdc192804b07660edc59987e91516440c0e581d79566241a0d6c095035a0ee454141ad865a0c9415b80950ee61dc43b781ad0d8a075c34c821703f632ec168c2a903fd07ee3b787730d8a18440208341066e0ccc19284f70e86012c0fd826f039625d4103c3b30ba507ee02083410ede174c1db8af505522acc65941ad8ee61dc40d681d70d2e1a6423f8217012a0b4410382a903f5081e2e185b51976329427b9211040e32ca168c0950eea1dcc0fd82a9197613dc3a18cb31316497c2f74207810213aa0fdc09514fe07fc65d41d7812a34f48f28a7e835b1dcc3b786c7047e06b48f284fa835b1dcc1968325056e18443b885bd0b6a0cdc34b847f141e072c88381ad0a920ee453241ada20e184455d90e682c701042fd90dc817f178c1fd860c812b2a4c04a90011a55025605f85cd012a058c8818d410da221746a24163812a010405f85fb1a72190c04485cd0ee61dc465e81631a8a1b443528d4124f21a6204ac041017e17ec69c86430129058e05f85cd13d102fe02090dd1a72190c0d68163017e347c10381fb042e075c2f0817302b907ee65e81fd047e2a3a0ebcd410eea1dc42e185bd0cee19e43058609167e1dfc2594163835a32f402090dd1a72190c0448d4503ae058c35186a505a207ec68f42d180820d048f841fb8ee61dc4231898903f9058e0d6804121ba34e43218337064a177c1b8836b02c6107c11f8c1f039e05c20ebcd45065a0c940d682b70082437469c86430eea1dcc6a086d107722bda0d6c04121ba34e432183410ba6198c3348d411a8a1b4404ac5df06e20dac889841f236206dc60040438796473428a914280831f3402081fb08de171c2de804307da0f340eb83aa808701040fd846f00862c843e68c6f0b7a16d42a5922f185e347c65e80a909c219bc23e4043808207ec04a8043035a0b4204ac041012a06b40fd804106e20b461a58cdc835b01040fd83590b7a0cb40d6819902be067c5e687b9018e049a0ebcc6f07ea48bc8eb8d1e835b01040fd846f010234ac3e687750ede18343218d39032628841d54043808207ec3ba877306e20b442f78d2a80832164484846f067e1f342de85b5066e0ccc1968325000e010401381a5035a0f5c0eb8a5706b215d42a38b110a56010a2bac46f0b860ccc27091d7094601c407f80e8835b11bc19f8909000e010446285d3128e0cdc1968027034a288c42c804b0f9a1dd40d691d7165e01c438c8575176631840cf8a42835b11bc484833f000e010446289e9128e0cdc1968027034a216402587cd0eea16f42da8547008643cc521819f035923163b8876f0b7a16d41968325127d01064a38040835b1f3410c8bca80832424237833f000e21643b8876f0b8e16f42da8337065a0c9421881cf23ae08242a380410e3e0ad465f804b0c2a184c53a860113c1010623785c70b6a10c48eb8337064a073c42c87710ede16f419682090a8e00b438f82b5118a011465f802d064a16d40a08337039e171c218804b120601040d648c58b7a11bc2e385b50862475c2a391cd09d221643e68043118a14ac50b4859921225bc42c846f0b8e1f342da843112e247348eb84e904322fea4b7c5c70b7a0fb41f8896f225925c623785c70f9a16d42188971239a475c27482191a69293e04d8050949b123423249098ee21dbc2de85b5065a0c9405380a5121128ce2c482fb238d278e17d875092e3101c42d409583f611bc3ba87730bde2c1c04a8d2a92df171c2da8b41128e10c2455c96f13c6040456a45758eea1dc451488ab0eea1dc42ba860313ca04044b84a29946e24e40808992942f1f3410c8d1c932b24344ca81051321251e23787710ede16f42da832d064a29dc49fc66d0cd6242615a85470e3d06b63e681ad17be2acc5f749038f9a1dd43f484070c26240c5ec89a7128e0e9c0808e8e92071dd43f48a32918b0cdc19281cf0b8e16d421887cd17b2318420381b7152a231247ec063075521662e385bd07e22d041f647ad823a022c3bd87a08c67190c68b454582e617921d4c529075111865d2800b1931012e4c5804a80871dd43b88043148229443008a4e808706643ba877121da010a0fdc1fb156611840fd87cd0eea1dcc88885ee88c307ec23780811712002c63c4443842e05721d4c8fd0751081e3b987710f5907ee31987cd08c214a428a898508861bcc3b88337066615140cb8195034e066488d877915a605cc2f1818d02be05c410b823f03f6181493586b11a2232dc1a88d170152081c23d45458b8e16f41f684610a2a26143e6852f0de6446c484893e88c31f34379846f0b7a16d42308a170a8911863e683ad08c221643e648fd87ea450c8e648598fce2d5c14a885888c323f423082950fcd118619b88fd079a118419681a50ee22a1453191a288c323f41e684610c661bcc3b885bd065a0d64251911b0ef22a1409387b902aa240c1dc860115e5240e2e185bd015246b2230c3cd245611843f3833706660cb419282ad105911863e6846f171a11823f3c1950c0e1c02319c46f14f60fd48e684bf0c661f9c48183cd06b211fc51484611a1d28a68eb846e920718cc47ec3ad0f991f9e31987cd222a3342319c46f14f60fd41b587cd0b8e) (q (ReplayFast.packedGroup 6 0x2040b98c0f009a32948dd8c7882c700848968041084a01340e8816317c507460268041004217f486e8163002232a20b1c04100421dbc2fe87750c72069c02680c30046065c86e82a7142631ac2638c488187008402085fd156e01343ba876f1962030c31c81a7032e0a9c62940c3808200842fe8ab702c6339c2da85c3009a008c27580950cbe346c68e81d11a1e1b443ba877306660c9468b86330bc2177c5a4817306e20d7406191b1187209ba0b1c041004217f455b80950cbe346c02680231a3a074468786d102c6345c31985df06e20dac889841f236206dc5f641d1808200842fe8ab715662e4c64440d78ee61dc40ff84630cf22b1204ac04d008200842fe9130809b0104010804b8bfa0d048a640218082035c2e687750ede012c31c90ff1566013404a82a90082035c2e6804b222e109486e8021161a32a2010c0d70b9a010402590dd0cc6445c21290a301ae1734020804b21ba19a43318095009a261414a87750ede18e40d391170ee61dc4394802103ae07441bc8b5b22de064c30283b1033229120e8c0d70b9a010402590dd0cde025439485b50b8619a42758663222e10943b98771002207445fd8bed098e2d3a0ebc0d70082012c2e69117084a43745308bee809b035c2e687750ede299c025c0d7012a1dcc3b78765066e0cb4192821b0772022401083c10cba198c15b840d16da34d465b804b0c061cbc39682a922422bfc51e8c93034a013455988bb1a46078c223820103ae1b5c36c82450a421f4a206c3c107720224321840d087e035c33191ed012a2acc0d982a918e510fe04a821b01ae0f0433183b900420224206872d0e5e180c025832d064a0adc3b78337147a1c0c0d2804d009e14b40db802f11761eb44b3440d87720084044860303250f0604a83b90042103404483c10c06241c0c981b31566325a1e0c3b900421ca404a43b98436035c1e086690cba02541dc872919721bd437b87730ede119c25f8a5888730f341fa83c68773035c1e086690772025421c87470e8a0cb419280d7078219a415b87750ee20cdc57c86150c2629a457181cb039e058402d807513b209b43b8877315fa1a845568275049e04ec3d587be88730cb419280d7078219a415b865d043602543b987711a6632dc39482a915fa1dcc3b78201047e1b2c0ff84bf0cf2118a1e0c21b012a10e469a843f078244e221fc46f0872035c3b98771065a0c9427b8d330cc60adc21f8afc89ef11bc04a87730ee20cb4192872905762bf2237c4390fbd10fe21c821b01ae025437a872903ae198c69941918552064221cc0950e86086c22e885518d50ece28a8a828437035c04a84390436198433383b315b234f21d9c43901ae086c33380950cde0ecc154832d064a0adc3ba87730ee21ca457e8af9087e11bc69a86d11a4511be3218cc887670ecc65b443f865a0c9406b821b0cde0adc33384390eea1dc419b833315f22acc0e5826f14d22ab430a8ae4843710e404a80d70eea1dc419b832d064a345c10d865d0cd2346c15b8cb10e520aa457c86150c6629a46878ab3039510e60108089012a035c21c843f0c061ca468d866319620aa455990e7032110fe196832501ae19bc15b86610eea1dcc2f7802101120254020876f0b8e170c19b804b0c061ca48f28a3d014e069402483e5234a0e6a21cc0d7012a10e46918d0f0cc2241a21cc08901ae0254319866100420224321840d8e5234ca1d9c7431975086e6658d1683f72a1c4fd41d79a6a261c65b41ad820625920d4ca6914d61bd453240d7812a01041a080d70352174c2fd81ad03ae035c02083410352174c2fd80950ee20cdc19681fb0436069401483b3223602a45798d17078314b463043b380820d04003421b808217ec8818d3304360f34307882107ca057c66a8217045a308c10ec4910d05086e10d88210329086e02085bd065a00a40af8057045a049a0fdc1d7012a145438041d781ae01041a085d30bf61f7a0d6c729220634ca0d4c0410682174c06b80410bf602540d487291a6632dc3b987710d32085c16880948353035c02085fb012a32dc154832d064a0adc0d687010ee202541548a3b0ee62bf43ba8af9004201042fd8b6d0eca14542bd81d715b6153c21f81a90ef2192c0aa8699153a0644699821b043a0be436d87d283531dc43ba8af9004201042fd8b6d0ee6348c2f88ab302aa45446498699153a29a40d48d330436087417c916283af0f3430741ad80821dd43b885c70b8606640d685fb196e0aa4410819b02b6075c57c86b107660edc1f2894f15e633542bc81fb15662e7469183a306fe2b420fdc7710eea2be421c80410bf60e9419b833322a229a4538818d081a175440341d780821dd4301860701122b5c37a83b7150906b602083410ba5035e02083410ba602540d6898500820cb419280d70dea022402586030766075c15b8a0d0321075e04a81ad130a035c37a804100960ecc0fd910303ae02520fdc611066e0c940e5911b0f09035e04a81ad130a18440208337064a07ec06b81cb07820ecc51881990321035e04a81ad130a1dcc3b780d719b611ba06bc0410eea1dc406b8af888df00843218ab3199107ee04a80210e8606b44c287750ee20cb419281a70366185457c82b721de217464c41ad835a21740fd43c194f227820fdc1ad00820d042e9809503f61d0c02083410eea) (ReplayFast.packedGroup 6 0x2a9e274826d01d907ee0a6814f0df61bdc0fd4a9f829a053c37a81ad835a276254ecc4b07ae2ec254ac0a504212a4e1f2874b07921eac0448354951f131c8c24a8da3562a2e1b892429513241c0404a85956a4732221c56708850f3e53583ce95030a2c0628a7b8a1a03fa53cc1b70c3d29de3af927d0ec529d614686930de129ce25384ad010129c6136874494d70db422591cc94d30f2422483ca94cf128c1ac4a6388fe033a530c48b0699297e2cf875e94bb12248d347b98ac646ac22887b894b30f941e24a578bfa4afa52ac3bd07620efc3cf45cb85fa057c2e5815c8a670e348d541d1889219ac0e8866b24fe14cc23d4a53892e46aa528c48b08c929162fd83ca844f0954113820e94870e3c2f94a3d830a17ca51dc1cb00ed28d60a9814f00a528c63aa8636944708bc0ae4a2182a6053403c4a1b82a6053450cc41f00f1285e0a9814d029e014c1d880788f7705340a880a70f752856371869894271ca43074a0f826e2dac3cd4a0da40e460208fc11f01d127a6169873493c3080c073498b8cc6084208fc5c50b7e047a38ac7150ec126261bf837517152616144828102dd25d60e082b492e30cbc1938281034a055a4b7c1e3088e19323bec27f09fe03dc3be809092cf018417b813a929f0cf41a0856f07d9251e14181e702d2063249fc27f0db924de00792e2860302a4337893f042a0c040a084dd126d24fe33780a9060e03940a089378b2611f2484c52d08c9241e284850106d9240e26c91cc8417082c0af48c58b5e16ec218489f8342068c0264871883210a41ab8081071a0db23d5c02b083e0f1a1abc33f06ce1eac1aa856906ad21768e6863b0c7a17e419b465b8cb64a0c8dc485986d6473428183a290ab17ec21283c69043099c0b847df82de0c14140802088031f7c20084070812416a200d06d08024182403c5650e791ffe18487608fdf11448c683f28fd30a140b747df9dca3b741ff8ede8fab143c28583568f9b1c7c392865f0e7d1efe184875e83d718dc31f81eb23711ee62c680810a0614041ab47ab812a16541ab850101011e7e1ac83c906aa14242c78561089602023c9c36b239a02f62c680bc8f0b0f4c1a547798b320fe23bac7290d051dce69387348ee314a4232412b8ae204aa3b7c56d02551d960af828902b51d1e1bf834a8e8b07140b8472fa0be0ddc82847198ad2020236dc15b05ba057236cc4e901d51b5e16f815e8d831b1c36685050de11ac62cd87608d4b0ddc1a5468b851e039a319c3750699189e172804c8c0f150c93f40bd8a0602f22f1c3e3071a02022e5c28305af07b416b804c8b8f12441a645c386ce1b122dec1850be916d60a6815114a516ae0a78151014245ca2bac66f08f114e600680131b5d14ce2808595010114863aa86c489f718e431f91fb02d913de2a183c8890f19b4109446f845e083a230c66d0421110e1718126887f00ac206c5fd07910f7635d92ba8783141437743b98b4e16a42d586f705e22c621bcc0a709c6199c23c433b85221f5213cc2790cee1b7219bc59706121b0c3af433385ca1cf2196c513052603fa192c325006600dc44f4325926e00d443841f783ee027215fc5030a2203aa15ec6270cb1091632c821b8e7a17e4104d1c10e7d075e34582e10ba617e439e41d18ac615a423d416380ae014c0f7809a8043008458a40d780424b12061c0210a7102f60108792812b00841ee408980422ef2040c0210b950136010833a80870aa41568f2c80830af418e82be8047131c1b240218042025432f80430eea1dcc0118a351a49008e010804d0ee21dbc196832500460ad438f40238186013402080210bfa008c04a865f02c6010c6998643011232e469e851508ce319c5584043808200842fe804d00460ccc1928043047e09bc55980bd010232ec10082a718d502f60268cb304020a9c62d4081809a010c11f80c302c62af436884bf098e02043218abf196e0db41b881fd0bca02ee0b984428103030c021823f009a2af426384bf0da2177c1b8836d195208041538c488087058c3ba8773010202f406b86d10086190c5eb8a8d02e64462021c0bd01ae1b4405d80c3009a010401085fd156e008c0b186f30b8616d45b6804309d614cc50a8483090e1ffc87d84670c9215ec5d640bb82c6010401085fd009a008c3ba877321fe2a3405d8a5c81af013402080210bfa008c0b18d352362035c1048c9881af0fd4061804d008200842fe802302c634d40218cf708122fec01583cb02de14540b9846706ba49aa05ec1a7017a05c40e840bd834e05c436881a702c6010401087ef017a107c52a8209192502f6061804d008200842fe8ab70046058c2e185b509d647bc26387ff157a02ee3218ae48103013402080210bfa2adc01181630eea1dcc06b80bb21d217bc1b881d719261fa40408c7f14320d92040c1630186010401085fd0fde07440eb8c930fd200ac040841f23ce0f2c05e8515207d075e104802083a3058c02080210bfa01340118a1a8177035c02080210bfa013401180bb08c1035e061804d008200842fe8ab700461dc43b785c30b6a2acc659804309d62aa436080d68087058c0618041004217f419b832502e2073c015841f008502ee02080210bfa2adc026802301861dc42e185b521fe1e7c25f84eb03a232cc64580bb08c64c8433d8a5e83a3030c3ba87730be2)))) (q (q (ReplayFast.packedGroup 6 0x1cac4988aad12fe078c8c8472b803a077c50680f883bb16fc195814f0296260c39e873f0cbe210c0ee85278e0e174a28ec367074107760a7815310f60cd42e4814b130607ec4c0827f09fe07748dc897f03c61dac2df832b0e7e19cc0a6892105de02340a187770b120a6458f8839103a1d4432186e083bb053c4c0876b0b7e0cac39e873f0ce6053449082ef02a621ec42181430b920cd42ea927d0dc2196440e897f03c62c7c16282c3127648344a641bb8b6e0c8c383878114ed052e0a6814f12420bbc0a9887b03f6172439382c90296260413f84ff0a3a1c7c29385d5037607740ec81e3127625144bf862b261506ee393871f09fe09fc3b4814f02a621ec0a689210b6e050c1918b1f0f9220743f2880f0f6e1b7c35087630c2220548b1897f0c5218ac4bb89450b0e018c20780130375149e393827f09fe147438f8769029e054c43d85b70286172419a8323237225fc0f18447163e0c6c40e80c123ea149c36f91630d4218443b145278e4e1c7c0a783350b9246e44bf85d712d620ac40e815310f6111c27f827f0ed20534490808d0286180445585270e6a16b433a86770262022c89280f48a4f13fc2e285b7029e17242df83230e62155c49f89790d420d443b183ed07e60e64014841d148914763b4814f02a621ec0a68921011a16dc0a185c9066a0c8c28e875f0eee162429385d5237225fc0f1864309e1149e0a6814f124216243b4815310f6050c293897f03c6111c58f87d3103a1cc43704527829a053c49085890ed2054c43d81430b920cd432c86110ea220cc41b8839233e2c7c37081d90e622514400862d087625da28ec769029e054c43d808d029a050c2e486a10a3a175436f8811103a465458f81dd03b2078c49d894512fe4c2c31586110e9a1dda28ec6a1011a1da40a7815310f6050c2e48335237234a44bf81e30bb2180c58f89311276207413c815512990c5e05482150d861e2a0a5c2c90ed21c9c0a6814f12420bbc0a9887b03f602342e283310286172419a814b0e3e1ddc18b91b90dde1bc4694897f0d4219cc32181e30e9a20c441c91f9163e1cd413b8557129a1a4c4bc4317811a053c0a9887b174e007c00e896b0bda24c2126c01d174d052e39385c50b6e0cc4191814b0ec61d7c37685f90cbe1c8a0a5c14d02a20932046c5b7029a0c8c0a886f3011a1d7c0a5824d8d721adc076414b811a16fc19586f30e7a05340a7814b049a041c08286f9124d093637985b706461d7c350876102a6053c3a9824d0a3a0c5c081886f088e10ec4b0862912b1147614d84ff04fe16fc19586f30e7a06b43b485270a3a054c0a1814f0b920cd40d488010baa206c8dc86dd0e561f4c2c1810310de078c4b0458382a6053444481e313a909362df832b0de61cf40d6829b0b6e0c8c3b0875f0d42160c1264753829a053c4eb810312c506b60a6814f0359160e0a9814f062e040c17b886f1286111c3158960862f054c0a68889088e10ec4ea862913990a6e0a6814f02a2237c08188e8849b0c4c18b85270a3a050c27f8801103609320a5c6f30b6e0c8c046875f0d4216fc195873d02a605340a185c9066a05440a591b910320a6c4e988b715e624045788aef0ed20b4c13f84ff03c6160c0f08799163e04bc152c08b022203d214dc153029a050c14d82a503f604044fc89fb111e1d4c4fb481982a6050c0a7815112be260c4c0887b11c625fc14d82a50ea71da413f84ff03c62c7c2c1c81d049b1ca436e414b8de616dc191808d0ebe1a843b085bf06561cf40a6814f0baa052c155829b054a1d4c1268981020227e2126c1fb0d42054c0a1814f0ed609fc27f86df1022206440e91ff10122c7c47781a9153e04042c3858310f625dc4be824d03b218d43618940953f18440a9814d111e25bc0ec89f70c562692477c61102a6053440a8101111e25bc21d89f70c5227aa40ac61102a6053c43d896f087625fc31489768ea716fc19586f30e7a05340a784ed0e5a260a276c1010abe27ea0fdc14d029e0544477810111c506a63b5827f09fe289c36f414b8c22054c0a68143029e05444e988b715e6257c4808af10ed2157c13f84ff0dbe206440d880912de2bbc3148adf0b0e10ec400408d8b7e0cac379873d02a605340a1814f0b920cd40a887770ece07ec54f89d3116e2bcc4af89010b12157c55484ed03ba078c0ef81d9102a2bbc50881a9261646e42f485eb0c5a2bc45668adf09fe007c22280630ffa052c3bd8111011913b60a7895f0b7e0cac379873d15e6157c169814d13a6162417d81511202054c45b87670286172419a84ed163e20e440e87530d422abc57791b90baa2ac457885e7159a111427e87d2956316fc19586f30e7a2bcc0a8890109fe1ca43704aaf82862c7c40781511202054c45b85c50662111c4b787d30baa13fc3778af089db05344e9858905f605444808153116e1d9c2e28331028609ec139827f04ee28445558af115362ab45778447155e1bbc53a86a10d762b9c3a98ae909da2f0a557c5d50bda1934566880d09fa2002556c5c9066a17a48dc4aa98b7e0cac379873d029a053c3bb81fb153e257c57982d313a6162417d8153116e1d9c2e483350c221964577861503c6111c0d481511202054c45b814d13a6050c19a83230396073c02d813b155605a4508801d04f61f3e048877b0f9d04ee139923f0275) (q (ReplayFast.packedGroup 6 0x2ab4126892c8297054c0a7886f028609fc27f86e110021ccc21d8b1f12b207643168942826304bc0a9814f01ea040c43788410afa02342e28331029a050c2e483350262258432c82bd0c52188c089894312b201f40a581ad03b2018421d8bff0ed21d5493e8bf90dda2fd43a986d30daa12d2098c14f01ea040c420814d02a204c40d481dd0ea506a60a9814f020621bc4a184470eda15f414d814309fe06a43e88b6b12cd06a60a7832b0b7e15444b282090e7904c609780f5020616dc0a7832302621d8c3b086a103f61d4c0d4855112ca0826383814a835303d414d84ff04fe054c0a7810310de111c0f1876d025e15f40a1832b0b7e06a43e988010bb2206c49686dd0ce61cfc0d691cf059a05544a441fb829e040c420814d02a2077615084ed01d904c60a9814f020621bc223876d108215f414d81430c2218c431a895900c6052c098875309da25742798310826313fc098414b829e210419585bf0aa215344b2895b02671a2439f413182a6053c437844703c61db42e281430b9220043e8880d22b6193420785d50bae0d6c1d08954825f054c0a780f5020621bc420829b029a0c5417d812f05ee0bcc3bb894312a20af415089610ea6111c00a877c81eb05340a7814b13a603d4577813105f60bdc3bb82bd14c904c60a7814b12be05344e988530b920cd407a8aef0cb2044c54382d30abe18440a8890103ba2bc427f827f03f6054c45b808d028604c43bb85890ea220dc41c8801163e10ec0ec8adf0c5a2992098c5c9066a19640a988b7029a274c0a182bd0c52299456f81d90b0e10ec3e941178b12278a08ac8130dc1044e19585bf043503d60a8814b1202077457884ff04fe07ec0a7895f02a622dc0a689d302860cac2df81e3088e04cc543873d0e7e045407a82cb059e044c08b8a9b14721f0400e815514210456429814d13a6053c17d81bb0eed03d6098844703c61f4c18d811523ea03d2098c1e3026104ce0f184ff04fe0b4c1048131826604c418d80c123ea0a92104c2d30abe111c0f184ff04fe1f4c2d6812f03c2022c08881b883bb07ec0a5885302a224040a7895f02a622dc0a689d3011a17141988143065616fc2d381dd04f609cc13b8a1115562a6c55682a115de1ddc223858904121cfc376833b150e1a84566855f09fa28ca104c1511202053c4af814d13a6050c33986930d222b9c543855909f21dca0fdc14b10a605344e9808d029e0cac2df87670ed22dc43bb8a870e0e08220eec14b0b52169c0ee81511202053c4af8153116e05344e9808d0b8a0cc40a1831b236646048fa91f90f5e1684508801d0f4e2b9c0fd86f10baa05fa2d0c14b0b52169c0ee808d0b4116a6429814d13a6053c17d82f30eee0a8455545a7829e052c4af814d13a60cac2df82cb05a62a6c3a48a868b430544480814f12be054c45b814d13a617140a1831b236647d48fc8313159a0cec0fd8ae709f202bc07a4313a3ea030427e87c883f719cc3478a870abe1cd20eec153116e077c0f18a11155a2bba0a5c08d02a605340a1814f03f6052c08082c71096223c0ee85a10b52169c27c84f309fa13fc4f989f513be27e418984ed0eee1adc35c8b1f03be078c4c787e513ed1ae62e2814d04f609dc4c789b70d260cea35bc5c50662053441c882b0e9e1a8437686730d1e2052276c5c50b6e0cc419186b714ee1bb2189c14d1096053c17582f113820a843bb41dd829a052c0808153111e212c16381fb011a050c0a781dd131e00740ef827b06261ddc27689f70eda111c35c82eb13820a844fc85d90e56024c3c387af02711cae13d81df003a044407c87950f6204e235cc27b03be007418d872b01821e2a276c153029a223c0a185c9066a196431482bd13d601f44d2843b0fb60bb45b187ce862707ec13d8153029a040444781df003a0b1c0a185c9066a1d9c178872b163e0c6c08888390182024c2d184470ea227dc308865883bb05340a5810102a6223c42581fb011a050c0a7832b0b7e1d340ee831304e609fc13b89c113f226dc55689f7088e0a843bb86b90d421aec4fa85810e9e20dc40084ed0e931a4439f46b9829a053c080884b05421ddc0a9888f088e0b1c2e2833102861e3437792bb09da27ec38f85d50ce6350c39a882710522024400874912dd0a862e285b706461ae453b92ba83bb0a840ee462b8b6e0cc4191875f04de19b439142bd8b920cd4315865883bb052c080874d02a60534447808d0286053c19585c90b7e0cd40ee81d903c626944fb82bd0cb21f94308862d0c56277c4f587770f9a11142c2873d0ea213b45e141dd829604043a68153029a223c16381fb011a17140a18b1f23020c6c415920701821f244ef81dd136e203c4fc833b0ce61a4427688158e6a27ea407c14b020205340ee89b703f6054c44781430e9a0b1c8c09207063603043e489df0fca27dc58f882b065616fc407873f0d2a20444f941dd8286052c080874d058e460490381fb015a077407c4811815e005407c480f82960b1c080808d029a053c27689fb0e6a19dc30189b702aa26523f2c5c9066a17ac8dc47c9803e11143dbc0f90f170444049474d829a1db43b589f7155a27e20eec14b029a04040fd8153002a223a0a5c1fb02a605340a1814f065616fc0a8892110f60bbc0a589830e7e19cc0ee86910d1e25340688979058609dc05884f916ca) (ReplayFast.packedGroup 6 0x3d40838105029a053c2bd87770af2246c31a890f05da18bc308815111b620fc2bb891f09da249413f815310ce007c491844703c602340a191630bae245c1b38133066e33e40b880131935007e07a808f020a041c0a6814f0b920cd432c801f0af615e43bb86291235007e07a808f020e041408b8115029a053c41f85c9066a19648dc8113124e0b242a887690baa054c433815111b602342e28331028620042d687fb10521ecc3cc87d70e6a19cc0978917003e0e241a280f9124a1bb45d387550e3d03e6339814d02a2053c46d85c50b7e09fc33a80f90f6a2472097c14d029e172419a91b90baa054c433815111b604c43f28925121600740ef8138822f05340a8814f11b613f427f89170262249208ac08f029a03d40838105029e20fc2e483350cb2044c49382c90ed218440a9886702a2236c04681430b4610ec222891b122e05f431681310eee243c49282f103b209fc278408f81ea02340a9814d0286053c19585c90b7e0cd414d8117108e245444481fb025e1d4c13f808f0b46111c21d89d5139a19640be862d048a18443bb899f035a0be40ec82d309e1023e07a829b025e1d4c27f827f03f605340a78117122a154c0a98889011a050c2e48335011e1ddc2bd88010b5a20dc0f08799022a19643088751062a1f2410489c9003a1f944c6411581ea0a6c097875309fe050c0a6814f022e24542a981fb011e1ddc2bd824c811f03d414d812f0ea613fc13f81fb029a053c08b89150aa6054c44481430b920cd408a85ad011e196410d408f83f603d414d812f0ea613fc0a6814f022e24542a98143022a16b43cc81e11002206c13f81531112211c2e483350496273413d91b9057a1754089899f0dc206b40ec80650cea1f2404789cf0352272213dc14d022e07ec07a829b025e1d4c27f814f122a154c0a18115049b16b413f815304362222125c1fb01ea0a6c097875309fe05340a78117122a154c0a181150b5a09fc0a9888902fa086e2c1801504131e640f087b6822b03d40978753029a045c42385b7064615dc29285230af227444e6817d13aa0454104862f043604cc3af86bd0ba504ce3aa8132843705341b3841d1392175c68041338b8a16dc19585bf09d619ac0538723026611ea104c14d108e16dc191817f8ec61d8435e817f0bfa174a0bfc5b70b9210b426f8cfc822b045c0a680f50af227340be85830aee274414d812f0ea613fc13f81531112053c48a88470b6e0cac2e485bf0646175408a87630ec21a8435e86df10360c4c4e48367178e17f40a5c7810e7e1c8a08ac5d5022e160c0a689d501ea0a6c097875309fe09fc0a789150aa6054c4448847011a1844089896f035a203416980c1022a19d433b86010c06273c4d789cb029626520bec5c9066a18a432c412f83f6053408b884701ea053c0bf817d025e15dc2bd89d109da1dda0fdc14d022e211c046814f065616fc3b3876916e21ddc4ec81bb0e7d05f60a68117029e245442380f50536171419884f909e613f44e789d1139213b43bb81310b0606a40be86ef0de229d435d868f135e26fc0d682cd015a09dc17a880282fb04c42c1814d13aa05fc0a98889066a0c8c2ea85ed131a007413d80930f0e03043d7880d02fa19340b086110c2a072c4cf41a9829a054c444814f122a17242df802f00661e744e541318b920cd4098417f829a054c44485c9066a111c22289d5139204c62f391b8825f03d40a6814f022e24542a9815311120a6c0a185c9066a20043fc85ad10521ecc8b281e10f3204bc4ea91b9155a179c4c689c903be09ec3e4412f81ea05340a78117122a154c0a98889053602342e28331065617242df864103c604bc339873f0de206b42ea86010c06272c4ca8131139e052c4d7827704961f24017879d1391052e0a681531112052c0178093003a05544c6414b8b9216fc1f9815506a217ca098c14d02a6222433d89af02aa263400e827b02fd04be0a681531112053c48a832b0b7e27a44ec873f0d1e1a444e789af04ee204208bc0f50536054c0a68143029e0cac2df8151020615f443781310eee1d9c0a58961088e04bc39e873f0f9a19cc2fe81170ea61a3c348895b129203442a684f901621fe460b91990a56124a08bc5bf065604bc39e81310f9a17f439f867302a6053c07a810310de052c4b08447029a1ddc3b3857d0536172413f84ff03f608242eb89550352053c07a8103029625842be814d02621ddc3b3815310de111c14d84ff011a050c40088371456045a104c1431a021b8428d8a2683f71b3c0a9814f10de258422381430b9216fc2ea85ef0dc2206c40081a98a9e15344ab910912b504be0d48153029e03d4081886f0296258422381e3029a04c43bb8767025e15f414d808d028606b438f85511a6e190c69481fb0ea609fc27f87d310021ccc40d86e083f7054c0a7886f174e007c00e89550bda24b20d4c153029e03d4081886f0296258422381e3029a04c43bb8767025e15f414d808d0b8a0cc40a1832b0b7e18443a88835106e202432685d503ba1cf40d68551100213fc3a981a90de1077619585bf0bf21f320d4c673106247e441b8143029e154439a8801059a13e44a4869312b5052e0a6814f02621ddc3b3812f02a603d4081886f108215f414d808d0b920cd432c91b90c2217540898751035a1c7c4198837107215448cf814b0ea6))) (q (ReplayFast.packedGroup 6 0x280407a873e822b05343148849022627c2060c5f90eaa05345b385c50662054c0a1832b02a21c9c2af82d30e4619b432f86ed18ca045431489cd11d622344f782ed03b209fc33b831b018226ca08ac2d30abe0cc40a9814d02860cac0a888f113aa22444ff82ed03b209fc33b831b137203063c880c081f3022c032801d011f2d8462f408b80ca00740a685b702a60cac2e485bf066a07743e686590bfa27544f684310116269c03b818f004e06944cb408b9896054c0a7807307560f340298a9c80cb00d400e814d065617242df833506460fd4045806503ba1f3432c8c5f0bfa27dc50186191896269c1d381cf011e2792032c3f502a605342e4833501f2196415e807d17aa045444a8065135504560a9814d065616fc39f811500ca20ec0894115908a49f207cc3f502a605344488a010e0e03e44d3808d80fa023207cc5bf06560534500873f109a05444788741029e069c30e8c5f01eb075c34489b901a202b4601408b87ea00740a685b70b9216fc19a83230e4e1c7c045865918be1d8c4fb86650e4617f462583a7080e27945ea808f87e2009c510408b8e4e1c7c1fa801d029a171419881530eaa17e463487230cda197c61b86ed01162f5403e82bd038a30c431582471385022e0a6801d18ca00d45b38153011e022c44489d500ca0af44cf408f82a6053444789f7057a1f6a045c2d30abe0cc40a68143065605442bc808b011e10ec07c82bd11ca26a427f86770ff203d44ce40f985a6157c198814d02860cac0a888f113fe13fc33b87f9137203d68b280c1847a02ac08d408f82a6053444282bd1121022e169833102a605340a1832b02a20bb4032889310c209fc33b8887047a02ac13e879103560c6a01ac01d029a053c0a985c9066a2454490883f10ce00d449186590226249c37c8c6d0e3e0af4314808e806b05340a78921122a00742db85c90b7e0c8c01a8c5f0116249c37c86010c0631b448c890d0e3e1d8c33287230bfa312c1f8804907560fd42038a2117a9024e0d38076811705340a7801d006a317c41f832b0b7e1cf439f81bb12521f3430a86130bfa076c6254035829e053400e80350116249a047c90f00fa246c046c06517a9022e2df832b0e7a17e439f814f029a20fc0a888db03ae1a24488891d01a202c460140358c8205340a78921122a00742e283310e4e1be43018c6d121a1c7c3aa85f90e4631a432f86ed18ca249433b86d11222007e9068c56803b17141988153029a050c0a7832b0b7e054404680f5011e041c08288db10ce007c491876d03c6111c07c801d0c2200d43bb81dd05e21cf43a88927106220d48ca8551059247e440487d10e6a193427f86730baa1bc44924035803a184407c814f01ea023c0838153029a0414433801f1246111c3b6883f02860cac2df80c1006a25bc40688010aa21534493891d0e7a1cfc3838688806b03d40478107020a030400e80f9029e054c0a68867003e248c223876d011a17141988143065616fc2ea80350d421d5439e89270aa20b2430187f90ff626548fc919f0e6a19cc37889250bb209e44858155122100d62ea80c1029e054c0a68867088e078c3b6815111b6171419886ef124a09fc2eb8917006a053c0a9814d10ce054400a88da806b053c0a9814d10ce054446d81430b9216fc07b8795240e1dec3fd80930a9e153401789190f3a247200ec0f9029e03d4047810702a605340828867003e248c22381e30eda20fc0a888db011a1714198832b0b9216fc01a873f124e1544164801d0eee1c7c1788d370c02184c48c891b011613e427984fd09fe247448f8917124a0d4437686b5040e0fb2045c14d02a2053c46d85c502861f443e9919504e609fc3a78913124a1a8495d401d829e03d40478107029a041404589110b7e0cac39f89270aa203e40a98867003e248c22381e30eda054446d85b70286172419187630ec2030433287230ffa17f43bd86010c0624644ca83f1005e0554049801d1215022e047814d01ea041c082814f0b7e0cac39f89270592154407c815310ce007c491844703c61db441f815111b616dc0a1832304ee022c3b186a101821fec3e9919f05d609e448982a1124903060a7814d107e054446d84f309fe247c2768924811703d40478107029a05440a7810511b609dc2df832b0e7e249c164855101f2054c433801f1246111c0f1876d011a050c3bb871f05e234dc69f831b0fa61804309867b0fea13cc23183ab0a6100d607c814f01ea023c0838153029a0414433801f1246111c0f1876d107e054446d808d028619cc01a89270aa20b2439a8829100213e427984ff123a247c492869309da24443bb8277077100d607c814f01ea023c0838153029a0414433801f1246111c0f1876d107e054446d8143065616fc39e865f006a1a4434a8925123a174c13f84ff0a9a1c1c400877705e20a6418d40358b7e0cac39e80f9029e03d4047810702a605340828867003e248c0f1876d02a2236c04681430b920cd41918911058609dc08a87770f9a0bc42fe831b163e030441c87510c2a243c0e7805b011600bc1f881a5123200d44ca4115829e05342df832b0e7a197c41f852681f303d40478107029e0534082883f0b6e0c8c2bb857b0a4a148c2bc891f0eee246c0bf814f01ea023c0828107029a20fc19585bf01f20b2416189271222075c39f40f9811e) (q (ReplayFast.packedGroup 6 0xf2c08b80c10ec5045e2fe806102a620f400e8331065616fc19a83230eaa10746348c4502664704467873f098e1c8c335882c822b023c00e83ad189503e6030801d02a60cac2e485bf066a07743e688d50cb2317c2fe80f911a1023e047819481f3292c625408f803e15f4042802f00c200740a7815302a20bbc07c808f10bd03e600f801d01f20bbc2be86f3022a14d43fb83bb026d04562a8860e81f30cac19a8061003a053c19881530b9216fc19183a507da03cc08a80f90aa2153428b887f10ee20b4250873e822b054c0a7832b0b7e0a5c16482c3186e21fc435822f0e7d03e6079801f0afa007c1778061003a053c5b385b702a6050c2e48335064603e45b581170cb2317c43e811514961914323813b11021f44436876309e61b0c43c4117803a044e30880f581ea077207cc01d026e007a079c01f05de15f4042802f003a023a049c085005e018400e814f003e054c44e88a510d20bbc2be808f8aa602361638087941e0472042c061003a054c19585c90b7e0cd45d881a5033e02141f88a9d114102160a7801d00c20cd419581a51762067c0a9889d114a02143798869058e154c00f857d05de05444318331074a17f429a87f70f8e1e94157811b03f202ac05680af1132228c1fb823c810b054c19585bf0e7a31b437c88a880c3007400f808500c2312c043802b0115021e1e6832b0b7e0c8c1e483c50bfa17ec39e8c6d0d6228d40a9814f06560cd45d881a50066067c110893b0dea24f2030c3cd02a6053c1d28a9d00b20664029802700c22f52042c14f003a007c0a980850332067c5d8808d00a1021600e801f0b9216fc042808718960fc447e812f17a9022e02e8bd4810f00740438bd5032600ac0a9814d0125021e00f806180c2064a042c01d029e007c5b3814306560cd40a8808f1762069449c88f7148228dc2a9857d05de0b1c0458c4b01f21bcc21f853517aa1fdc3f88085010e1e9458f87f901e6046a07cc32b0b7e1cf463686f9148d022e1d5808b0325023e51a808d804e00a45ea88fd1895019637185ee806b14a41d6401f811a023c00f80350e0e16fc195873f0682470201ac01d00ca0234047801f189600d430880f58eaa009463440358e0a1c1c2df832b0e7e19042db8153029e17241918c5f0ec6190c62b86e30bde03d401a8199033e2ec48e0894f00b103d662583d117ce30f201acc5f1896172408a811717aa009c5109315071e2f1a00fc035003e0b1c047808d00ca00742db832301ea317c3b186650e4617f462580f90226180408a8bd5022e04be0138b591441045e0a6832b0b9216fc19a83f1034a264a08ac4070755044e2db8153029a0cac2e4833513f622544cc8553034a00bc3d6805b080e10c44f840f9858e054c0a683350646180c0c7819f13f622544d585530f5a016c0e740f5806a007c163808f0e820234032814d003a2d9c2e283310286054430887550bf231a4391866d0cd6197c3768c6501ea315c368864b0c9227e447985530d5a43ec17582730aee13cc3e940f598ca0b1c3208153029a05442ea85f10bde03e407a89f911e626ec4498553015a25bc690811a81f330dc10b8185264230c207ac153029a054407a89fb112a23d44de896f015a20343c8827c81eb17140a685bf0c0219dc33a89b1230626d200fc08f011a0194320814d003a171419880f50eaa17e463480f913b21c8c301865f13221bb463289d70cee1b4400f89ae81f303d40a68847022503d601a814d13a6154c0a98889108e023c0468065003a16dc2e485bf0646317c3b180c10bfa1c1c62589d905a618044e583ab07e2101c01787ac8183199419585bf0295023e0468065003a053419585bf03ba1f3462f85fd011e276c30a80f5133d023e0a6801d00ca02340ee8c5f0c86315c19585bf0f9a17f401a8153066a0c8c16380c10aa6023c44b80f9039e016c3d6802f006206944cd40f9829a26b40d989dd1861023e625808f18bd03d662f8c4b066a0c8c0e780f51442009c54e8a4a81eb0cd419181cb18be190c62b86410b6e172421680f5030a290a07acc4b187a0f4452540c198be312c0a689fd011f185430981da811b00740a685b7064631b4046808f0ec2030437c86f713f903063de89d2811f053400e8c6d011a1ca463285b70646023c07a89d3108e267c37a80c113b503d62db814d06461be437b884b134a27f4060c75f0c621e02047c14d003a31b4046872918ca16dc0a9832301821be437b884b111e27f4045875f011e27aa060c14d003a31b4046872918ca16dc0a9832313a6211c44486f50116276c4e6875f011f18bc3c0408d829a007463685bf06561cf4032803516ce27ec4ec85530df60b1c503808d054605340a9889503c6050c18d8791023a00c4019860e811b05440a688f5109e09cc13f89c505422812045c1a702a605341fa808c80cb00740a68153065617242df833500ca1cf4636808b0cb2023c4fd89d9112a1bec50382bd0c52045404689aa811f0cd42e4814d0b7e0cac032873d003a31b404586590b6e0c8c3948c650182274c42386f5011e276a060c5b7029a0c8c37c86f7109627f4047c75f0c461e02045c9d513ee1be45004065829a0074032808b01820af44f68635011d03060458065029a03044d1817d134d03060458065006a00740a6814f065616fc0a880f90bf2030408a88f1109a) (ReplayFast.packedGroup 6 0x5940cb47d584da13a43ea8cd28faf000464382bd20691f560b7813301d91f4e0078f0c8f9f0b5411e47cda39a0fd462047c9a25649aa3e3c429083202023e0c4e5085247323dec407075d109e21391cc8f730f6c0cf81668f6f0b9438e45a988ba08622d2c5a50a8214ec2d447b5854e43aa2d2c3cb0b4a0f223d9c00f1d591ec611f92788623063c18847af8002107415e85c910b11eb624592db14c11e9e938816e8f4b00041b781c50e8a10ac714479f8d920c24358479d89a60db2188c7ab083e0c423cdc09f1e591e660068dc08f2b027c7aa478f850e1bc235bc0a70d6d1e367e980a91f4d1e2e0068dd08f0f027c795477d814e3ee23bbc0a71fbd1d4e0538fd28ea30d7c1a5474d813e3cca3a4c0a71fc51cee24492628e57029c39546b7813e1ada395c09f1e691c8e05380a51cc11c1e3aa87248e0b067c87c46f5834e4b9a326c48b09121932370c0a51eb11b7e006819f032a0a9c6cb46dd854e1a9a36ac3db069d1b4e24586c3938e118a1c4c52d07111af60f891b88d77122c2448e2e8d730f6c41246b7814a3d5a35ac0a520e51a5611f87448d27004c9474691814e41ca347c00b1bb1041600880131d9102e608280b88d173f0c15390588cef1d7c27d427d800209f2326c09f014a3d72325c2a70329191e04f8f368c8b027c79c4631813e3d62315c09f1e7d18a604f8f5a8c470dd46e24603814e41d22f3c00d1ad5178e136816e816f087c05b45c786ee171a2ecc5af0b7610b22ebc491069d16d6244848b1eed16b624692628b57163c5e245a980520b2c0408411078d169e1e583c70b1a158c2a445a588360b2a2d1c28d0de116860a7815300a11626087810a8b0f06fc0b5457b85be0b742bd832905be0b7452745838a56208c1b183ae8afb00346b843ed87da015a2bdc05708aa01421f0c2fd00990b2e1f082ca8aeb106c48142a584fe0a922b5c2fd0a41154e1538551a2660802298c3d124ed149e12b868b02dd14968bc82b50a430bfc0b8451b8b5e16c425e45058b76170425e44ff8eaa1c6a27ecf050da23bfa27cc05305c6015227bc0a7097711e425d847c89db05440a780c88977158425e44b9861a1d8225ac5650e75103e054840e88df0ddc1ba8d7288770a9c0ff4413879a4b94043440f84c608421fbc26115290c5e009831687cf02a410843dd80263c1a1ddc4cd06d90ee63ff86c887270e4c26a836c874f15842b483c887131ca415587008677002c6b84333883a473218bc00b1ad90c56014841307c20f1a189c00d1acd0bce55a82f286231e4c1e541d18a8607740e883ca85f73b5417cc00b1aed0bde04f80cc85eb0fd467542f38b4a0d32176c4bb0b7212e2167cc5d08f50b3620e8cea85970f9c04042c78a920072161c2ab03fd0af620e82af86d647341e380bd07950a9675384911e2d0a86283916884ff12242458eac84fb11941a78515079a0f220a4c19900ad02360a4808c84f700a45494279867a1ee213bc38b0bc5093e3cf83c683731dac0dc40f7889203da126c28312e1092e0008a16848b17e48bf42418abe27a2113c4b12355088633790108437004449b42098bf228c2103c39714a507ee0158a1883ef029c87a41e18cc6089a0efc02914b107762fe84f683af02942da41bb8cca45b20d6c6650a4106ae331846e835319bc65a419d814a03ca047c303011d063e0158a1a82ff0c3c52f417d8a1e0cea0a5c33d0fa9050e28283dc8277116c0fb4139815215d209bc56f066504ce2888240826319bc885412f8cde4ada08ec663045e11bc14a8ca2822f0dfc1a6411385ca15ac39e40f98472056207bc44b06a903d6136817081e719a41328210818307940e4409381ee093c8ff878e811f1c5c2c88760811b13fc13f9208810f00a41e440858cce138c23e40618cce137c23e401f884a291200ec14f02a60cac2df801d00c20214046819900b203042e4814f010a054c0468199003a01440148c4b004e16dc04780f3029e02340428153003a06740178061003e231c45a88750afa0bbc2a98086811f053c00e8085011a06640a98051004e2f540148c4b080e03d462f408d810a00bc030801f029e00740a9808f079a28d40148c4b07aa023443d88b701260b1c1778113023a231c3cd858716a9023604783cd06560cd400e8085146a00a462583d1187a0d6400180610b6e0cc40a985bf06460e9c04686f30a521cf4416811709421d843af8c6501f21ca42e9862f1195023600e814f010a023c1e68a350052312c1d383d5005e018400f815318da044c43a808d1169044e00e808f010a0f3451a80291896009c2db85c901e7044c218408d85de15f4046408f80c2053c0a9808f1166230c0798872811f0cac030801d02a616fc04780c18e7a31b404980c1022f045c37c86f51175045e45c86fb11b1030608a8093003a31b42df832b0e7a01842db83230ec21d7c07c80c0822b17242df8341067a0fb207cc1530cd2197461b8c6505521ca445c40c180c200740a785c502a616fc0a880c118ca1ca443f88b910ca0aa461b85ab062e300c25b80af11990306198832b0b9216fc19a83230ba617ec62583ed0a5220b4250869709da11d2049c01d18da16fc195873d00c2054c41e88b711a60aa437b8729186e23546328663045e11bc1508698811f024c0428049011e03e408a806102a620f42db83230bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f44312c00d1b4d0d8e5d3836280cb010c052820511023e94312848b000247ac41c884f0b9a17ec2318465097e131c28a834f069a1d4c1e6837106ea0f147d5879f00ca1b3c5048fae91030aa4610484182ba057c0c1889e8fbf09a40e081708c4b189410285a7801a169a3c3c529222919362fa81f50cb1189602182050b6b027c79843638fbe381a102c363040a30bc369884086c7081402180a5185e419a102c0a5040a16d4020852d14a21e1c156852d008600141a2888108ca296c32684c710221e043ef8631073a160c1ba8acd0c4a0d8c1de8aca906717ec3c047878a5a294431545b58aa620cc2da82ab0a5a224c4c3889d0f0d20ce00982048b6b081429691490a5a004c5288832840b02940218893112a154c1028043055a224c2da809f1e86226402180050cba174c2fd8b5d1edd16d6021809f0b6a242244ec65d112e119244cd1211ef1081644980a50086225402188930a5a0aac04f8f75040a45242328f791eee11fc32e8812912f11fc409c1ff10261c0244ac09f1ea5224e2458908912314b429590b28c57004c315488f87fe2bb2446c52d21651cde39b871e911307cc04d4887801635a2442c4590745220604f8c0690ff3c6443ec0091bfd0c3e187876290f7027c74f4879800a49f243ac41b239921ce2fe91c090df2f446d147eb8a8e0072265c7eb099521b62948b8d149121a60078eb090cf14a48a442c7801236ea15cc3230b7e0cac15c82c690cb027c03a48638a5640c2430c21f05852176154855090a71d8c38d484f891609f2426c00f1dc9212e77080091b85211e0078ede8ec3165c3b047d5814e1f52370c41f25e918c631880a10dc121165ae86249087107c8e6481988fe206241dc00f1e4d20ce04f8f4a8f3f1e7c36240658dc601942fa81f524e92066367869a9023029404f8f5e8f5f02947fe479b801e3a82315c0a50c5518a605286288f0f027c7a64753814a3ec2102c52d1021010e10287ad008517562b483a98ada058a17ac0091b69010e102804305ea0ea42ea80050ea6028440c8f4f055a21244198f4a8ea7081402182f507521754617862a8bab02943d6845d0baa1f7c4ee818506460cd40c7816f039e107454845d58baa30bc31845d5868a17543d7875307ea1e1c8d881a702e205b40b9926b06e2038c1b64787813e30bc7ad475380020dac42c85bb0b66172422882af078a17f42a443a98f5a1e1c3d683a88c8f16ec2d984510a920f121d4c3a9030a05bc11f8f150f350ea62d3879b068a1ebc32383a90c89169e04f8d7c87530dfc55240bf8c8602fa105c65d075107362968a4c8087081417a820b00860734000809f0c8a300c15e41cd8416010c0e6883f083a20ea0e6c001083e063c15e883f0c89010e10581611086010c2fd85fd039a1eb4052809f00823d6c3a98eab054e448429681b1108a29941de8cea8087082c22e80050002174c3d68847014a027c3a980431092212c20e85a690973e247ad865d22422112424c4891211211e00280011032199404f8845226a3d6c60382bc908b00047c58c270579210e000841f031e0af441f80a5013e33ac7ad91351f1520fe2458a8484170014105883f1086174c2fe87ad0f3606cc42248438f5a1e6c0d988430cca2116007819705523b12421c00f032606640af821726423b0a105c005107e082c2e985fd0f5a06cc61789531083029404f8f6084171eb489e8c2f001e0664105809f1d4120fe000883d883e0dac8e68371097e119c28a907d078920ee0078ebe8f2b17f48bf43a98dc61a6a17ac2050f2a1eb43a683d1013e0bd41d48f3c85eb027c1e885a907560bd479d4839814a3e9a3cac20516ba1eb46178625814a1e522e1c6250c5e197403286e30b8520ce1178ca28b4f169c8e648318dc61b1240ec66d22d51ad60078f08840b029441980a7040a1ad440e87768d6b1ad461788308d6b1ad42a99032906702940538833106b002c6ce4833814e1f6c97c4831995e1f7c7ff482d9b620024767482982be044e34d81130d31207662887df1f2d20662fe914c8fbf27740c2815d0fbe056a3ebc21f0ee91e9e4c280208ea7000461582bd1f190816102872b185e1ada102c7530baa0d143d787d70ea61e9c05387f5040a05cc321881d24d63aec1b8836b07ea29e2102c15d02b605bc0b68aa3130a081418288188faf1d4c05380011052184415e85fb0fae063c415c00f17d520a63a987a7014e3e5c40e800f1d752076000841f06d60dc41a5834d079a11fc24887ab078a17342fe87f51fc6190c93585df02e61b3c36d88070d2d206e21581c510ba1d123a9c7a70ea520666578020901f0a341e047a7903217541a287a70f5f17ec3d747a7814e2064617881b014a41d4321880f06d647341b880e30f4d206e0538819185e206c00780a5000232bc83a8ee1083e06cc1b591cd12a64b9c28190791cc216962fe85a4903702947ff4819985e029c91487d5814a41a203ac7d501ea01d4675859d07f10af62fd82bc8ea748a43a948138e4e204a40ac5fd1781204e10b869c90230aac53f480f87ea107c53c8ee0901b003c75c4809814e3f1a401c00f1db920060078f028fff003c77d479b814a1e6a03acceb0faa01d407a47fb89d20dba348c69101521ad23fbc1b712a502363b5808c8d630c3431a86b08feb029c7f047e589120bca3edc2a70402) (ReplayFast.packedGroup 6 0x16dc2e4842d0e220cd419181cf01e91c460a9814d06560cd444580788a931fac034814d02a22a9a034c06906560cd444585490fd601a43dd89448a931ea40eb87ea80d31fac0eb80688497250c3888cc080d31fac0348687229e1fac3438797000d01a63d48151029a00043f580e7047e25544ee85490b8a16dc2e487bb085e0e844ab824b253a17142e483a1128601a4427424b8b8a17244ee87bb0742092c8d584a3118246aa125c5c50b920e844a1800d049523062e285bf097a23041aa49578b8a17241d08be500d21c4466091ab0942128c67991cb182525560d391d4929f0044427c00d16ed15265f0884f0a911fae3f5894f18f625460068b80929f1fac009894d80162e2a4a1c711199e0dec5c348c186560cd48ef48ad814e1e5a3f5c153029a0cac19a8323034a1fac01388ad14751fae427882b0fd625044608bf092830cfc40e482b8b6e0cac2df8323105523060078c8e915b054c0a6842b00f1213e19185b7065616fc15a801d0f76151a3f5c32b066a213c3f5888b804e0692415c2bb0a9600723f5c1990fd620aa427c1990fd60cd419186110396054c0a68077105744f45ee47a98b6e16fc3d447eb836e47523cbc5b7065616fc19180a50f2d1ea62a389408f2f0ad43f546878b8a16dc0a68151067e00141a180e701d209b427545498022329a27fc66509fd11ce5c8800917d510ce0058b76856f00240078b8080d3054c0a680688497171419886f102a605345bb8b9517462e7c36888c0822b10940e540498496012408a914f056e001c032882b190d0ade1a2931502a6053415b842500f10ade0a9814d066a0c8c51d424b80920d1498a83cd056e169c0c7824b00ca00742198ce30d4a2e42219c32b064602a415a42b780920adc2398345262a0cd419181cf0b8a172408a84330a920e8c427800700ca250a2a4c5c50b9206142a4839b21e20cca2a4c18502ba174c2e285b7066216fc2de85f30d0e18b437683cb22fe1522239c049068a4c542198115000e11cc2e942b78092045415b8043000d0ade0248345262a10cc15b471193122e541bb8ce888670cac19183b70bfa0aec00e42b78b92066419a82b713ba46e215bc115079a0adc21985c9068a17141cd8a3d0e22059c67447118d4a494c5bb44338b9216dc21983450b8a0e6c0a9814d19de2e6c5f8837700d3268438888ad00d2222a388c153029a1ea215bc5b706560c8c31d86390ba61e5c00e8711056e45743af49458b6e054c0a685c900ee01e40e2842c9287338c0068b9092830cac191893e88e70cac19180a908e624fe15a801c927324dc90a8533010124de25484af010124c6148892d83da06320bec14b02fa0e3c2d1815c9253198c97d4927871e0632492c569096d248e0c1816e8c4f05740af81810c4d24860a586ee923f245c0b8830b0099246e0ae82d702bd246637783c10a1611e248bc16f03ce05c248ac5070a1a11e2489c18502b907ce0f9809c9223055434e451d88961472487c0290a95223618380ea85630ac424347f98fe23f1444690a88fe31fc485e852f1f8d1fc629585291fa114d63fc87f10a69241605384768ae715cc39f40d581aa001a2e5c663045e172a0f7c1ed1209055e0f781f302ad0f8614083e0921706f490b425584aa089410849038386208247ec0c9019a15b409448f78cc6084a47ac00b1bed23ce1ca85f291e33aec784852f1e3523be47788f10a5614b484c48f1a14214bc84848ef9f863ee42948fb691d72a24219486390c640ec7cb852f204d218e431852d0a523e52431c8631f4123a633780a908f523964728a55178a0d6230dc44d0c5a186a472c5630762152a46fc0a911bd19fe394867e91bf138c13280ee91b323548079015091a3d0246ac8d524363d1a46ac491091640da469cb390a910f9e33783e691a319a410a48cf8ae604a2466c26102d5172e2e582129197198423d46978cbe1a7434b850f051a1bba463c4d501fe039a461c661094211e227fc5f909fd22ee2b085010b1a020205ec0bd235522e6910869a916f29a48e983ca817b0d6405e847a8e3346ac1aa85010e3122d61c892830bdd22ce1f2835491570aa46d348a584760572451c48b0da9191e2258646902b0d0440a479586821e520e8c5fd03a109e613c8358881f199c20743158bf60c52150c511054122860d98f20913b0cfc87b465b80520af20fac1f50cb522660f682e5034922560058dde909f10741b54645821e1912422c45726151ebe1a088728e9b08fc8874645842e033a2d3c34123c114c620f836a862300ac18844398cba285213ec4c7221901962d3843904fa1ebc032848b23d617747ed434787fe118c9218347075501960028065048a10e413e87af0da61d3429886448f5f010c21c85b504fa47ac7e24631834e05aa315c00d1af109f613e85a78872010c2d385b4887310e461780430c56122c93186c3102118ae422843980ca17f442788950c5630bc21c8b830c6118ae6178899113a18ac24592630f5d21166178844913b01942fe884f0c5718ac44ccc2f0086224c2459263112a2046052905a8873001403285fd22fe30bc21c8810912b010c617827d11251ebe00987ae8c5730bc3154893814a225213ec48b00ca17f413e443986ea000421c483987961c3c31b4753898e303a21cc8250872008a102c2172249019610280650086)) (q (ReplayFast.packedGroup 6 0x1fae0b6816f02ba056c3eec30507311f1e24b80808f77067c5bc87a98df206523d3d14b05ae077a3d1c5fb0f2f0f94081444f889e07ca3c9ca6909c2092c20f841b08ee0e9c15c47918a1e1cbe22580808e3313948e647119b7a0dd46df47078e0e188e6de86231b7d1c1e39786b186f60dfc8254687911a050232dc7a3023518d629d83c8839707940e546278c4e39ac1538e448c4f0ab41548e3486370c6c3c8811a8c3b078c04845cb86520cbc11e45c98146128c05e45c5a39a29ac2c780808b7f000c8b5450d8b1e158424b827b0102022492840ad81d203bc28680ac8b6f475c27080d708e516ae2c985990441169613684e9239a0db40b8816f0b4a0f3c2f6801d0d621b2a2d2c5b10a1e0074365863509711686321861c8a8f19942fc87068a4b11241ca835489db16541aa844906ad11ce23c85ab08f910ce33084a101790fbe193828911f90f867f382a91f510c462fe8310817b02f423c43b18896115c1044315862a14ec0404015802a172a05ec01501790e6600a87a686af005438c4335802a24da198c0150c4d0cae00a8938864b005445b4323802a239216bc01511750b2e00a83e0857b005448d42b9802a23aa15bc015123d0abe00a884085370054157427b802a1f1a13cc0150b49074600a81d084ef0054165424f802a196a125c0150579075e00a8a72831f00543c94175802a09ea0a9c01510e1054600a889e829f005413c414d802a0d5a08fc01505ad045600a8276820700541274021802a008206bc01501ad030e00a80c2812b005404a4089802a0222040c0150101013600a804c81670994468401f8056007a058c0e9015b0a1407f408b860a01f2034c52b224d01261ff8a6c806300ac42a401d8cca1b2200ac01d002a01a40af401d865600c400e8323056a0054456814d02a2278200ac01503ae0124018801d02a605341958335064600ac03b8079084a072c0eb89748063054c0a68335064600540eb8031022a00540eb804980920adc5ee4049801e10ca018c5b70b7e151c01887bb129a004c018c01503ae1eec63d81d712a1005600a8153029e02b43d4803100521f746508153029e168402480528063005405680311942022c00a8ca7195e019405880b3002631c2045c015015a022c3d44031802a02b43d48031194e022e0c78be100122e12018c32b066a069400a87a906620cac0af808b047a027c2d38030815b00543dd8ca7001a2e12018c01117c1005601880150f76029c0a6815101ce08fc8878c44806300541a180a7000e17242e280ad0f76040c1cc811f049616fc006894f004e01a41f7803116e5047e00a80a70b4e253a08ac02b00f2045403b403182a6053c1928969117a00c451f4103802a040c053814d029e054408f80cb09da11a410b92ab01d9047e00a81f9015a1eec05385c5066205342e48335064605441cd811f06f2039c137894f13ba05a40e286590be5047e00a8103015a029c0a68151023d040e195801d03f20c8c15a40ad929e005405385c90b7e2d040ba8103005602b20bac14d03f200540a880a701d20c8c1958469127d040e00a80a70686001a059c0b30571005600a81f905721e543d440b3829a0544136868701cd0056059801506b617142db814d0b7e054427580ed047e02c404f84b702060fd40ba8065053634ec66b84c7248a46aa14dc5bf0b8a12dc2db820123960a54606801d23260d620bac1f906560cc411e85bf0b8a12dc68c884f1839040e00a835b029a02c4000815300f205d40fc801506b602c415c809f000202cc14d85fd07961454081429b802a0d6c45680b082eb00445f5410388ce11942638d3b091a309a059c1f9057200541ad80b3016205440a681f9057202cc07484bf06560c8c15a801d0a2a119c38840b38f5e22b2031c17524d50056031801503f20ae432f87970131018e0fc806308e6019400a808b198102c62e285b7029a05446564063802a05340a880e7047e02c4031910f1879018e2398063029a054407380e9097e08fc886910f180502c60fc808a815b0fc41ac408b8fd60ae2031c473029a054404f80e7047e018c0a7815124f2034200ac473029e054400a809f0196018e23f814d02a22ad4074401583f200546098b7b001220ac5e7405d871e46aa00ac1f906560cc411e85bf0b8a12dc2398153029a00546228c65043e123445789b50f52063c04540158b7e171425b847303f20534195832302a2005410f8cf300ba02b405988ed02020ad447f405d843e16fc2e284b703f20cac191806300ba145449f405d829e053448e815310ee16dc2df89790a8e063c02e8bf480c70cac198823d0b7e171425b85b702a605340a7833502a2122c0588cd710be236c1ac91ab02ba249c08188e30a8e0ec40c788e100c62fd2081c151029e053446d832b020e149414d401583f20cac198823d0b7e171425b8153029e0544445848b091a335c5cf810311ba005443541038b6e054c0a6814f0b7e0544057811111ce2f2408187dd0a8e23ea445c14d029e252c4da810103fd11ce2398ce2909f087c62881f9029e0cac1918151056a0a9c47c8a99015e2522239c1f908e620ae0c787a88fd730d43cbc5fd0f510ae62db82b88e2305340a880e701d209b42748c870026338a343c795115915261eb842d833e284a034c42d00d21fac4158687048910b63f580690a92) (q (ReplayFast.packedGroup 6 0x1da43b5867c90670f4c913482b906608423d3c2d5040645e2144c28910551c66141828907cd1ab66f080091df90ef61a0914687531b44356417587ae1c12069c00107ca452c459817501a6241c1c5841f08360ea4040417582ea0ef43d344cf8846020224cc499099e11d21e2c79d00020dac38c811501022ce41e243bb871a0eea4dfc2ad150526f60058dc89377003c78949b9801236a23cec38d0f391fa614787e8936f26dc83c852f20d126de295852d20e11f260b8816f034e05cc3e491b0936b002c6fe457385ce15ca4d3c0091ba1268e0048dd2933b002c6ed496f8366076a48ed2a72115231e0cf89908c9b003c75140d1965a03422f7c64d0bdd22e645c89a71d9122e60d881b72025222629b808086331a6434e850b0631214e3688a6f157920ce15882149063231c077479380e234c2346c5630d1a152a39fc26d01dd0bc622b839a85df128c8d54145828a0bba164c2c905e115962b2873e84e7029c3c9409384e6024a38ac4ab11711c4633989a28d6300a448e455f8d621c42275c5b309d50b4e169855e8b6f029438a459f814e16da18ac541062911161a088328647163c1914019888a006223dc65d10610b6e335847a844b029411242558142095206bc0a701ad08ae050822a80bf0b6c02f44498ac61122059c0a501650c3e2cf830e907317ec41c472588b222220f4c66d0e4a214a03cc00100fe01e44b7899d03d125be000896f070926ce185830501cd26c61bb837502f5141e2808506935f0f6c96f49ad8b2a165c31b444d889a18fa4d5c7550d8126a60098f7689d7170413584ea934f06cc77949a58a06116404049a383b21234248904e9343004c6df457f833e44f21aec57f06b9267e1ed92768cb70a9c0cb455f8482157c32d499d88aa0d524cdc2491ff5030e061927e8fa30bfc48d82b486bb13bc1ae84370997132c3e849998026404a010c2ff0041155e2b1858d0101124e2ab84928ec3137c8b4408f8152099405984e3011e2662207c40f04c61d824ccc66f0d991c5619f82650cd202cc38a85d2932f17f42a183c2927324e41b6479189be106c3c8836c932700ac125499187ae059a4bdc1b7230d1826321860892e7199c23e475187a61d441d5496d82b6239e4a488cc9083098448b88410099201e20d8411066a239c2aec11506b114961c785248ab700fc1a7810f14c515562aa855b0aae15644b9455b8aaa25b42af8b1c8aab15542ad855d12f51d9e3b391c88e1b37540328df88527144c14986ee83b33d5c7ae84891ea1017e3868806803300640ec805f012125e6053866f04c225e24c7c5fd0785262e04085b10b66030c335898a931b0f7c040491d8bfa1d2c459914b08962472286c3c305ae473215ccceb09d2199c1bc81f70a1a0ae24c5c4dd1313029c23e49878942232a498c41124b11a6e11d9159114a24c434d497984221d86158813086071b2436383030ec10ac616a856b122e25e2115c22b0561260e01581d0930313644bfc49d010125f6050822d023e0842221c053088601524bcc985009925de05380bc92eb029c17e4971871602024b7c44b08b201e24b5c7270bf219943aa84ff0e3a145414a8b4508c917562dd85d48a4b0db41b5852512710ae648383cf14d6475c05385b703ee0ccc42185750a6e0ae24b4c66b0b91259e8bb809f04c208b429047a380521e8a196c0eb065a1b224b2c3f51685258e118898a8e9b1d340b749618fbe245c026495d838220824acd17712b1256e05080148613070c27d830902e125661578957846e01324a8c0a90029253e0268151129b06240ad494b880e46c2128c2511245252611180208f4f473492c87a6928b164c1fc422584a60894106494389be24fe23e873588f24734535858f0ac2241c04047158b9a4734366859b060618bc38a44bb8cce137c25d44938e6a2ca42494279805209e2165c2d5059511262c784490101143e28786ec927316541ab42fd8052074208fc2fd02be0574141811e926f17f461a492781ee496248fc21f264124762fe81d706a215041e4491b863a0ca40e448ff87b6067c30748fd8086227247dd23924ae0e3c2ca88e68d4b0f6c35248f983ce072418f818c8ca71d542fc820903d6194c97748ed851e0632475c4510741096612c86c891cf0d548d58449066905361b5836d08920532472c53b0e1e020422b863691c717f459540fd86da03a407e83a291c309b407a83f901dd23767e280291c71113e03b844f00fd236e41082670616039a468c8d106ea47ca468d1e31f9123063af8636917b0f6c1a548b786ea22da45dc6b91aad22de1bf8de091630aa43f34125824a032a283c507019511ee2a1847a915f0c0446f46a387ae284a2c0c5810d4522b63aa85f90c7118d62fe863485df1da41778bae8a3b140c28e472585661c941848214913f009c0a041e5a37e079418e81ce8ebf0c343af488d893a0d62445d13f14860a44438d231247118762df824a82f725bc0bd861c802b005449444a58cc21294458486b872e46aa42fc2a9211d1d3e04f80ce8d471a8c3a748558b2605023b6c0ff01020a142ca80ee89e3114404042f18eda0bc430986f70b0a13c230ec4470c39213e33384db08f921060b8830b130a039c0778507045a03fa415c2d505fe0132290c15f02ba0834290811e8cf707fc232867b0e0110ae2158c5906dd) (ReplayFast.packedGroup 6 0x2e0c4a6435794261ca41e6917085b30db449384e506ad08c627485b681a312c4068835881ab028419e89630462275c25880cd019e0b641ac804701a9144e27486d9079e144c364461d8cce0d0c053837904da25cc36685d30b221c4c5e2405f8cde08bc494812f00be0c622d5c22d066509961108139011e099446f81bb0b55167e7e2800d1b3511266cd8449001a3f12224cfd30b3e3f544bf8fb7129a24fc1b6844906e23f643f581730582250a224c61d0fe60eec22491cc92ff167c7e98345127e0db41e785b90b6214244abc0a7100925364a68f94892b19840538735092924fe2708fd28c5b02a433784e1127d167e7e984e10b3e0e4c06b91cd0cce19847ee83f51fb625347ca8185158e277495d81a70be228743168fd6929b002c6cd494385723f6a3c6cc3b1fb906ae350825103f2198c117893d0f1a01947db89210d320cc412d856b035524f613089289267199c4a1492b898e2af248dc2b104210c9633583f307e2128424b85fd064a295a023c571008e04a2486c4e112090b3e7288e4d059e395a47ccdad11cb00446b348d78b221b32467c2a9032922fe154912e91570a9c45548a9801a3692453c5930a95226e830819922792226294852f1f51220e34380e890ff002c6e648758b36092a416c167169a49aa2d5c5ab17891e3e362878f0d99204e27080a701610a1607f82850eb90b9e17388ce901f129c8a547ef89d203ba221c02908851f4628a8812899f00a425184cf0e12110c3e7c45906a9133e24e822103be02541aa4415882a133a3c8c35506b22e0c3afc50907411d7605391228e7b142428181388e6f16bc2d884b68e5f087c168471b8b9a18ea38bc0a7015a16748eb458f86ce0d6424b849d06da0e2c43a8080816302c407745638c6e128c05185630b1e470a23bc5630ad211da384c497049d04de09b873d05c2057a35fcf7b0e523dda345c68b054e0ab4833468b9f4a0aa47e8464d8b960b740d246378946028c23b461d8942198423a451b88fa11dc330851a8bd7199c3c8879e89b3057c3b287ce899b14044bf4411a1961ca486343678bd6136426683c308220d9c4c083528bd7496426c84cd078626041ac45898b1a053c28082d707860e2c1aa455783da30b22aac0d30779149e1f483548a1b0e3c2f744b38b12033a22bc3c3093a265c3978354883b02042ab873687870f8c4c643b1813a07cc09d832f24cd0d461c5838d010209ec273813f00f203a2167c2cf1c9e3954368835108c6469c33e85dd097e085c725815d02e60b042f0837122d218045ac4351859e393c23f8359079a1bac71942cf9caa0d4472383a5059e05cc1608371235611fc25191a7043e388a167c2cf02b90d46054866f017a11fc8d3821706670f9c08f812e859f393410b82cf1c92469c23f91ab06e20d641e680bf263e1ca40128e58859f4c7c3948e59234e11fc24883d114ba388c72780a30cd60b3a166c4e318ba25ca150c6670b91092e35f87be8067092c20e836b005217ec01982a103eb17ac0fa42a182b61b6c4f14275842a0b541084033859a00cc20e85fb0c7618dc4d6875e849f14f444441c9833e11020a2c68b01830ab41548fa2806717ec1a091c1132617ec20e80c10066093c199814513c227ac16d836b0a064ae40e4853b07860f3425f837117060d2c4f6846311b2438c246864c83ab00246cb41c981020fcc2c683c2831f124436a4145883a0dac2fd861d031e0f0c228814503d61d6c08a418f883a0dac19985030bf615044724145883a0dac12787ee8203265408088d6818300041254033854208b420e818f132617ec1e3836b078614ec2a083330a06020422b86370eba18ec150838b0722265c1d887790e2e0d0438480c106a2072419781d50052246c59888f90e82203c25f89a50a2a085c05586f304de039c0628555238200cc0a2882d207e09c68db8ec8828b051481f899d2642272a0a2c87f21f626ea019c0331c86399c72a91351d3100ce0cf8271117e05140198a2905a6291a0a2c8a71106226c4548275028909c649a8933121a24f4495827102890d460df852712ad03061cc80c0831f0a8420e85fb13260dac8e684e709aa13c4127818f08a20d4408a85710ade032c06e84b30e3e1c6c31f82b10cda1f42259c0cb05160dac8e684d507461d7411b89e3129a0132150c41d13ca12cc06680cf05420b6417381230a1a0dac0c784510e3e1d6c04044f186d6473427384f08a1b107415085fb078615041b5808108ae274c31d44b3883a17ec1a081b504f20dac1a88997078614342b0838b09650d461b5835113d127964f2841d0bf60dac4f7893106a214324f7c9e5083a06d413c85fb068227a44cb83c30ac212ce8e084b293db403c0078eee93d30dac22889e893d710742fd89e1257214344f4c56907e5279620e85fb019a033c150827902522cc42b883c2935b17ec4d6833293c746fc0d281f10c75278620e925693bf002c700457b800201342bd82ae93b706040c1804c850f06040c182af047201320a1c143050e143c1b649d987a2183a4ebc23111ed275632f87390d31274e0d389d1a3aa057a4e7d1ab124a0d524e6cff91397002c6de43a7874e142404049c98e861682285c50b02711f1e29e85370f8e04e24e3c00d1a9d031e063876e938b002c6a9429385261a7a4e1c4c714b5270624486c28ed7)))) (q (q (ReplayFast.packedGroup 6 0x2241b3c4e1014e29ac8eb929917060e8c20d859a857f003c7c742b985be08f2063c0c703dd031640a80898c5a02241b380c505723c3a062c0c506ce022476f82bf1d9a11246618f10857f02241b384491e220aa405384e117060db41e78a0b057d0d9e062800f06ce2e0c04486c8884f0364343436794261384053836d14d6109c1d185b90a122012110c93106ce1f1c11043b58b1e0d9c05391cd076a4692378c0950c0d18d60048df0872318d405484df00c204e429b85eb0ec206d41c846c9801236ba1c8c391049d18be33385d28a4f44d4794450f8a1e17c21dfc00706e20efc36444a58716149a142cd791aee469c6b940d78a5e26fa062c2850c5d02260448161094a029c38e84e1014e19ac0fb853f110611e406b80c4894b1bc41d2862f094a2c5c77c91d71d6e0fd453646f18c5a0ae422484a5074a022414286f1162e3be46618eda8de3129458b8ef6850b13842138284897b245425e40c581f60314362c15d125a057a138c2710d8918be05384e114d6475c14283bb118a1674488876d01d1180606781ef82ba07bc0af459784660572142c0a709c20eec4418911050a165c07f44a5801e022224dc0bd0773085c4744255827219bc12a84a509361bc41dc878e811318b4044459b8a22220a24ac17102da08fc0b9885288632c8c1d5408988920222138c59b0c5e10c2044c49504e2180450b83a501122c5c76d4a17874a285c0448b171df1285e1d284e1014e29ac94c808907460afc446c23f1875180624a83a5001218040448b171b7918060048495074a2c5c044856f90ba3772044d1d72532029c27083bb0fd602240c18911121a03fc2b78882892b0ae424a82711da23b5c58b8ec90c02210633084a112ed18063008ed4892b0ae413880091b6612540048db91b6e180636891d707ea4a641b883af075614542ef890d08fe180433e47179dae00246dc427197062c5c292827080bf02a402f45638686158a22bc49708ad17ae01985ea8cd3029442040fd94d603f2290c2510a4107661a281d88203043c080456f89c21c5a1f7c28f07dd09ce13991d681370c4404d40d181a2456209bc56f026d12661f1888c8513199c24c40c785be031a0f3c1e70511095633482548637051c18d40fd813e03f2509c4e11426473250ac5ff0131284e2708a6b086216c41e742c7858e3b6220cc41924b128460058d4e941f002c6aa4a0d8016360a504c52b23b1281e7b880431ecd281605280a720b9280e00992649403002c6f641d983b21c44245907693ff004c44a49fd8026373a405c295101527ee0058df493f3002c6f949f7898e208a4fac5a91bb527ce00987ec93e3002c6e849ef8016361a4f6c00b1b090926009824893d7004c82d49e9801637024f2d0b70b923dd222dc45b00a51ede2fc86650eaa1edc2b2471d8cd607dc270853f08f2220c0568a7b063e2152226c5f90eaa113445645658eaa19942fc85470aca1c724c3c5f917cd24fe2458f7e835b24fc0d64475801635e2192c00f001635ba0eec48b09123e0204ac66b0a8617f400081dd07960c941f18475012a46aa31ac66b0bfa0262031c37b00c513e6053898286a7003c6ba4329801e221a04dc3e5005224c41a98329013613e21a9c02906a609e21e3c0290bfa18d41e383cb0a8209da31ac0290846105413b863483a3029c0e84597863e0502259c47f08be12ca2b4c031084a194a192c66b07be15a42a1859700020c922cbc543130e181c26684a98b2e295a1a9c5c10b720f941c6835302c612a409349e38016003c6b5474b87ca1d2c043808906a927860058d5693af003c77e433b801e0cea4e9c253042126ee245878c8c6305cc31849ad80261f0a4d2c00d1ac9265e0048eb8851b1bb495d828d0421264e0048d9e931b11fc5464865801a1e7c6d047ef81ea09b44328ceb0fde16745df481b84c21d120fad19b103607d48d049818012368230ec4e30c39246e052866d04c2246c63e497f801a368a4b9c00d1b4116de1e985b692c700346ce494d80223afa3cfc3ff03b5085633483030429170e371865d0f3e197404c85c319d51e7e67584e90f3d250e10b819c927f1b3c33e426589c60992494c035245a1dc2488ca67067a13842b191d691d311fc8d348e1801a36523d4c7a90c1d237e0058da48fe706cc8c346fb898e2922310c3ff0366065c1d786fb0c411e361e9834e8ef3002c6b247358016369a389c5150d930d3423f890c8b7b1984964449589c212522dbc34f075a11fc28a88e88b3f488c7e644498cd613840fb80a70e690b9e75982938012364a0d5c00b1b29050e073877901d501162cf894d028609b44a6804502860cf40b8886519d613a43f7800700e6167447041438b3e3f6c022894d0fd605cc0c28fd502863f641608371029b05341aa41439fb6253402287eb030a06ac7d381831242050c11f826713b608e44ea878c828725343f581851faa05c40d387c91fae240c14392e71c7501167db894d028611240228fd90912178c0c285b6808b167c0a1865d08920194179847f09163ccc8d288a5047645640678911008a0b9a0a1c4491fb60a4c7ec8489028617747e2414388920a4c7ec8489129a050c2dbcfd5022e366a0a1cac70286287c1b885bc8527167c22480651b3616dc7ea837f069a11fc2458f33234a08ec8ac80cf019a011417382928b6f) (q (ReplayFast.packedGroup 6 0x1f2094c68b145904962d5805f07dd022e067808b0d0d033e25180a3093204941dd82ee8117128c05180cf027e137407785630115033e193812502520a2c06742ef80be230c17748f18232221e02f82ba81f7004c4eb40cd81f6033242cc8591e0d1e763e0879d08320202435c5a71af516662cc91cc8ee718f42ff43ef937e416a1c4c09f07110aee0078316842708b40508212826f003c3b9411982c20cf4007813702322d4c15d438987de057215dc31702c204dc43582bb02321dcc44383890aaa25121c4c807006633ac448838905f122467618d2f1d7d21ae0b0813702320cf45a9886a842725f41094137826e1d9a435c8fb062d0f763b884410089046608c833d07ba1b9c43587c5134d21ae7708c2f1d751b9e83c8c2f1fcd0f7608c886b045a057c0cc86e7002611047e3411990d60f7408c833d11221f144948045185e25c2448c9291ade003477d411990d60cf411683170f8a07bc08c847f00261fe423243dd90d60cf444883dd0f8a25ac8388e6b1f6626dc893489190d60cf411688f10f8a07bc08c847f08ca1cd4009889091e335ec0068f0690d7058419e8525057621ac47887c513be269e4448945855230bc3538e3c911341dc8348fa9055a222454148f19dc23c6c78b82a911e22a0a435c1610a4a0aec19e886b0f8a25144d38929137f30bc02249a790da01144b8c1c91cbd25164a2896b985e1cd24a2d071245e3eca435c1610a4a0aec3b9886b12523c34476c389008921ae4368ede8ee7002c6bd43ef87de1b123b3d159114a03440f688ec85770284116815d0d8a0a0c18f83270576083237ec013215d1bc61e681028bdb05740ad821703320d5a09bc4b1044e229442b823b0bda04dc34f45638ac6299a267c3e5099d0f1649883c48ddf165c15e411981420462068c23b01a1165e0c58596859b029c16643fd8ed21dca1eac72915060eb41d786fd05460f541fe87668cf714a433d41ad88c625ac25f81ac8d0f0cd443580808c8b14a452644e38cc6029434344a9802215f2210c0a709c50f2e153810b0c8a07fa1e4c6ef13a90c5601485fd062a0f241e5842104ed115e24e85430de212a422b4285801a0a1249cc00d1ad124ce1a085fb0ba524b66cb8d9d1192352a48ac00d1aed24462979144921b00440068d7a920f00346b144a18942452a464c0650779231650380651ec5230e28883a090b300246f54853813e0ef241fc9090966296a409c26d1dd1201677080651db51fa66e180651b7915760048edc874f00246e4429b800217f4498829b083624e41d3855c8faf00246f147cd8eda3c223e3c0091df51e4e4d38eec8edb00246f646398c7221d431d47138e26169a3b0d0d721aa214c869475da152086485d473f87fe2d0a38ec00d1b791b2642180e10d911c4e0e28745084a037c4644703801a352a373c5f3217904b6096844e8d970034708469d801a37da2f9c00d1c01143e28785f2872f170437383970bdd12de2dd85c1096d108e11c869c870b00ac2d9842307091b2620f855500f11a1e130882a810b029c042432d814e0cb2316c48d016d181e1b5864710b1166e136859a8c0346ac29992150f8225c22f5c41f107d17261a180a723c1166e39f80eb0fd20ada2cac4890da9163e2d885950b3a02c22bac5b101fd149e25c86ca89c7138c07a8085128a1cfa270c47f0a2a232a1cdc39b0bdd0cb6333826d09c60cb226fc19f24a5130623f8908897b190c1d144bb833e233a24fc6610b91112619e8b52881311fc8a543cf85560efe296914487770bbc10383950932020412784dd0c6d0ed624687d686071b8c18143a3881229e21c8c3cd0e09030e24b80c2811f02a433784e3011e11f21b7c4890f190d9e02f82188603113c0b642d382ca380215fcb5919d506d624681b484e70b4c01f425584761802110c3d7006907de29491d8836b087c8d34165a30e059461d40c589d21f3202fc62d09c2017c4218221008a029c19f8255044207dc0da80a7126608840fb844925320dc4139805f014e24cc270836f04421124806902f2062031415587130e0509ce4fd912100160aac6fb42218c5a2c5c1d280a7067e095411089cb04420e94224805f014e24cc270836f04e6230c4888c2f057e3fc43f98ff6857f091c0058d7d2396368a139c0a70442112449984c104e6002c1238dda84e70804155826f80163772045c08b04dd088658b83a5014e0cfc1108255800e2444270805f239a0eec038881284430e9422481f7202e475c1fa8a6d1f2107de5c180a709c2017c8e683cf085216e44838804836b27a47fe41398a5e449a086c90b009903168158743206102260b992cc80c30f4c3e5405f8112043433780a904420c0403084e104e607dc07481390b56017c29b84bc80c30314044810d044202a401984df0722018409c89510a6e14f42f58255036a12ea086c2bf06ce04343bc8eb2821b0afc1b3810d110e3b1a139c089014e13841c98a6b253215d412780811106243424f8a8102660572086c089057e029c499836709c2181c1de83a30556080411f875d03fe04b410b810d0a2a475c1398793063a0c8456043a38a4e3b621b3c089076a0d9a15fc089076a0efc1d180c5057e0224019800f1f4225ec7cd4273965e09ca1dfc58f0112029c270833f239a0efc1b6458f874603140448033001e405c3fb90128747) (ReplayFast.packedGroup 6 0x3a1c1ee8e88884f0dbc0f6842713f208b40af819907bb12241ee44278042165486d436f83da022c116815f0332032c115c00b0882365a0f6c22b137a08ac0f692f913d20dbc508422b83da0084213822b02ca4392115c02113f208ac1e98035004210ae0058e0e884f07b4213802102ca277a213c021091226fc1b7877105fb002c6b0422b82ca3a6a0f6c44901161a3c04586b301960aa433d81b1811627c2065c08b004209ba051c1ed034a226419384390319008601080a301960b6c23f898305fa017c0d88013001e1b5470b41b18042032c051898300be022c21341ad83622282065c01301960084051808b03560f4433592a28357017c3f640cb8042004c0654021823200820abc00f0d6e169c770402182ae008497c415788b606b40d5866d045a08ac4f38295056601941088015001e11dc44e824d21d6065c02681a702ae10ac00587e51c1111de00587e51aed06ae0d680210356019419485a700162d746e0445b82320084124434980223b920d6c1ad0692022c22d80a1045a279c14a800f08ee065444e91b5033e38da23bceb724c612cc411445b8042112604589ca884f003c64f43c98792412a1aed04d0066414a1a4c42700420d24045835d0142279c2d3889d052a1a9c737435d81160d72213c2bb0042022c08c835c8793004476d435da09a0d045a94129814208b4079402180420d74914812886bb022c359802106ba0f24021889d00161f6c0078d64882f08646d243c9804204a41ae8833001646d46a543b1985e365a1cdcddb226a365a1aec35d011604a401091b5072708647e0435d825200841a4808b0ff633ac1fa8aed12de3ef21a4c08b13c504a6010833f013e001c094889d00520c9217fc15102b504a601082ff013e0d242d3808b025211d4007800b226a35921a4c33f013e001c0458325008a0a9c1a4912113f50d2667584e900e203f218ac08b013e0822094c09f0b4e17f419f866509d21e040948513084e03f217fc08b0042027c17f8597062a022c507800b185e24b218ac39307b626fc2fe879500662cac37688b5233a17ba17fc9f10413169c4f141db8c86076a0d6c01309c9049633289aa8043004c0929159114a07b40cc823b0cbe008405581ad227a30bc2da8fcb0e2a082418a81a5064e0f22104c12522b206640098209185e44f47e585f90cbe01144ec9115101606520d6d159033230bc89e8fcb035a064a104c08b03d730bc7da41db8c16178439386cf0d3106b60d383b0824b004c010812509ca06b485d91351f8d06b60d68247226a448414a8fc91f9a12243689149075219f428a8720835b43348618489022e37a2092c01305fe008409285f90eaa15a427281db004e06b485483d1222a0eac28a83f509fe194c10481eb0ae6116a0d6c569035a430485793051bcd076e0ed90a9254a39e20edc35d035a4a9473f41ad891206b2092c2ff069204941a087c4824b008400984e503b642dc85481252169076e27286a103f230bc0ed43498116004c17f8349073611dc1f7c0650b4d0e6e844857f1cd90d26045802100260d2423b835d07360f4c3ed834f09123f321cdce7b024a39f21aed0af0b2a39da0edc3ef1f9606cc0ed4349a10e420c84488c71cd90bfe2248341048a004c0078f010f6a3ae2092c3d10366496a010c0210f5e004c092826b8016377c2d48de0824b022c09284ae838f08648464125914a062411d865f0b2e1b8c09289d50eaa013413586c6824b197c10586e309562754026875908f61b1c275839a8043165c04583490bf20aec0108341005600c4212801f0ba614ec38788390c7e194432781c707e601340a886ae80430d2400980210eba022c1a480130042184409282ff001600946ef42ffa162433439d8fce824b420c012908c804307e4332875505fe0a540928021115a45e436385e917a50bfe3aa86650bf2105c3db815e8043165c17f86ef03ce00840ad434980260d246178fca86931ed468941db988e3f346218489181e45240ed83490a2e0d72272c08b0fd911260458449002620040078efd24463baa224c0130ffd0bbe2f888450be9022e045896909ca0bbc045811908920ca2272c4e505de022c08c8563835648bc97c44e585de022c08c89e88713004c40142ef89ca0cf43e282ef048e0e2422642ef85de30bc46f43898a4a05840fe82170711139622682ef09ca00cc23a800f226a22422a0c75b03d51396272808b001e002c10c8d6e89cb0bbc23ac00f08e912be0058de8893f00a41dd444d802630bc68942ef81161e54045866502c20bbc22684af093e129419585b109ca1d5c3c7449f867a127a257c44d067a23ec24fc7c5057511362268c2f106911de85b857f1cf111364df8013089a48bc689879d095e0d641e682be889b0cf404582450cca0584177801304e2003c70b857f1e0109c619e85d319a633ac274817d071609c21ddc5fd0f2d0ec6456844d0d790bbe32f82ef09621a6a177c4b1044e229411d881e825319942d785410eae295a092c31d046e1bba08cc66d0425022e08c80a3067a022c87b88f081b730bc40640cf94ce057c596911e8117046425191ab14ce11441e6805f019e022c1d085030c6e145400983ad0197017c44a408b802604640518a6702c2128c8d582a10b5611444788207093e0ec4045847700be15c406580db019e0f34092812916b2))) (q (ReplayFast.packedGroup 6 0x2c6ab8dfd0a923802146ca4d1aed035e6ce8e0101ae37f20d5c15f0aae0572095c1ef05be1dbc0958358830f0f5c17e40cd8026254402f818706a603340d5809500260ccc1118229042e19bc05480bd092e127423f895100be116c1c88265131601347e7828d234e3f241ca8655031217da22dc353019a06ac0098333042e19bc05480bd08fe017c22e8021130e116c713857f13c9116e89289c48357004c054895106a6017c01081ab1f9a433c7bb8e7f055a4514007852f1e06169c85741ab8026033419982170cde02a405e847f00be06ac3ba8fd08357004c0668333042e19bc05480bd08fe25441a9805f004206aa1dfce7b234e3a020d5c3bf224a1a0c3948e82819b004c066800b00be25446f340cd8026002c0d5867306a6008402f80cd1aa5115e13285c9115d112609c908e885702a433784cf01790e461598390884f0ab429787e70f950f761998223129d0f1627e8680877f3ddc35f86828723097409843538686017c05490f705750236046868085f309147e7420d9f9e09147e542098b4e3afa0b2c0651011028600580a102ca36f4104805f041a003c6b483110ac63702106c00f1ad208341698dc0841b373402f886d1b85082600589a102cb0594005820900be083400985db1bc9083600987b51b3108260b2800b014208241068d570026354c17c83531aa90be69178d4a841b083417c839107360d4e019879506220d4c0078d2f1af10e6e36e8044872300849178d7d245e0cf42928d9f118e0e161198da1123e21ba17cc7db1b390836010820d00263612106c013041a0be46ef85fd1b320aec01583158722040a17cd22f05b7004c6cc42339b4a09146d0420d80263782104cd511ba608246e88795073508260108d831b2e0a9c088852b02150596050800b04120594010820d1a92358415480a7086644746ae420d80be08340098dea841b017c01082a900260aec6c285c91b3224446ef416580160284104820d046605947058d2f001e384411581ad1af50b4e36485a6846700cc0b2822b9c0237dc9178da6841b4a2c00980211b0a37ac6f082a9077e3662104c20900be27f2104cd51004237741548d831ba60efc6cb4095812a10cc0fdc66b012a115c16d41ed9e42091479241cba142427c3978f66835b107c1e285a682af00cc20f81fb00f60c2c0e5413f827e0e12066c0131b0a063c6f340a18026008400580cd0142002c0098157004206b43ca820903da357c89a8d4a8413363c89a8d7c83db228c02f8dff226a36720d6c021035a07b46a491eb1aa907b601081ed1066361a0f6c7ad035b017c6ab88331bd9055e3ed8d988143002c0098021014203366a78d811b7e017c4518dc28143004c0058157014203346b082a9001e351c20f8ceb2242357a066c021019a05946c840cd80be00cc4518e010fe637ea050c0130016055c05081651ac1028602f802105a605946c889bb1bed022e3c2906e804302842d5802080c317ec1a1862e804306b4050805f011634b406680a10b920d0c3e281ad00be008400990671cba416c0308fa4835b0284010805f0016004c0abc1651bd503f66b4800d1db903ee0068dc4819b221c05040cb84660332051c0dd01b203f2050c0a3019603ec04580a1041103ee07d80a3014207b406540fb8196028c07d87e50142169c0198015004206b40078f2712a63b0207dc0cb0682028c05091e10575028e06580a301f60d045a9808b209e008485088bf1ddd03ee05180cb0156055c07d80cb0146008402185a7001e059478d41ed8b4e0cea07dc0cb06822d4c07d41a1985e1caa07dc0fb0147032c18a81a122b2066406580650146169c89e884d00660e22051c1a10196214c03285a70042058400780a3001611d4661886a814708ec45280a322b1068604581a1013e082406541a18196068403285a7065106860658065068247841d28021001e30bc17c84892292303c50f876b069e15dc2a784ef087a22045fe85348197032c4ad81a10042032c8ac8199011607b4834904f20f20f443d4911483db068401080cb22b2066461783e10329068601080cb22b206840cc808b001e07b41068195028a0f445ae80351f650836045904d04563b7a0f6d1590332233c0f641a1841a068404583dd084e398482783d30f963ea2213c0cb22b2066446783dd804208340d080cb22b2066411d808b21423a441e9809f0ab50dbe73181171a9d08360d080cb22b2066410688cf06de07dc508436f8196022c8ac8199041a233c4e5420d804221fc0f6c02112d506860659159033200840d09069119e43620d0c0cb0476022c4f881ed13d2019415481a083db008447a41a1907e0112065c1ed019608b40af819902ba02840ca82950341032e1b780cb111208321b7c8810419032e065820d06de219c0b289bc86df032c0f6836f0fa623f437e436f819608340f688ed108e08ae47e89ea841b083401086e6841b032c1068021244610aa106c021137e41c20d8c2370346057a065c08b0d66032c04581b1045a057c0cc822a836306c406585290116008401a820d11624152106c1451505068610681a103460a0c12e804c85fb1eec1d641ed83da0dbc17e83dd084e27821eeca0105fb11241ee836f00420bf4433800b1ab911261ee836f03da109e116815f03320f4c11680a10ab50f761b781ed045a057c0cc8021084e) (q (ReplayFast.packedGroup 6 0x3d4c02f80431eae1654712889d0f3502de04680b30042083c0098f5300663d6c0d992e70aaa3892046c20f016603cc050808d0026008400780b70bfa25d46178191054a0e4475d40b7801e008406d8c2f03360a94760821f239602dc0ff823f048e03c41548f071fee010c36c419b985e064647e81650b4d036e007805f0b923c0c3978f06811b036c00980b3041e064407980a1093e00840078c2f0486072c059820f032203cc050849f1f7a06cc005913d21d60b1414e8fbf043e123405b819b0119072e019824d1dd5064610780f30166028400980db0322072c617824304de06cc0cb81df85523f0a0c8c02900420f940b1d14b0206120c1db85bb0ada077c02b819902c61e8c617841f1f9606cc0c88fd081b7004c05980f30142083c02f80db093e24747da40db841e03cc05980a10026017c06d908b10be447206dc05f004208cc06d4243801e090c17e426fa14a0ed485341cb8042003c61781cb049a3be41da8ef4849b007c28a926908c9090e617877c846708cc8a540f3848607840798345041e02cc00587e90779090e10781e112ea017c05980f3041e004c83190670e52175c10e83cd001e085c76e815f0062226a079c20f0166008412180f320aa413c3888463001e12fc76d88431a5903ce10781e10052090c059802107ca452c3d184830ada015c0cc80130aaa03ca121c0b300be0784696820f00be02cc010914b071208ce24b849907ca10540ef8709012e110a115c4bf0d9e00720cdc19b0325088e1a18788841f083c4df820f016627a2107c1e1041e090c115800f185e004c3bc800b0042088c6c188fd1b09088e111889d1b3a010c141422b841e090c61082a9002608ac01080b3067a30bc0b0800b1b3214941088d9d0b5208cc980913c8457002c1154243841e078412680b30042003c121826b84d60cfc105426b8166002c3f490f684bf02cc194424d841e02cc2b142499b8648bc6ca42439db63a849708ee68447373c9708de684230cbc2e586c4841f083c005805f002630bc6cc420f80be082e059824883c302cc05040f3a27a418206bc0a50446274a066c223049a0842059c0b30096035a05cc15f02ba1b141938b5e816702e406b80cd0042097c05980f303c2002c121820b1b0e1eb46e8420b8172035c05980f304be0784005826f13e9078606b80cd01e6149412140b38166035c05c818b014a080c19c83d5009902ce06b80b903160294059820306720a54026818917a503ce1178439041603cc10787390d121c2c0f0804d0312057212fc0d704be03341358a0087ab06240ad81f10a1d097e066825e81730d4c05c4283801637642d68d9684d7002c10c8dfe84bf08c450140b98172035c336816102be057436281990506318c0ca4243801609aa107c66d0566097c10740f3800a03ca101c2b304ba20ba05cc00b0486008405c8d871b1a35f439d922f1b0502e612182230452085c06b80cd04060f540228df31be2293424680b921d50f5606b80cd00260f5420b82311b31133e3ac86c08407250410143d5a45e2d742d68dd88407080c135c01304d637a2101c56504060492121c3d50486002c19f80cd001e4a1c6b843d581ae090c4a083d4852308bc3318a2302be1b141488112896713240774477801a360a22dc021095d104e245839188260d3a06bc35301ad04de36890ce81af116c06b8477026e0e44010800b051a360c6c6841f091228921c8c02101ae11dc09b82d3051b003c0058d62826f035c23b845b051a04dc007800b1bba17ac6bd413785a604da146c28d08b6035c007800b0722278c6bb88491ac90a3622d80d708ee0b4c007800b051a14b46b244af802627b223bc0a508ee035a255c00b1a910ede1db8b3909070d548de835888f7052c2d144778b4e0aea22dc0d708b602941de445b81ae090c01983d5819a002c6ab857f1bf50e4605285a685fb169c777426f80ca0052121c0cd1405035e1a980d705fa116c1218065113a09bc01081dd08ca003c788852d0089035e137824301ae425c01080cd07aa3d92137c45b05fa090c010826f00ca22741c887b30722019444e802110ce21a21c8c065113a122c1c8877110750e4624591490ee20e4222dc45b13f2090c23b87e505f911de22d80d713e1116e121802104de47ac22d80210016363222dc4890f1a1dc4718426f8486035c137843580422832137c68f0c8a09ba17ec24301ae008417e843503ba116c7b7834d06ee361a22dc24301ae0bf421a80cd08b642bc3fc914888b710d43698242886b033406b824305fa00847b2909707ab23bc52642fd80420bf48f5845a85fb008417e8f630042302c7b68f6908ee120c2948621006a074c21a8a49098e0f5223bc7711ed90bf617e848d019a23bc232445b9352219c0098f7a85fb004c8454243819a0084121800b1b11090e06b824305fa116c06681f90faa227435a445b88b6033497089b488b703343594243819a035c0108243212242a486a8f7d0b8e37b2121c0cd004211dc066824325c2116a1cac491069a22dc1ca8df888ef004c7b8445b819a4a420c5c223031605721cad0b50b8e426a06bc353072a035c01089ef11ea0114484848d13f10e5606b8395001600849178d7c872b24a40058e0f149a0e46295873481af035c1a9c0a50029035e19e82fd250e033435a800b01ad0bf60668a01019a) (ReplayFast.packedGroup 6 0xb6c13082a484c70b6c15282b503da19bc05481af00be3bac7838eff05f608fc1318f05157a12fc15c83b308f90bee15a81ed00be0f9c1168d6d1d4a124408b42db80be0c5a15ac2b5058b003c15242b5815224f2147c0a7051d0aae1bb837b1de10a3e147805f01f90a3e02f828f134a3ae2147c1af001e0a9402f828f158e08fc1558ac312190aae5618f06851f06bc219866100be0ad478382ab051e11fc3e888ca856b00340d78d7b08660aac3308d6b1ae611bc15a84e1069907b60f68f1f001e2e0c76a41ed9aee0bec16d82d5058a003c76a814d06e21fac0b98f17067a24a4793821924d607b217dc00d1e050b5678682d51e2e0b6e02f82da85ab0b54793800f1daa0b1424f8e1f1d821a9c617829518fa3b9a16dc9151e050b561628ec1055a14b43538e1f08121192162c2fb04ff3bd448a8f0300be3c5c13f8ec10aa6259c773427f84fe0bca15cc295025e04c410b823f263e1bdc1d442b586ea225c1a642a580be02da0d7c00f00be02dc40a81ae851f35b477581171dfd06be14780c3814e19ac1a18969086602f4003849d018616cc01683e906aa116415281a3056a05540d7918911cd0ad6053866b017a127406183e906aa25a40ae82af0266236a0d7c23d063e06ba152c15f02b61d9402c820305710a3e053866b051e00346b592c91add0a3e335805f1dd64b2477d428d851e0034146428fa5ce351a146d2e71c2d07ee2fe874b03f50a2e2ba81408187029c4c584d10185002e005815881e7039c07784c9051603ca143d2191206013412b82868513073c0a1831f061612ca143c90313b605ba108d02d201a40bc3a99018831b1b14108823d031a1b6a141c00d0f8d05660068158812b127c04a4279838627741844277846a0a1c17f426f9d06017c748426b830649ea10dc05f043505ae0d581e705aa1e9c15a816b027b04f4227425f802235aa127c0111de5080e336820318fa0fdc16a89da818719ac0618478849b222c2868659065e21c20f3cb3b02b6079c0af4247a31e4af40af4233a00e30bc7cf420f801a36ca0f0c54502b906ce8d38ced058106b676981671da10686127884e832314e480c4159a5c63b2a0abc00d11c9044e0068d7e81e300246db40db843602de1898eca816740940068dba811b0bd476940639b6e002476a40558d76205a010c21701e1003e0ac819103c2036c0c881e102b20154031819103c2003c0ac852511fa0c440108247226a30ec7e1402182b2003c0c881e111fa149404680211339018e05983290322078400781590a4a23f4188820e80431e542e1400f8322078401080db004207840c8800f00ab15544f140218576003e0c881e1001e008402f889d0aaa002c386400f80aa0644007808d03c2008401988fd083e15540d080630bfa09e43d583cd09aa45a428486970e4e1822031c19103c20084019800f00aa23f42aa81a10366002c6ed89c91bb900860c88341011a21cc010819103c20d0487b824d13e600840c881e10466023202ac0b3065202cc03181e100aa058447e89cc80c702cc1c48055016e09ac0f040558322078405980550026155482f405583c206442aa8191011a07848a5847f094202cc00786b10f4601540d9801320ca27248334055a0fe41d42ee90608043088c0f0400f832202340f08161001e055c3ca80550226085c01081ad0016018a0d6c02101661e6a0abc021001e12ba031c2d11b21003e046819103c2018c0b080550f2a044c10b825f001e002c1688d7a80ab00a420f87c1035a210c1b584d3110a09dc0ab805480c7018c15d41a1985e3ef2031c08d0322018c0f083c7034209bc0c881e10bfa104c501426f8322078424f89f28343150c1444063811a0584089821700c6002c0ff82a705b5018e15d819103c202dc031849f04de0682031c1e1032202dc04684450466068446480b300c509be0f08191068243dc126c065140508ce01488b3101e191c1d0420f801e0644019805f0166414c82c8edb0366169c4a9820a816f02dc0c8405d806624c45f3805d0d0a1432105cfa900ca3e8a0e5cee302ce3b920c8c191004227bc119820f0322008410581cb0869090e7b18f73260a3612107c20b04660644010820f001620cc6c142338416064402f8021001635f49178d88841f0084255420b8322116a0e5c8fd051906460e5820b02b202341078bd1001606446978df0841f072c1238191001630ec6fb420b816606444f441cb8322082c0f08159039623f44f8420b811a05640c881e1094a072c0b189fa8397064419241a18166272a0c8c1e1032205640d088fd00be47ac19d41a18a4a002c02f8dd3236a365a0b1c7c102c506460ac81910016017c6fc91eb1baa48bc6cf419183220564005805f034247ac0e583b1245e24a420b8da6839733ac1fa833f18820eac0d091b503a6365c6d3877f227a0e120d0c05f033730bc6ce41918166056402f800b1b8636548f5922f1b79058e0eb8600822719740af81130d890566226820a82271b940894063a0ea370c82e806320e503ce147815881e311fc3ba40db80860ef205bc00f002602cc2e48edc81430e5c1c789ce811b083c059808d016e028406d80f10779036e00980b3016e0284046820f01b600840148c2f1e5e0f9424f816281e301940d040db804230bc00785c91d3902de04680b300423d7405b8f510026))))) (q (q (q (ReplayFast.packedGroup 6 0x41f288b30c8e1e42155c19922cd0a9678980091bf10a4672e87e51ccd09c67ff80651ff109a682f8e5d2096416c2af878484cb06040ad42259be620cc6ae4211a116421c7b19085036a4232103c66504d2133a102d06320ca469c82f41f7a0c64194160905e83c339a41608e6283430c7418382b6822742c485781b3215503161ad80c51e9a3d0c02f8f4700860cfc6bf8009005243dc71191d90a5208647a740bd801e044a054c2070cce2f9c0548229017a013424e818902b607c44a488f30102068442785910a7e0c8c3b940b5812a006c0f08798803725a404a866b1082003c02f834308ba3fec7a98dbf20c62e0c82f8a05065a001c05e80c320ca009c23f91a71f4a397410b811102ba02d40b9801b0581078688092770a2a0f341aa8371191a490a0d5c4d9168219340d541db884e42020e9c05f189d041e02f80b2820304044ca8935020e24ea0e6c7df04ed06b63ba806280ef3e5c03b87ca833b17e431d405387d21f3c0294191801e00520acc01104c503c61568f928137023c81140639b6e04a4201902100c603c480a80d7206e019444e8e5514123e72031c0630136410a078c0d71b6e06440789049206e018c821803312520052078d037067a018c8218245208e36dc0069021006616a400a409b802a00cc26240639b6e064404d80f1002a018c80a805f07de40da078c0f11b6e0564006902100be40dc2d482bf208d056604d83d12029026e078840320420564802805f206e3e74153922f002a026c3538e5482b303c4201902100be40dc11890470b52005404d831102b20672078c0f101ae40da078c0f1005241240d68015039a405403281f703a639541ff889d204107360d68015125241220d6c0f100520d0401591371e9603c4014904908ba06b446c89091f3906b6015834121fa40147ce82a90a5a24248a2847f229639520c8c00d204105660cf8e5481af017c26240bf88fe46ac1b882170cf2078200ac015137e3ff200ac0bf002a0564806401581ae39340d69027032240b4032801481af056480681ad204e01946d7853901ae40620ced253005106460ed87e50321005600a839b1ff90566292819081af227409440bf817e029406b80152059035e0ed8673201a40a424480d7033a0bcc10840d7842e469c81782310c66406205fd02901ae409c05f8f45045a057c36281991542089206bc0a5002a40b43378265052102fe0fc80a5002a40b405f8e4d091a01140e690310cda035c10286c4804319bc1998021017902fe7fe902902b240b413880bf205509c67fe833d04e2207481842918666126c81742719ffa0564816902904e206642208f9484e31ca40af8217045a1dd498f8f45091a40bc1329026817f190c05f9031049b1ca4304877f0c1502fe6d780bf03b7409c0d6c05f032102fe08c8f45190632048c28a4d0aee06b40cc917b02b6057c05f860902e6085c1bd838307021cc40d984ca835b0cf492992870051056619e90291446198c117829102e6057c40e819903b640aa094c009005101de1e890268007000c182830700ed04560078db081ab094406a82290cd1035613080a0819b0f0459e836c8197098456340b78b8a0b5c0a740a1814a148202ec46f055635aa025c90304ed00a601e8ec900523b341e883ab06960fd41b8835f06d63b2a01ec2a51d9e00a41388ecc8053035405b80291db2012c0f68729054a032c0198ed3007a3b5c0508ed10c8618248bd860a809700a476c80b70aaa012c70984bb1d8d00f61528ecf00523b6401e847f00ba3b2c4e18eb280bb0d641f191ab0a66045420d84f0807b0a9476780291db224247594029854a3b3c01e800100523acc02e8c2f1d8e19b409480150232033476b81ed1d3e09342468ed123ba1b1202ec03d1d6600a47098001033e0a940ca864b052a3b1c4f38487002a3a7c46c8204807b0a94767803d1c260eec4648ec8807b17f401e8ec902060f340cf805d0cca2f9a02ec5fd1ace056401981ad00ba07fa094c0d5126e07b41528ecf1d66127c0948e131d3e12344a1912481ab00f4764404b85763b3406a804b1db1035637980d485770a947678271a45e3aca06ac5250521032e06580d5057607b2065cec704e233ac1fa82c91d9a032c0f6885b10ad0b2613882c5900e33aa138c8fb1da23b5c138876703d90aee47d82311da23b5c138c6a10da202dc1388ecd01963b1c15d85e506e20a94767835502320f3401a8ed8857705cc116815c84e302dc76b867300663b4c0ff8ed10da209c41b886430bbd09c63218bd702e646ac1dc815c83ff24c40ff424d854a3b3c74f848d1dae14942ee8eca83ff00cc12640cb8ce60aec76485250ce60aec76482c5019619cc1d282a51d9e09c4675866507ea074c76c40cb854a3b3c2468e9f08fe3b446b38bdb1dae1b4443d83592356032c1e683710d8a0eb41d582c10bbe085c22f817902ee4c7c0ff82c921f50b161528ecf08ca14ac75942bb83da0a943f28ece807b359c15d8e1307b6067c01e42bb854a232476742b5856a003c15281af0573217448642b59272098e1628b8304c50a16918850b0dd9098e02f826305760a92131c40f04c60ccc10b80a90cde02f423f82b503da017c1e28263066602a433780bd08fe085c15a828484c70ad40f6826305720f9c11682db08de00341a684911ac50b6e2f382628573) (q (ReplayFast.packedGroup 6 0x1601c801d015e010c053800500b601144948fd10432083202dc01d0072014c0578553014a224c72e817520b5014e0578043014e2e0c0cd8053050e240c90c83270db609dc157857b02e6085c53881d50225014e05780431f9648bc85640398086027c000814d0fd6249c1c681330306060401c81eb0086257403680e280731fbc0538b8300861fac0c180cd013e053409980b7003a0294000803913b6014c3d2816b0131014e00e8043014a014c02d80df00663b9436e8e1c81bf02948da8c2f1dbd016e3f78b83013e029474e8eb51d7a3b0c75f81b503da21749378ec480a7002400e80530066029402d91b51aaa1b746e0405b9a96480c0224053814a260400485531b8d00e63f581810306027c0a68133071a249c052831d04ce240c2b5895d034220840d280ed061a057c25f84e7042e08f40eb83590786107401c8981104618d201cc0a51d7e3c8c1618ee4803b02bc0218b83013e0294000805b003a04ac07d8039063a0c840d2815b00a6038405b856b0342022475e8e1b033e0402029c1c1027900e600e805b015e010c5c1809f014a000402980df01c200e482f8fc91ee639ec1538111021204b45e94039814a02bc02d801d0086014c06f8001007238e47d288c70976067c0228fd102ce17f4378403980a6010c02d801d01be02bc02180a5185e36fc4498e5d0222067c01c80171059038670b8eb90dba3b7206fcb83014a00040b8823f01be0c040448ebd221e3b8a029c0a7003a03ec30880431706027c05281e700f206f4029804d0fde05343f580b7019a04cc04cc3510b5e1d8c07083310e3e0b4c2ff80990ce212b434f40e1816e1fbc05380a504720b8438f867105a6285203cc1cf03ca0992029c1a7003a03ec0218b83037a013436d816900a605240a982390cba0cc421184ad00f21e441f8813f03ad01e632e81a7003a184402185b301ee01e407086cd0e8212e449b85a1015e2e0c04f8fc91ee639ec0ba90aa82a7027c05389cf02a616ec228848282931b6c0b98043040a05240ead22f03a908160578b830086007407d89210db605cc11c815f13aa06644168fc912a64312029c6db02d205cc0d3801d01f6184402185b90b82052c3c883f1074a014c0a48239094e0cc434f4149970602bc02d8043014a07540a4864324d646c441685e10b420dc421b81990b0a46ac205815f08fe1f8c10b820508c6242441b8197053e16020a4c0a50aa6417a029c5b10f2a135c293401d80b618440578043170600040a4895d04ee0abc23d80e300da082c13685e313b60b7c02981530b62135c00e852682a7027c05383a1139d01b61578001029a1fac1cc838d13b60b7c02b805107d601b427840e3855e09dc021800101ea082c3f5817113b6055407182df239a015c1f58152841702bc02180a71706027c0cd81d5245e42c485588111ede06d485741d5815e2e0c05285b51f923e947e781b51f9905265c1814901a6022475e91b51e150526053819b1d7248bc77d405b8292016c021809f000207540a687eb094a0e340c18181026607ae2bd8267034203b427380810baa48520eac149015e010c053819b0012377c0dcd22f1b31066e00083bb056d05967d286eb20b5052605780430fd605cc0a48371029a002426f8d52829302bc5c1814924d61f5a0a4cb8324d6264c0218b8302920a6c00491b51bdd052600487f706c5042e7f980891fd902be05280af11c2029c021835b0216052415b80af02ca0aa43538702815f30bc05740fb865e0c9c0d28764815f05941568165014e2e0c021810b06b6052415b81b90a5a066c1ef809f0256029402080fb08ca11fc52d87012356130c39692f111860e842d8814b11a6257c577890115e2192405740fb814a03ea0dcc1c90e4502be05781b88337029c000835506b2191c3af41658216189405380430292042c1ad82b7014a00346e682a70d4e35820a4c10b0292059405380a5255e059402180a5001a48bc6e041658086042c44080a70be648bc34e4149814e02940a48fa911023f9a0a4c0450216010c4948624821f26342ee410b821e010c000810b008a0eec2fe8103079a2e0c00680111b3e352c6b2819f0e26059c6d0410f985e043a085c10b021e0034053819a821716a40858043245e22a2087c043014e02940068249001a029c0528dc3001a02940878dc1001a010c5c180a500020eec6e28149014a067c6a74149808600042fe8103079a0eec006810b014a027c0b381490c5243e47324149814a21e46e58d81151e3722087c0a51b29042e05380a5021e4abc085810f000a09143ca80a5001a37044478dc6821f30bc085c0f5034e0014122879510ca0112021c10f014a029c085820b17060004021904f20961fa48da904d05f600244024043821e0294053810b00ca010c82e410f814a029c085800d0fd1042e085804300ca029c617896302c9042e2a981eb0592042c0878b831f76011471b81d51d6e1e944638fbc821f029c16481eb02161fbc5c1809f0aa63ee47978fbb1f8206d47df827704ce240c3e48fbc8217027c05380011f6a231484290830a560a9c8a2810b0dd639b408783cd0292192a0f5c2c903d600040538b8305f60b6c16b42fb883e0c4430342db985e075216bc5531d6d0b2661786a8857f08e44ea42bb8b3a166205bc14d07160e3459c80b68113053404487ea856f) (ReplayFast.packedGroup 6 0x25e40078d4c826b003c801411b8446024600882b4807f0b840144019833e0f6c048817b0daa0d2c307848f09221ccc96f803f02361e843bd801881230f6c0cf803f0daa05ec47f83db01220d2c12088270ef626bc00cc01925cd02460cf83db25be183435386f70df20a8c1ed834b06e61a9422381e30ed215640a392e7002202444d887830ef6185c5b587fd026a0d842c5417b87b60d3c165817b039211741ed819f032a183c1a5829906e643e4249417b801a0f6c0cf86d5104a183c1a5867525be4b9c306801106c205ec30a86aa8597003416682cb02721b743538c911b950b36165813903921b2a165c0130392034c16682c905950b3616983d3059a1b7480342d3801e0b4c2db801485a7072400782d285f713e41654263802201b413142e3877e39fa10ac21520dd0b8617083430226004c17190131c9212ec39f82c885c7083c00983430226012442088810b9230bc16482cf0e7e3e6a170c3430226004c05980150ea2491a107c013041e0bec1bc84a30272210403182e3010a145417e8f2b2202087c17042fd9082018c880800d059221846bf420f809204e41bc847f0c66083a17dc1390fc10b8e0098139010a14541a180070b92009c00a91271ca5012600983431706003402483a5002200a408982c905521a9c6a6404986862e0c00880290226003402480151b6a267c6a642e185a20b220abc01302ad01260078b8306860b844208063009219ac4b4897708fe055c0068207135a35fc10f912480932e0c00781571706003c06985c9002a00346c980491b690b860078b830fc102b605880ad0b7216c44ab42db836245dc16cc9db05fd0b5e4688785008907061bb83751ab1049e09382e30dad06f60de81c100990b4e1d282c902ad0b2e00881ae8593005427c80d283cf223456341398c3a1724210412b82e60b0207cc12b02720a1c0c289dd12aa03e2095c12b027306440f381388257198430e82870bb60c9c11c812a8273003c1a988410272413400a828f8aa6011209cc84106a6003c02f813904460a3c0258baa8273210402f8139001a39b47da85db089104e66cb8d510bb604e46ee412b825620a2163c05f152d0b0e02f899a856f017c1318edc823f0b2c08f429f800a1a7a14dcded1b82361c6f78df3036a37d212bc25704ce0132144c169028503f600880fc82a7054c26d88d684eb1374075427184e235544518dec84e347ac6ab8df90f0a20cc45b426f801a362a12cc5b3237109567e58fc9132238e2119c05f08ba0eac1eb8e3914da09ba10acdc1209a171c7aa420d87fe10c2105ce49256a3532104c33d000d081e00681131a9906ae23f929e800300040d542058002163a079c00101e507ae000828883d3000412a4021800200820f3c0010b790796000820883c300041e541d58002166a0e7c001110507360008214828700040a141a1800220aa0cdc00104e902c600080b0831b000428d417d800220c20b5c0011365058e00081e882ab000428341538002213a0a4c00111b504fe0008472815b0004056413d800223da096c0010db104ae00089188227000487b410780022272081c00108c104060008c0881ef00048c440eb800203aa074c00101d1039e00080e681df000407740c980020322003c001000d03b61a5800906e214c401440e382e617b2070c2b51dfd037e1ed8e4a81a7041c02dc05b207502ce00085a6813f027c059405b9f4200046dd805b002a00242d38028816f00041de409f8002227404f40af8cba0c0a053c31f040d029623a8716813f003c1634099863e0682044c05f0ec101b60008b4080cb00048d2405ba36a160c81240439aa207346b5403d985e3f1a002c15502de1f740b64001801e029c0008005014a4892000c00f0002010c00280a500b6019400a86c9137200f2032c0a500b6003c0028043245e3e3a02dc00f000a0004021805b01a60054917800f000a0004021805b01a6005403289291f4101960078005014a0004021805b01a6364c04f80150a4a002401484a50b5208cc16c84e90cca058c0c6817d04b1016e00780050002010c29280651f3238cc052805b002a027c4948fa101f606344638bd11f350196021800500b6003c01c405b985e003c0028e33001e001400080331f36067c25d92531f420c440144043801e001403280a5014e0da41384039a45e0052000c043000a00e40098d0d185e004c00280a7014a09c47c780012012242423f914b0392391a000c0a50026001405382711f1e027c79f8001077617f418a8e46808700e40098005002a001400985830f8500e6032805b13e6016c0218039245e27fa02dc043000a00e4029cb752031010e00280a5133600e4153809f0002003c7a180431c96067c1e7914521f2409428a83cd0819010e032800f201600041dd914b0982409201cc005001e3e4a00ec1e11ccd001602180a717060294002801d0fde05343f5837102e600e47d487771fca022416087f50e9249bc42e8fe68073154c01c8043003a00145c180a50d2202243014039814e007400280a50f4a154c425401d800a02bc4048c2f1409001605780a5003a00e40028fcb185e4182002c0af007200740298043013e000400285fb0e26040c1e6805b00da002475287051c2d01b66c287051aa5016e0218001000a17ec08183cd0e26007401c8053015e38e46cc80831d71))) (q (ReplayFast.packedGroup 6 0x2bc367867f00c50256023801b09f20562024c001008e0124420818b066608a404a804d0152062414282ef02b5025612e80468123003c00d8539003608340474049808e2544024408f8036404c00c8e528093011c047808504a60a14024408f80020624023871904ba01341148332810b023c02340498002017c2fa85f10e7a0bc2023c047001e000400d80491809006e00d804797060002010c07d00fe009c0f9401b80be02d4007801b002a00841a18405022600a200dc02100be006c4ba800f01a6408c3a1804701ae1ca407886fe808f011c1a982c2808f25ec111802880430084007805f1c96067c1d2925300520b242208f928043003c02f80151c96067c1eb8c768037008400d808f00be1a2c00786a71c95008604782c30036199c02f868b040208fc0a9808500360de42b080b70a95006e04285150a86064400d8223010a150c0c88515001e017c8938e4a80371ef40d7400180be00040488841003619bc007833312ee085c23f8021203a035c8d3809a8043000400d81f9008e0adc207866f012225dc23f8333042e210402f802105c610ac04f8095218e1014857409f8122006c02f80010666085c420840f0cde25dc23f802105c610ac0fc8047056e42fc20290aa812b024400d805f00020ccc10b8841081e19bc4bb847f00420b8c21581f9008e0adc8d390c9080a42c2010c001003607e402382b70042017c00080911082137c86340478036011c0484021833e0004048801b0cde084c199821712ee11fc02f840f00420d5c8d3891b21a1008602f8f73224a3f2200dc05f00020244420801b20c242fc86380b502c204e406190c92196104436880bf05a1006e02f800100360b0c0078c2f1f25006e02f80010122006c8ba905e8037017c321801b185e027c04a802100da01144638e38813f210402f8139013e06640ad815f02e6085c2f082d1026e434204fc05f0d16065200dc6431082017c831801b049a419a048c00100be024404f80e101be417c02f90610c860d0c08982b7036e038c4ba84010c3d038e1a18113056e06dc02f9067139204e483240e18122000402f80df2096397483087b920bd037e4bc809f8122003c000805f058e407480f864301be088c02f800f203e0b0c15b835301ae10144288191052a25d404f812f03521ca410b821d1e850246000805f01c20d0c048811302c203ec07180c31cfa12ec86540fb80be39ec36e8fc881c7017c1a1811301c639b407d8e77260a354a07dc05f0686044c27c885d1d05038e321805f033e231c25d860d07b6423c27c908281c30244000805f001e407480f900b0c86088c06fce4b01be067c30640918002024400780c3035e06dc32d81af036e1014973804500be23740e840c38002017c80f81392192009485689751f961b7473e40918002017c04890cb10ba02d6007901e81230004048805f12f63bac77f84bb1c2e02dc77d93051ad9024602f8858807f08fc8e5400180020242010c09501850006010803f0002011e3378251042625dc1998a7b045206f4466839f13b50006000803f00da017c10480b3016a299c06784a3046e1a3402391ab120a055447540b5807e01b400080b301c202d4010803f02be085c0ad81731082000409c80e3185e0b447fa8ff703663fb2071c03f02b605cc036800101660384071819f138d02d642081990c9a05740b980b501c70654313882d0e7e41aa05ac195054e0aa44168fec800300fc036884101c219ac07180b512d2083c07d897700021274123812b14f6039c075830f08d21c7a095c03f0cd600840718977093a038405a8497131616cc420824712d200041078095047e099c3b1871f0a2a443c880804481c7246c010403f81c200fc1a180e3022604ac0a390511cb641640cf84f9209a4c440b34147807e038c07083430226051c153815709f205120abcfbb1c6e231c02241478686044c3538c7482570d0c0718113007e04ac060ce5b01821a9a095c85d0041038e4bc8021807e004c3f0817b0026074c07081570026038c095802101a504ae33786f30592046e88092770a2a0f344c48355097e2a2a071c00f00c600fc00788410fc1038607088410236038c009806281c7038408d800f207a04ac7a4814701c64114008802905c2115c09a40e391d2038a0a3c217043e0ccc09a40e3801e46ac4bb83710cd60b0407180d28257003c2518969054246ac069904506e204ac2f6411b81c2210408d81470cde103c109833312ee085c23f81c9224a05d20e4cf851f12469c7c541759fd23fc48d38fee828f046c0708147069202cc7d6906d03b605d44b48f5a828f046c6178139002207947f88045097600947f9411b81c2046c0a38e65185e39020a3c06d069201b4617894c82370384337833312ee085c23f811b1d2601b40088f1c8237103c42082631d2e469c74a40e1807e03848298343023639cc089824e82372664353829504c204c2070c34300223bcc0898e730dba3ef205fc0bf0cf900fe08d803f00be0d0c089801101c1046e01f8019001a356201fc019068a017c1ba811b028e19bc335803f073a20940e481e30c0a190c732864b1c81078e3138041159d072632b81f104c900fe0078e471ca6034c4bd803e82f70044009803e828f051c08d8019001a4acc6aa837505f60d34412847f251a145431387e71ac1051e08d8019001a) (q (ReplayFast.packedGroup 6 0x25604a8353263230bc8f58fb4812b012c036922f1f96101475c404b809601f6000800f2036002c5db80148093002c0078b830091002e0058d990166265a005c07d001e03540058dac811f08a4050407d985e36fc059855c80f72a8409e406980f6003c059806900f602cc03e8ddf1b7e0d4c6f389671b3216b46c2407d80fa01ec059808f1bea37041a98df3125608fc2ee80a1091a08b46c3408f80f6023c2c18da4811f01ec263882300f6023c03e809506a6368c6d0869512550256263810f098e17741a384e312ce49a2047c07b1b9627dc6ca4085a45e364a03ec07b001e02cc03e8069802a36b46d480851b5601b46a680691b2502166dc875306a6018a03ec07b016601f45c18dc480fb01f45c18de280fb01f4065881b1c0501f603e888f04c22b1c6cf407d970637ba03dc001001e02cc6d88dc31bc237b4000881b1bf600041ff83af04c236742978e0101ee080c4b6810280c306140b6836b0c3628f202fc5a51ed5014e0838128801702cc005404d830a178a001c113037a000c0b840138386004a024c0011f26014c80d4047896207a2020ce771cf224a47414031866a0f0c1ac401f8bf2150200dc1b10fd612944ed832b0132139c13380ee8003003c000401985520ab47c740018036000410d80288003003c111801b000202cc00a80191c66061c0204019985e006c00c833303a5006600c8001003e19ac4c3401f8036006442080630446034c00f897706b219bc1e6842d1c8d007e00c884108fe006c069821703590066000801b003200540188223003e14dc1f9845508a614f427c8425005617ec0238001118201ea023c0010036006403080148033006c00083a501f2018c11180191c92067c3518041a54a034a00cc0410036017c00c85b71c95006600d80190415010600d8e4700320b0a00dc139170600042ed801a804323441a5401b80020a1c0238041003608dc067401b808e000414386db0036134401083270686001c07f802d0036137401082890151011e0008903050e06c402682ae808325e40238001050e1b6c0b9801b09ba00841a1800700be010438381f7015e069c054802c808325e402f80410d161542020c0210129006e00d8989120a1fac02081a702d203ac54089d08083173400092190081008600092190036071401089890b9a01060478259013d00861a18113000207143a291a1050e006c02384dd066e037404f85cd251a031c04280210a0a08dc064402192f200040e28745066e13748d0809f00361734946808501ca12fc1a181130e26017c01083f5008225e40008745047e0d0c089871300be08040a28627054e0b5a020c70706ca09a200dc01b013600041a180070082012401681c5015a05fc2c984fb178a173494f40498082006c04d8049000205c40b68287046e0d0c003802d03de03243a780d908da2f1409f85b30041012600080410686001c04d81c5005901064bc8047096a026c00d80410686044c00082871206215407481010162068c11b812105d1006e4bc8047096a00041a1858d08e2006c003890f0082159c14381a305d208dc024401b8686001c04d8469029e011c238858d000202d42a5802d0b76159c3a281c503e608fc07280dd00fa2c941fa80bf0466006a05fc979008e026c28a83af008a30bc10a40b580020d0c003809b234200b204dc001013611c449940af80be0044146409b8a7a00042fd809b013d02a600085fb013f000413c86768137027c4a3809a813f00040df81c302b61b6c0ae91bf12b2013204dc53d00021c4c1fc80ee811f00040b885cd0e3621d427d404d800201343a2890302e200144c280f30516050a024c979008e085c000804d0e8a01244bb847f170605c40d3820912062a0413a80e7113e023c02f80fd008e085c000804d0e8a01244bb847f170605c40d3820912062a0413a80e7113e023c04ac0010bb60ae2047c05f25ce0b8a024c001009a1d140238903009200140a080f2809b25e40238281047a0b7400085db009a17340478b8302b64bfc4a38638811f01342e680010bb62e0c3f5894709f6092c19b859103190136000893312f2011c2ed8281047a0b742e5823f042e017c1a18b8302b6251c0268989251a12fc19b84dd010a14148dc863d07ea10bc089808f06ca07f40068622811f25e4000893300be023a042c00125fe133431e844b09d9013600089330bb601344bb8b39150211a445380e8809b00044bc804717060a0411e82dd02b6251c2ed823f0b96085c02487bf009a18f48dc85bb0109023e0fe8268809b25e40238b830a2a000449985db07ea01341d7804508760852042c0470092000449985db0a9501361d7801a809316c426e84f6808f0004330893301f1006e02f90ab216242bc8598abd0da21ca425f81ab0cf9004e4ed858700990006024804702620f9c158801b001e02140008013002a011c337811a810b023c007808500260054048c025208900060478049008e04c4159866f033600041ee80130121023e024804707ce08bc00780d3012a018a009c01b0026026c031808f012b012402383e7042e04c414a866f0eea2a0c23f85152519023e04d8095074a034c164897503f6023a04dc049008e08bc1f34095812a034c00d8049008e0f9c0988295001a026c3a186ff0e5208bc031409b8092011c1f38217026200046dc80d3039a) (ReplayFast.packedGroup 6 0x10c850405f8002268a029c001261900de003802b006e000423b800b00be21b410c8f6c806f001c01b8021005646d44368fc3008700042d28393005500de0158043001621b42d280368087014c015807b01ea09b40d380430f3e12fc6eb885d0376377203dc02b13ea376c37d8ddc80a703546de800101aa00ac006800900163b6c19f85a50226415c9888219006a4162021c0d5005636f40268dd5230a376442e85511bba0a5423385150a8e375c20288c7008500de4fa8ddc80570354029807b006e00ac043800b001a375c389825e810f00cc47180b71ce612ec853402b806e00ac84a403780f6014c5c180872126026c11f87c9006d026e10082a70089021e05b809b10ba021a04dc8e300161b7c63a40879cea067c92980b31df101ee0298b8320a2413403d80871b7a169401040878c86021c47180b701824162043c00b074600340348eda80f74134829835d0e260f22029c0531706413482a9051016e396c97381a701ea415c24a871d0015014e5c1828f00a6002c05b86df0aa638da029c5a50aa63efc7e08fbb092a069c97380b71c6d00ae01580378f16002a015c1f50f2500667d190570a560ebc23383f5097e131c00ad1cd0015001e00380150322003c05b8e49033e0064031802b1ff206541538f90805708bc03d40198002003c05b8e49033e0d048078193003200ac6d59137001a3d0400586e12309006645c8105006d0056000800f000e403c3f0800b236a3e42003c01900a60004007805b032200540038087185e17f400783910daa38ca043c00f08fe122c2448063185e02dc00781e91e55001e0c88015001e001c043848900c60d4c7c740878002003c02d81910bfa021c1a983910daa391a043c191001e018c000876b08ca118c2bb805b0bfa287c89d839109de10f42a780a90a69019e4e0809e800f0d0400780b7000e00ac0148011001600cc043806709be04d2043c001001e016c00a879502320d4c03188d9227600541ec8463010e13bc50f40878002005400784650a2a016c1e6843f00520024291851908c6270400580330002003c02d85fd079a021c054876b0ffa1f644c7800b0836026c1c38a1e81530f6c5da409b80021dac02d84cb0da219f41ed872702c6391a033c00f1c8e30bc71940538032005402991eb001e031405e800a80a7000400c8015001e016c911806322b206640078193034e2d741e88c410c1a49041fa8641033a3e6a00ac067013602a4000800f002a20cc0298e4e8153000408a409b800201da033c001001e016c03380778d26002a033c001001e36c42fe800f001200a43d583cd01d900de019800a80330064000800f00ee064404d8f47068202a47ff835300c63e5c15685d7032a065c05b80071c9e00ac01b802900ce0422054c001001e487204dc001001e3e5c2208199185e3ffc116815e803301dc0c8800f0032242405982e68033026c007848900c645640cc83530031026e054809a81570ddc00540a98002003c24588d5001e0d4c79f8c2f1e5501de0008787074a003c03b40a183d207b204fc2f30015026e17980958d86002a01fc03f158d01f6490814b046a1ba203ac7eb029a01f40998183071601d40a4892113b608e40af8331053e075c15d84e701d101f600d804680971fac0c181810ad6047c15882bc80830044005403d805620f2010c00d0015006600c81948017012c0008021007a002c020905d1cba412c8f585950daa3d4c04a90628083002c01e8041000200846728ce11cf242140cf83d70daa445462081950696061c2a68579054e10dc27a915e8083002c01e8021008239b48f583d11c4e44ec73f92c703d10106005803d008201f404d8b99224d026e1eb800f0b2a1d1c0318b83218101f66e785951bcd010600583d7033e00f433980411b9e47ac5ae818704e6183a020c00b007a010403e8221118e423c9529088808319cc0108b7d0082025623f81e880fb0004007900b210e079c02681c7211d01061eb819f23d62df488a834b182212042428187032a183c28f837d052e0ff2005c001007a008400590a91cee420c2ca86d5215e11fc24581e91edd00f603e803d001626fa01ec00100fa00f4007922f1f2600049178041012a067c19e80211706086417c8254812b00040108e79245e38e2020c0010042002c020807d0016025425d90b2812b00043f8912680fb0004010800b20ba416c72e83d700fa00d4833407d801e3fec03e8b8320bd01f60108e5d0016416c46392a520c101262e8809504b60682010c0010042012403686ac8093000401086ad00020084842807d0092242c4ae895904ee3dc41ca90b8804301f4024800b0042377c855828300da420c4ae890b022e09dc4ac81dc8043008403681b9001248bc75c409584a20abc11482d880430084025c0d500f900860258021009247ac00080ab2096422c108872f091a472c10f9185211e08fc115868080970124010800b0096025404f824301363ed4295926308fe078204dcb5d0135027e82583d102c9025603e89670129026e2cf8fb4812b00840258f631eee1cec798404b80fa01b49178f3122ee06c475c82d9080a240c7e5402180920254010806d00963a9449484051ef649bc7ba404b81a2215c113851107d20e82010c09506a60124025802120be41847a988a502e61c1c9354021809230bc7da83d10041)))) (q (q (ReplayFast.packedGroup 6 0x20410284f08033001400c802b00ca08fc0fe821702be066401b403f80020d8c10c829a806f00b41008033054e494c4c0402b803200143f5818102e605341b88b8300ca08fc03a826d04ae07b40158037046e07bc06480dd239a201c0164037a3963aa41608eae80572e0c03a81ed2396006c0214019800a1fac0b9814d06e22e0c00c8ee3005607b4160881280572e0c03a4019800a2e0c3f58173029a0dc403a826d0012001e6e28dc90582372a002c0d500a60014003826704ed001e11f8f15030a00140058007126e49bc008800d1aea35cc6a388c71add001e11f8c3b1219001611f9279000a05740c28007003246ac0998451074216c428181ce803300040c18737124a29ec28081ce800f00041ac84b70f2100169558217000a099c157400580164aac10b826d000a00440f7874f08fe17743154005800212a2001c0070032000c002800b00560044005803f001a000401b8d70807f00042378377009a35c46b1827d1af10016003801900060014000803f005601441b8806100aa0124017819f07b600246c48df902ce37ec019827080ab00046b8837f1e25012601f805106e2018402a80b706d60fd4620804880ab00046ab837f1d150146000803f117a01445178049016e00246ab40518002386405b8a2f1e110126000876d007f00fc01587ad0087035475085531d3900fe01582610f5a0024024400580060064003802b02de060c002817102fa0aec1fc403d800221f2002c16f030a00ac0058041000900de5308d62800b0174000800b069a15f424589068007001c00c8037000a05c40d392e7008600fc01e837f000a05bc0b98745000600ac530926b1c59010e000803f000a1d1400180550f923a3201ec001007e00143a2803d0f9237ea01ec00300560bcc01e848b1b0e20cc6a4403f80020014563803f1bf200ac3d68d8a807f00145638003005600fc0218005158e00fc0158833007a24fc02840438f5a38aa01fc5a5000200ac0028ac71f06000c745803f031e437a01fc001000a2b1c13580cd02e206f408e82bf20e621748704037800e00640028ac7000600fc005800d006e002a01fc019000e00ac0018005158e00fc005804306ea298400686b91a91010e0058043091609ba021c34d0bba0ddc702403f800a05c40d3816f02e609ac4b0800b158e000c02182390cba003401f83750bca20641a640438056001456380030086015637a8170807f4b9c6ac4005800a00fc11c890b04ad00fe002826b007e096c114810c807f000401f8005042e08fc001802b00aa017c0ec80570002076408b8f59224a3eaa02fc7b100090156000805503fa0dba01fc001000a09ac4ee81bd047208a40158003042e0b7c176805f030a08fc136850f027600fc03381fd000207640288fa880cf000488781d900ce01447ab4067822224bc00b8876807f000401f910f1cc20034148403f9c8638d401f8e2080bf085c11f81fd0002076402bcdc900ce370a002c913000a057a028c34d05e602aa024cd810aa635f2002c199047e000c015800505ca098413680510092065400180570016003401b8069054e026a02bc1990326069c015816d02e602cc02b404980020154024804300160c441798b7d1d09015e419808903ba0bca028c02b047e000c13583190cbe0144024800b001a00dc03486b91146017a028c0cd0d3e11fc36a80498c4e0652013c00d00d10016001890b0349000e001895d055d000e083800b022601242e78b83004e02dc135802b000a056c028823f02d2015c4ed8003013209e404b807f0bb2049c1f64057842e0b7c02b83cd001a20940fe8dc480a309ac0158005004e05c40de82df00a201ac079405f98763e1a021c00100aa07041a6402b92ce2e0c015808700be45640f4819908fe02548a0804280bf021c015805f1706154c04d800b0fca022c1d280b3006601ea045c225001209fc0fa8fef1c8601144638fea810f00ac02f8b8310a6021c2a980450116002c04dc9c112fd022e3f28feb260a368a043d15904ee0664133916680f70b547f784df1c85017e5c1802b00be02cc05b807b034e010c383834d143e11fc0f483a7014101ee05992e71a9e002470a405f970600ac02f81a700f62d746ca93051f5501ee8358193033245648378489022e370202fcb830056021c0218707069a287c23f81e90116399a029c00b001a00446b4402b80022e0c015885300be03d403d8052810f45dc0d8882105b101ee4298553000201147f2821907c2154202fc02b1706069c429917703620a1c0de807b00be0004152407b80021f3202fc00100be4c146b8405f800200244a58dfa80a741cc000906907a21d1c6e1404382da05c4051818104ae08dc029402b970600ac0b6818102e2095c11b80430016028c029c2f7018e0322021c00d006f000445d8df88057069c9738001034e398432d80011c79006600380371706259c02180530056414402f80191f46208c25f81b103a9017e9888e5b006a231c82c92a520a5010e029805f00f615441538087001a010c0054087854e077a03dc02b13ea15ba02fcb830056178c2d280f504da060c00581a700be21740068ddd0f3e04946eb405f81ea069c8ea915880a700044b3904f000215441538fb8806f0004003802b01aa00dc827805300160cfc02f8eef03ea044c84e8e71118e426c0c281e70e9a) (q (ReplayFast.packedGroup 5 0x30840bb801702f20a7414b831b00750036000800503220eac007800d080e024402d4013800e0052006c001075600d42039034800f000400180050d26003c0028007001a364c0598038800f0d6c002800d11f10016002815b000e057c11c89db002608d40158148800b00141554013800e215c25891590476011c027874e800f004c0039177000a05c40d380190379004e0008023000e259c00d800b002602dc0088ee11dbe48bc75a40138036002c0118b83000e259c0028013003a0dc41aa83cd004a009c73184bd1cc9009e9738083036e371a012ce15033e072a00ec0411c2a3b8c772926b0c624b9a00dc023000e2e0c4b3800502de05c40a6801b004a05cc0d3837125ce0072011c2091706001c8bb80050046002c0b78171029a012c1c6838b0036069c8c385530026064c0cc815f046e276c0de830d005a201c01891cd0b5e091c2c4871f0215009600d8209058a00b2011c0011706001c2a9802300da0b6c05b8045002222047628219014e3b0a011c0070026154c4b980110aa6003401180b31ac9008e0008209000a00b4022927707fe0f341aa8371248612fc6ce802301de369403780f4802745dc0028171034e004c00cc193046e3052003c005000e09443f5802b02e2001404787eb02d6276a003c005000e082400c800d001605bc0b8818300de05f200cc001000a001c0598209003205c403991cd097e00946178da31b3a46146be40258002009200cc001000e02cc0b08019004b09246e040198002002c6178da31b3a35f48e58a8f0c5a461461082eb09e6024a003c0011706001401380110012002c0b78183005600dc01980071bf237bc0968929007e3812003c001004e00440058037006618440a68371000a05bc0c1802b02e600245c1833d025a03ac14d8007097e00647068dfd004a24a4707401982de05cc160803d230a006201bc00502de060c0158171029211aa013c001004e2e0c002833d03da00dc6b88d631ae635a439781b51af635e412280a700f205c201bc005001a002c0b88917006e00cc0f54037804e00b41044027800a01b4013816f02e2050c015c13314f646aa013c00512450066563817110ba363c6c880a7048a11aa002c26d000a2e0c00c80750016009c1338019170601f411f802b14fa276c15f88ab040100ae00c8b8300ea008200cc019001605340028b830fd605a4485833d0226106404e8c9d0a3a0824038838d04f610a412b80b1046e048c19a874e803300141ad8027047e08045c1823f054e00340008da31b3a36944958d9e800b098400287eb03020534392826704ae00643f58183029a0e2c1c6801b055e054416f805907d6) (ReplayFast.packedGroup 4 0x4a200cc00f000a00a4929819902be056c10b81730366029200bc0b3005200cc17a4015801e0014394819f22f618247284013801e002c00280b3006600a400682f5036e065c1538292801b003c0028353137100260018005032200340048001001e0014494805b245e3e7c0008218801300041a98005001e36c47ff80090412306c36e8f96801b000c0028191000e002c0078063001a0d541ac929306e211fc00b8013002a0014007836720810056007800500c64a4c1aa837106b211fc00b8015001e00140c8922f1f3d005e000800f000a40e48198015a34e02ec1604013800a003c069835908fe1dc40c8400d800608241e68003000a06445ac8003000e002c009836b06e217341e6800d00020dac1b891cd097e14941e6800f000a018c0c883ad002a034c2949039174240ca00ac36b239a140c92c8525001e00140c88015254a0b3a00ac3eb003e0202006c001000a003c0c8800d075a19b443140138002000c003800b0a4a0f34007800500c6064400984bf002a40e481983ad07561b443558017206a1864309819307f6178200bc001001e00142df8862802b00040028191079a12fc411800f006a016c10c8f9e801b0004292800f000a018c0068029020e0b3c912800f000a06441d68525236a145c7cf8c331f323e3c6c981b50582))) (q (ReplayFast.packedGroup 3 0x914008800b020e0232009c003000a00340048929032100460018005005e003c19e8011040e00a2006c0010006001403b800f00060014003833d001a09140698001001e000c00280090322109c7cb400d8002003c00180050012064481a84050002003c0018005000e019460d8f970dba08c47ff4009801a00242928002801b000c002800f000e00243ca80d3016600a40198013001a0aa442882f48027000c00380090f2a001400780d3006602dc05c8217001e000c002806306ae004c00a8e528027000c0cf83568013003c00180050166036a003c0070016000c002800f001202cc009806303fe005c00c8db30166) (q (ReplayFast.packedGroup 1 0x3c719896519d5002e010800d000600140048191001e0212000c003000a003c008800b020e00a40048191080a0004001833d000e003c002801300b6) (ReplayFast.packedGroup 0 0x1a000c0028009032248bc003800b0006000400280090322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39549 : (runProg 6 (evenMask 217) (s39549,get4 s39549 0) p39549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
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
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h77 h82 h85 h114 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s39549 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3762,Z7582,(R u65 Z28 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5308,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1990,Z6168,Z1990,Z1990⟩,⟨(R u54 Z2748 54),(R Z6868 u68 68),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z353,Z4767,Z7729,Z353⟩,⟨(R u96 Z1440 96),Z5564,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2138,Z6417,Z2138,Z2138⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7007,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨(R u96 Z1601 96),Z5752,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2269 112),Z6606,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7141,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 Z1016 82),Z5184,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1837,(R Z5978 u68 68),Z1837,Z1837⟩,⟨(R u48 Z2407 48),(R Z6753 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,Z7269,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z160,Z3874,Z7602,Z160⟩,⟨(R Z1333 u18 18),Z5405,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2017,Z6212,Z2017,Z2017⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6902 u77 77),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u65 Z440 65),Z4804,Z7753,(R u65 Z440 65)⟩,⟨(R u21 Z1480 21),Z5624,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2170,Z6494,Z2170,Z2170⟩,⟨Z2999,Z7042,Z2999,Z2999⟩⟩,⟨⟨Z714,Z5068,Z714,Z714⟩,⟨(R u96 Z1645 96),Z5807,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2307,Z6658,Z2307,Z2307⟩,⟨Z3155,Z7167,Z3155,Z3155⟩⟩,⟨⟨(R u82 Z1133 82),Z5225,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1869 u68 68),(R Z6020 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u48 Z2457 48),(R (R Z6789 u68 68) u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3455,(R Z7422 u77 77),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z276,Z4148,Z7621,Z276⟩,⟨Z1364,Z5476,Z1364,Z1364⟩,⟨(R u48 Z2045 48),(R Z6312 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,(R Z6942 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z497,Z4865,Z7784,Z497⟩,⟨Z1519,Z5704,Z1519,Z1519⟩,⟨Z2192,Z6534,Z2192,Z2192⟩,⟨Z3041,(R Z7079 u77 77),Z3041,Z3041⟩⟩,⟨⟨(R Z774 u77 77),Z5103,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5849,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2335,Z6708,Z2335,Z2335⟩,⟨Z3211,Z7217,Z3211,Z3211⟩⟩,⟨⟨Z1191,Z5253,Z1191,Z1191⟩,⟨Z1917,Z6076,Z1917,Z1917⟩,⟨(R u112 Z2481 112),(R Z6831 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3579,(R Z7451 u77 77),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z308,Z4734,Z7701,Z308⟩,⟨(R u75 Z1400 75),Z5531,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6336 u77 77),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2927 113),Z6985,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z551 75),Z4913,Z7822,(R u75 Z551 75)⟩,⟨(R u96 Z1558 96),Z5728,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2230 75),Z6573,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3078,Z7121,Z3078,Z3078⟩⟩,⟨⟨Z936,Z5144,Z936,Z936⟩,⟨(R u3 Z1774 3),Z5872,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2375 112),(R Z6730 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3261,Z7247,Z3261,Z3261⟩⟩,⟨⟨(R u32 Z1219 32),Z5274,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1954,Z6126,Z1954,Z1954⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6849 u68 68),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3684,(R Z7470 u77 77),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3829,Z7587,(R u3 (R u1 Z89 1) 3)⟩,⟨Z1286,Z5353,Z1286,Z1286⟩,⟨Z1996,Z6192,Z1996,Z1996⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z6878 u68 68),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z359,Z4773,Z7737,Z359⟩,⟨(R u96 Z1450 96),Z5579,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2144,Z6424,Z2144,Z2144⟩,⟨Z2978,Z7015,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5056,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1605 96),Z5759,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2279 112),Z6624,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3134,Z7145,Z3134,Z3134⟩⟩,⟨⟨(R u82 Z1028 82),Z5191,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1844,(R Z5992 u68 68),Z1844,Z1844⟩,⟨(R u48 Z2411 48),(R Z6757 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3395,Z7287,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,Z7606,(R u65 Z227 65)⟩,⟨(R u82 Z1338 82),Z5416,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2021,Z6228,Z2021,Z2021⟩,⟨Z2821,Z6910,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z452 65),Z4811,Z7769,(R u65 Z452 65)⟩,⟨(R u21 Z1484 21),Z5652,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2177,Z6500,Z2177,Z2177⟩,⟨Z3018,Z7047,Z3018,Z3018⟩⟩,⟨⟨(R Z721 u77 77),Z5072,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1649 96),Z5815,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2312,Z6670,Z2312,Z2312⟩,⟨(R u54 Z3163 54),Z7172,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u21 Z1149 21),Z5232,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6028 u68 68),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2466 48),(R Z6807 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,(R Z7437 u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z283,Z4224,Z7631,Z283⟩,⟨Z1378,Z5480,Z1378,Z1378⟩,⟨(R u112 Z2058 112),(R Z6316 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u54 Z2852 54),Z6961,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R Z506 u66 66),Z4879,Z7792,(R Z506 u66 66)⟩,⟨(R u32 Z1523 32),Z5708,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2211 u11 11),Z6541,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3049 u115 115),Z7097,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5857,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R Z2344 u77 77),(R Z6714 u68 68),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3228,Z7223,Z3228,Z3228⟩⟩,⟨⟨(R Z1195 u85 85),Z5258,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1922,Z6090,Z1922,Z1922⟩,⟨(R u112 Z2485 112),(R Z6836 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,(R Z7455 u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z320,Z4753,Z7705,Z320⟩,⟨Z1404,Z5540,Z1404,Z1404⟩,⟨Z2110,(R Z6342 u77 77),Z2110,Z2110⟩,⟨(R u113 Z2934 113),Z6990,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4926,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨Z1570,Z5738,Z1570,Z1570⟩,⟨(R u75 Z2235 75),Z6578,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3099,Z7126,Z3099,Z3099⟩⟩,⟨⟨Z967,Z5148,Z967,Z967⟩,⟨(R Z1812 u115 115),Z5922,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2385 112),(R Z6737 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7254,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u96 Z1235 96),Z5284,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1963,Z6140,Z1963,Z1963⟩,⟨Z2672,(R Z6854 u68 68),Z2672,Z2672⟩,⟨Z3710,(R Z7475 u77 77),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3858,Z7591,(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1304 u81 81),Z5368,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2004,Z6197,Z2004,Z2004⟩,⟨Z2787,(R Z6883 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z378,Z4780,Z7741,Z378⟩,⟨(R u96 Z1457 96),Z5583,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2156,Z6435,Z2156,Z2156⟩,⟨Z2985,Z7021,Z2985,Z2985⟩⟩,⟨⟨Z676,Z5060,Z676,Z676⟩,⟨(R u32 Z1627 32),Z5776,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2286 112),Z6637,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3144,Z7151,Z3144,Z3144⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5211,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1850,(R Z6002 u68 68),Z1850,Z1850⟩,⟨(R u112 Z2430 112),(R Z6763 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,(R Z7413 u77 77),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z261,Z3882,Z7611,Z261⟩,⟨Z1343,Z5429,Z1343,Z1343⟩,⟨Z2027,(R Z6298 u77 77),Z2027,Z2027⟩,⟨Z2828,Z6916,Z2828,Z2828⟩⟩,⟨⟨Z475,Z4848,Z7774,Z475⟩,⟨Z1499,Z5669,Z1499,Z1499⟩,⟨Z2182,Z6508,Z2182,Z2182⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7052,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z739,Z5083,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5830,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2316,Z6691,Z2316,Z2316⟩,⟨(R u54 Z3175 54),(R Z7193 u77 77),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u21 Z1160 21),Z5238,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1899,(R Z6042 u77 77),Z1899,Z1899⟩,⟨(R u112 Z2473 112),(R Z6811 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R Z7442 u77 77),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4512,Z7691,(R Z294 u66 66)⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨(R u112 Z2067 112),(R Z6322 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2873,Z6965,Z2873,Z2873⟩⟩,⟨⟨(R Z511 u66 66),Z4894,Z7796,(R Z511 u66 66)⟩,⟨(R u32 Z1534 32),Z5715,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2219 75),Z6548,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3054,Z7101,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5127,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z5864,Z1749,Z1749⟩,⟨(R u48 Z2351 48),(R Z6721 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3235,Z7238,Z3235,Z3235⟩⟩,⟨⟨Z1199,Z5262,Z1199,Z1199⟩,⟨(R u54 Z1930 54),Z6104,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2518 113),(R Z6840 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R Z7460 u77 77),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z341,Z4758,Z7711,Z341⟩,⟨(R u32 Z1418 32),Z5548,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2121,Z6406,Z2121,Z2121⟩,⟨Z2942,Z6994,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4933,Z565,Z565⟩,⟨(R u32 Z1576 32),Z5744,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2248 48),Z6588,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,Z7131,Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5161,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1818,Z5951,Z1818,Z1818⟩,⟨(R u112 Z2389 112),(R Z6741 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7258,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u96 Z1242 96),Z5290,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1974 u118 118),Z6154,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6859 u68 68),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3735,(R Z7484 u77 77),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z3862,Z7597,(R u3 Z148 3)⟩,⟨Z1310,Z5376,Z1310,Z1310⟩,⟨Z2010,Z6204,Z2010,Z2010⟩,⟨Z2807,Z6894,Z2807,Z2807⟩⟩,⟨⟨Z403,Z4800,Z7747,Z403⟩,⟨(R u21 Z1474 21),Z5601,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2165,Z6444,Z2165,Z2165⟩,⟨(R Z2994 u114 114),Z7034,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z692,Z5064,Z692,Z692⟩,⟨(R u32 Z1636 32),Z5788,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2302,Z6642,Z2302,Z2302⟩,⟨Z3151,Z7156,Z3151,Z3151⟩⟩,⟨⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1865,(R Z6013 u68 68),Z1865,Z1865⟩,⟨(R u112 Z2434 112),(R (R Z6784 u68 68) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R Z7417 u77 77),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3886,Z7616,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u82 Z1351 82),Z5459,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2038 48),(R Z6308 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2835 u115 115),(R Z6937 u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4857,Z7779,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R Z1515 u77 77),Z5684,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2186,Z6524,Z2186,Z2186⟩,⟨Z3032,(R Z7073 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z748,Z5093,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5834,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2327,Z6700,Z2327,Z2327⟩,⟨Z3191,(R Z7198 u77 77),Z3191,Z3191⟩⟩,⟨⟨Z1167,Z5243,Z1167,Z1167⟩,⟨Z1906,Z6060,Z1906,Z1906⟩,⟨(R u112 Z2477 112),(R Z6816 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3564,(R Z7446 u77 77),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4636,Z7696,(R Z299 u66 66)⟩,⟨(R u75 Z1396 75),Z5508,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2074 112),(R Z6327 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u118 118),Z6970,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 Z544 75),Z4903,Z7802,(R u75 Z544 75)⟩,⟨(R u96 Z1548 96),Z5722,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2226,Z6560,Z2226,Z2226⟩,⟨Z3061,Z7106,Z3061,Z3061⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5140,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5868,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2361 48),(R Z6725 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3250,Z7242,Z3250,Z3250⟩⟩,⟨⟨(R u32 Z1209 32),Z5266,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u54 Z1936 54),(R Z6112 u77 77),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2646,(R Z6845 u68 68),Z2646,Z2646⟩,⟨Z3656,(R Z7465 u77 77),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4762,Z7717,(R Z348 u67 67)⟩,⟨(R u32 Z1426 32),Z5557,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2133,Z6412,Z2133,Z2133⟩,⟨Z2962,Z7002,Z2962,Z2962⟩⟩,⟨⟨Z591,Z4980,Z591,Z591⟩,⟨(R u32 Z1581 32),Z5748,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2255 48),Z6598,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,Z7136,Z3115,Z3115⟩⟩,⟨⟨Z1009,Z5173,Z1009,Z1009⟩,⟨Z1824,(R Z5960 u68 68),Z1824,Z1824⟩,⟨(R u48 Z2403 48),(R Z6746 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7263,Z3333,Z3333⟩⟩,⟨⟨Z1254,Z5304,Z1254,Z1254⟩,⟨Z1980,Z6162,Z1980,Z1980⟩,⟨(R u113 Z2718 113),(R Z6863 u68 68),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3758,Z7578,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3763,Z7584,(R u65 Z30 65)⟩,⟨Z1281,Z5309,Z1281,Z1281⟩,⟨Z1991,(R Z6174 u77 77),Z1991,Z1991⟩,⟨(R u54 Z2749 54),(R Z6870 u68 68),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z354,Z4769,Z7733,Z354⟩,⟨(R u96 Z1444 96),Z5565,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2139,Z6419,Z2139,Z2139⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7008,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z622,Z5028,Z622,Z622⟩,⟨(R u96 Z1602 96),Z5754,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2273 112),Z6608,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7142,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 Z1017 82),Z5185,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1838,(R Z5980 u68 68),Z1838,Z1838⟩,⟨(R u48 Z2408 48),(R Z6754 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,Z7272,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z161,Z3875,Z7603,Z161⟩,⟨(R u82 Z1335 82),Z5410,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2018,Z6220,Z2018,Z2018⟩,⟨Z2815,Z6904,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),Z4806,Z7755,(R u65 Z441 65)⟩,⟨(R u21 Z1481 21),Z5628,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2171,Z6495,Z2171,Z2171⟩,⟨Z3005,Z7043,Z3005,Z3005⟩⟩,⟨⟨Z716,Z5069,Z716,Z716⟩,⟨(R u96 Z1646 96),Z5809,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2308,Z6660,Z2308,Z2308⟩,⟨Z3156,Z7169,Z3156,Z3156⟩⟩,⟨⟨(R u82 Z1138 82),Z5227,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z1870 u68 68),(R Z6022 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2458 48),(R (R Z6790 u68 68) u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3456,(R Z7434 u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z277,Z4172,Z7627,Z277⟩,⟨Z1369,Z5477,Z1369,Z1369⟩,⟨(R u48 Z2047 48),(R Z6313 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u54 Z2841 54),(R Z6943 u77 77),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z498,Z4871,Z7785,Z498⟩,⟨(R u32 Z1520 32),Z5705,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2200,Z6535,Z2200,Z2200⟩,⟨Z3044,(R Z7080 u77 77),Z3044,Z3044⟩⟩,⟨⟨Z777,Z5104,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5852,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2338,Z6710,Z2338,Z2338⟩,⟨Z3222,Z7218,Z3222,Z3222⟩⟩,⟨⟨Z1192,Z5254,Z1192,Z1192⟩,⟨Z1918,Z6080,Z1918,Z1918⟩,⟨(R u112 Z2482 112),(R Z6832 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,(R Z7452 u77 77),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z309,Z4736,Z7702,Z309⟩,⟨Z1401,Z5534,Z1401,Z1401⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6337 u77 77),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2928 113),Z6986,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 Z554 75),Z4916,Z7827,(R u75 Z554 75)⟩,⟨(R u96 Z1559 96),Z5730,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u75 Z2231 75),Z6574,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3080,Z7122,Z3080,Z3080⟩⟩,⟨⟨Z941,Z5145,Z941,Z941⟩,⟨(R u3 Z1783 3),Z5883,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2376 112),(R Z6731 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3262,Z7248,Z3262,Z3262⟩⟩,⟨⟨(R u32 Z1221 32),Z5280,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1955,Z6128,Z1955,Z1955⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6850 u68 68),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3686,(R Z7471 u77 77),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3830,Z7588,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1290,Z5359,Z1290,Z1290⟩,⟨Z1999,Z6193,Z1999,Z1999⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z6880 u68 68),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z360,Z4774,Z7738,Z360⟩,⟨(R u96 Z1451 96),Z5580,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2145,Z6428,Z2145,Z2145⟩,⟨Z2979,Z7016,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5057,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1606 96),Z5764,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2280 112),Z6628,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3140,Z7146,Z3140,Z3140⟩⟩,⟨⟨(R u82 Z1030 82),Z5192,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1845,(R Z5994 u68 68),Z1845,Z1845⟩,⟨(R Z2427 u175 175),(R Z6758 u68 68),(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨Z3397,Z7288,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,Z7608,(R u65 Z233 65)⟩,⟨Z1339,Z5417,Z1339,Z1339⟩,⟨Z2022,Z6230,Z2022,Z2022⟩,⟨Z2822,Z6911,Z2822,Z2822⟩⟩,⟨⟨Z459,Z4812,Z7770,Z459⟩,⟨Z1485,Z5658,Z1485,Z1485⟩,⟨Z2178,Z6504,Z2178,Z2178⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7049,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z723,Z5073,Z723,Z723⟩,⟨(R u96 Z1650 96),Z5816,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2313,Z6672,Z2313,Z2313⟩,⟨Z3165,(R Z7189 u77 77),Z3165,Z3165⟩⟩,⟨⟨(R u21 Z1151 21),Z5233,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6032,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2467 48),(R Z6808 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,(R Z7438 u77 77),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z287,Z4236,Z7688,Z287⟩,⟨(R Z1381 u11 11),Z5484,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2061 112),(R Z6318 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u54 Z2853 54),Z6962,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R Z507 u66 66),Z4881,Z7793,(R Z507 u66 66)⟩,⟨(R u32 Z1531 32),Z5709,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2214 u11 11),Z6543,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3050 u115 115),Z7098,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5120,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5858,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2345 u77 77),(R (R Z6716 u68 68) u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3229,Z7224,Z3229,Z3229⟩⟩,⟨⟨(R Z1196 u85 85),Z5259,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1923,Z6096,Z1923,Z1923⟩,⟨(R u112 Z2487 112),(R Z6837 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R Z7457 u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z334,Z4755,Z7706,Z334⟩,⟨(R u75 Z1405 75),Z5541,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2113,(R Z6344 u77 77),Z2113,Z2113⟩,⟨(R u113 Z2936 113),Z6991,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4929,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1573 32),Z5741,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2236,Z6580,Z2236,Z2236⟩,⟨Z3100,Z7128,Z3100,Z3100⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5152,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5930,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2386 112),(R Z6738 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7255,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u96 Z1236 96),Z5287,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1968,Z6142,Z1968,Z1968⟩,⟨Z2673,(R Z6855 u68 68),Z2673,Z2673⟩,⟨Z3716,(R Z7476 u77 77),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3859,Z7593,(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1305 u81 81),Z5371,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2006,Z6198,Z2006,Z2006⟩,⟨Z2795,Z6888,Z2795,Z2795⟩⟩,⟨⟨Z379,Z4781,Z7742,Z379⟩,⟨(R u96 Z1458 96),Z5585,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2159,Z6436,Z2159,Z2159⟩,⟨Z2988,Z7023,Z2988,Z2988⟩⟩,⟨⟨Z677,Z5061,Z677,Z677⟩,⟨(R u32 Z1628 32),Z5784,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2287 112),Z6638,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3145,Z7152,Z3145,Z3145⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5213,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1852,(R Z6004 u68 68),Z1852,Z1852⟩,⟨(R u112 Z2431 112),(R (R Z6780 u68 68) u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,(R Z7414 u77 77),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z262,Z3883,Z7612,Z262⟩,⟨(R u82 Z1347 82),Z5430,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2028,(R Z6299 u77 77),Z2028,Z2028⟩,⟨Z2829,(R Z6933 u77 77),Z2829,Z2829⟩⟩,⟨⟨Z478,Z4850,Z7775,Z478⟩,⟨Z1505,Z5671,Z1505,Z1505⟩,⟨Z2183,Z6512,Z2183,Z2183⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7069 u77 77),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z740,Z5090,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5831,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2318,Z6692,Z2318,Z2318⟩,⟨(R u54 Z3176 54),(R Z7194 u77 77),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u21 Z1161 21),Z5239,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1900,(R Z6044 u77 77),Z1900,Z1900⟩,⟨(R u112 Z2474 112),(R Z6812 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3514,(R Z7443 u77 77),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4536,Z7693,(R Z295 u66 66)⟩,⟨(R u75 Z1389 75),Z5502,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u112 Z2070 112),(R Z6324 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2876,Z6967,Z2876,Z2876⟩⟩,⟨⟨(R u75 Z539 75),Z4896,Z7797,(R u75 Z539 75)⟩,⟨(R u32 Z1535 32),Z5716,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2223,Z6554,Z2223,Z2223⟩,⟨Z3055,Z7103,Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5137,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1759 u114 114),Z5865,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2352 48),(R Z6722 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3236,Z7239,Z3236,Z3236⟩⟩,⟨⟨(R Z1200 u85 85),Z5263,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1931,(R Z6109 u77 77),Z1931,Z1931⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z6841 u68 68),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3619,(R Z7461 u77 77),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z342,Z4759,Z7712,Z342⟩,⟨(R u32 Z1419 32),Z5550,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2128,Z6408,Z2128,Z2128⟩,⟨Z2946,Z6997,Z2946,Z2946⟩⟩,⟨⟨Z581,Z4934,Z581,Z581⟩,⟨(R u32 Z1578 32),Z5745,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2249 48),Z6590,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,Z7133,Z3105,Z3105⟩⟩,⟨⟨Z989,Z5163,Z989,Z989⟩,⟨Z1820,(R Z5954 u68 68),Z1820,Z1820⟩,⟨(R u112 Z2390 112),(R Z6742 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7259,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u96 Z1244 96),Z5293,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z1976 u118 118),Z6156,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6860 u68 68),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3738,(R Z7485 u77 77),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z3863,Z7598,(R u3 Z150 3)⟩,⟨Z1311,Z5381,Z1311,Z1311⟩,⟨Z2014,Z6205,Z2014,Z2014⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z6895,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z404 u68 68),Z4801,Z7748,(R Z404 u68 68)⟩,⟨Z1476,Z5603,Z1476,Z1476⟩,⟨Z2166,Z6446,Z2166,Z2166⟩,⟨(R Z2996 u114 114),Z7035,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z694,Z5065,Z694,Z694⟩,⟨(R u32 Z1642 32),Z5792,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2304,Z6644,Z2304,Z2304⟩,⟨Z3152,Z7157,Z3152,Z3152⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5221,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1866 u68 68),(R Z6014 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2435 112),(R (R Z6785 u68 68) u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,(R Z7419 u77 77),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3984,Z7617,(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u82 Z1353 82),Z5462,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u48 Z2039 48),(R Z6309 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2836 u115 115),(R Z6938 u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z486,Z4858,Z7780,Z486⟩,⟨(R (R Z1516 u77 77) u85 85),Z5692,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2187,Z6528,Z2187,Z2187⟩,⟨Z3035,(R Z7075 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R Z749 u11 11),Z5097,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1658 96),Z5836,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2329,Z6702,Z2329,Z2329⟩,⟨(R Z3205 u118 118),(R Z7200 u77 77),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1173,Z5244,Z1173,Z1173⟩,⟨Z1907,Z6062,Z1907,Z1907⟩,⟨(R u112 Z2478 112),(R Z6817 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3566,(R Z7447 u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z300,Z4720,Z7697,Z300⟩,⟨Z1397,Z5526,Z1397,Z1397⟩,⟨(R u112 Z2076 112),(R Z6328 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2892 u118 118),Z6982,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 Z545 75),Z4904,Z7816,(R u75 Z545 75)⟩,⟨(R u96 Z1549 96),Z5723,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2227,Z6564,Z2227,Z2227⟩,⟨Z3066,Z7118,Z3066,Z3066⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5141,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R u48 Z2362 48),(R Z6727 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3251,Z7244,Z3251,Z3251⟩⟩,⟨⟨(R u32 Z1210 32),Z5267,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u54 Z1943 54),Z6117,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2647,(R Z6846 u68 68),Z2647,Z2647⟩,⟨Z3660,(R Z7466 u77 77),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4763,Z7719,(R Z349 u67 67)⟩,⟨(R u32 Z1430 32),Z5558,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2134,Z6414,Z2134,Z2134⟩,⟨Z2965,Z7003,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z594 75),Z4986,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1582 32),Z5749,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2259 48),Z6600,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,Z7137,Z3121,Z3121⟩⟩,⟨⟨(R Z1010 u18 18),Z5176,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1828,(R Z5962 u68 68),Z1828,Z1828⟩,⟨(R u48 Z2404 48),(R Z6747 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7264,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5305,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z1981,Z6164,Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z6865 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3759,Z7579,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3764,Z7585,(R u65 Z32 65)⟩,⟨Z1283,Z5310,Z1283,Z1283⟩,⟨Z1992,Z6184,Z1992,Z1992⟩,⟨(R u54 Z2750 54),(R Z6872 u68 68),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z356,Z4770,Z7734,Z356⟩,⟨(R u96 Z1445 96),Z5574,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2141,Z6420,Z2141,Z2141⟩,⟨Z2975,Z7009,Z2975,Z2975⟩⟩,⟨⟨Z628,Z5034,Z628,Z628⟩,⟨(R u96 Z1603 96),Z5757,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2274 112),Z6616,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3132,Z7143,Z3132,Z3132⟩⟩,⟨⟨(R u82 Z1019 82),Z5186,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1840,(R Z5986 u68 68),Z1840,Z1840⟩,⟨(R u48 Z2409 48),(R Z6755 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3393,Z7279,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z3876,Z7604,(R (R Z167 u2 2) u132 132)⟩,⟨Z1336,Z5411,Z1336,Z1336⟩,⟨Z2019,Z6224,Z2019,Z2019⟩,⟨Z2816,Z6906,Z2816,Z2816⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4808,Z7763,(R u75 (R u65 Z446 65) 75)⟩,⟨Z1482,Z5643,Z1482,Z1482⟩,⟨Z2172,Z6496,Z2172,Z2172⟩,⟨Z3006,Z7044,Z3006,Z3006⟩⟩,⟨⟨(R Z719 u77 77),Z5070,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1647 96),Z5813,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2310,Z6664,Z2310,Z2310⟩,⟨Z3157,Z7170,Z3157,Z3157⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5230,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1871,(R Z6024 u68 68),Z1871,Z1871⟩,⟨(R u48 Z2460 48),(R (R Z6791 u68 68) u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3458,(R Z7435 u77 77),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z281,Z4200,Z7628,Z281⟩,⟨Z1373,Z5478,Z1373,Z1373⟩,⟨(R u48 Z2048 48),(R Z6314 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2843 54),(R Z6945 u77 77),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z501,Z4875,Z7786,Z501⟩,⟨(R u32 Z1521 32),Z5706,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2201,Z6536,Z2201,Z2201⟩,⟨(R Z3046 u115 115),(R Z7081 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5110,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨Z2342,Z6712,Z2342,Z2342⟩,⟨Z3225,Z7219,Z3225,Z3225⟩⟩,⟨⟨Z1193,Z5256,Z1193,Z1193⟩,⟨Z1919,Z6086,Z1919,Z1919⟩,⟨(R u112 Z2483 112),(R Z6833 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3591,(R Z7453 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z310,Z4749,Z7703,Z310⟩,⟨(R u75 Z1402 75),Z5537,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6338 u77 77),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2930 113),Z6988,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4923,Z7831,(R u75 Z557 75)⟩,⟨(R u96 Z1560 96),Z5731,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2232,Z6575,Z2232,Z2232⟩,⟨Z3082,Z7124,Z3082,Z3082⟩⟩,⟨⟨(R u3 Z953 3),Z5146,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5887,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2377 112),(R (R Z6733 u68 68) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3264,Z7249,Z3264,Z3264⟩⟩,⟨⟨(R u96 Z1229 96),Z5281,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1957,Z6134,Z1957,Z1957⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6852 u68 68),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3688,(R Z7472 u77 77),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3831,Z7589,(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1301 u81 81),Z5360,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2001,Z6194,Z2001,Z2001⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z6881 u68 68),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z375,Z4776,Z7739,Z375⟩,⟨(R u96 Z1452 96),Z5581,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2146,Z6433,Z2146,Z2146⟩,⟨Z2982,Z7018,Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5058,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1607 96),Z5767,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2281 112),Z6630,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3141,Z7149,Z3141,Z3141⟩⟩,⟨⟨(R Z1040 u68 68),Z5197,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1846,(R Z5996 u68 68),Z1846,Z1846⟩,⟨(R u112 Z2428 112),(R Z6761 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,Z7289,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3880,Z7609,(R (R Z244 u77 77) u85 85)⟩,⟨(R u82 Z1341 82),Z5423,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2024,Z6232,Z2024,Z2024⟩,⟨Z2823,Z6913,Z2823,Z2823⟩⟩,⟨⟨Z471,Z4816,Z7772,Z471⟩,⟨(R u21 Z1486 21),Z5661,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2179,Z6505,Z2179,Z2179⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7050,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z724,Z5077,Z724,Z724⟩,⟨(R u96 Z1651 96),Z5825,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2314,Z6689,Z2314,Z2314⟩,⟨(R u54 Z3166 54),(R Z7191 u77 77),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u21 Z1152 21),Z5234,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6036,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2471 48),(R Z6809 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z7440 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z289,Z4240,Z7689,Z289⟩,⟨(R Z1383 u11 11),Z5487,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2064 112),(R Z6320 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,Z6963,Z2865,Z2865⟩⟩,⟨⟨(R Z509 u66 66),Z4887,Z7794,(R Z509 u66 66)⟩,⟨(R u32 Z1532 32),Z5712,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2217,Z6544,Z2217,Z2217⟩,⟨(R Z3051 u115 115),Z7099,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5122,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5859,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2349 48),(R Z6718 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3233,Z7225,Z3233,Z3233⟩⟩,⟨⟨(R Z1197 u85 85),Z5260,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1924,Z6100,Z1924,Z1924⟩,⟨(R u113 Z2515 113),(R Z6838 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R Z7458 u77 77),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z336,Z4756,Z7708,Z336⟩,⟨(R u75 Z1406 75),Z5543,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2115,(R Z6346 u77 77),Z2115,Z2115⟩,⟨(R u113 Z2937 113),Z6992,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4930,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1574 32),Z5742,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2243 48),Z6585,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3101,Z7129,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5158,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5938,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2387 112),(R Z6739 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7256,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u96 Z1238 96),Z5288,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1971 u118 118),Z6144,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2674,(R Z6856 u68 68),Z2674,Z2674⟩,⟨Z3718,(R Z7478 u77 77),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3860,Z7594,(R u3 Z146 3)⟩,⟨(R Z1306 u81 81),Z5372,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2007,Z6200,Z2007,Z2007⟩,⟨Z2796,Z6890,Z2796,Z2796⟩⟩,⟨⟨Z382,Z4782,Z7744,Z382⟩,⟨Z1466,Z5586,Z1466,Z1466⟩,⟨Z2162,Z6437,Z2162,Z2162⟩,⟨Z2991,Z7031,Z2991,Z2991⟩⟩,⟨⟨Z678,Z5062,Z678,Z678⟩,⟨(R u32 Z1629 32),Z5785,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2295,Z6639,Z2295,Z2295⟩,⟨Z3146,Z7154,Z3146,Z3146⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5217,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1856,(R Z6006 u68 68),Z1856,Z1856⟩,⟨(R u112 Z2432 112),(R (R Z6782 u68 68) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,(R Z7415 u77 77),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z263,Z3884,Z7614,Z263⟩,⟨(R u82 Z1348 82),Z5453,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2032 48),(R Z6300 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,(R Z6935 u77 77),Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4851,Z7776,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5679,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2184,Z6517,Z2184,Z2184⟩,⟨Z3028,(R Z7071 u77 77),Z3028,Z3028⟩⟩,⟨⟨(R Z745 u11 11),Z5091,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1655 96),Z5832,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2319,Z6696,Z2319,Z2319⟩,⟨Z3181,(R Z7195 u77 77),Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1163 21),Z5240,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1901,Z6049,Z1901,Z1901⟩,⟨(R u112 Z2475 112),(R Z6814 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R Z7444 u77 77),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4556,Z7694,(R Z296 u66 66)⟩,⟨Z1390,Z5505,Z1390,Z1390⟩,⟨(R u112 Z2071 112),(R Z6325 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2885,Z6968,Z2885,Z2885⟩⟩,⟨⟨(R u75 Z541 75),Z4897,Z7800,(R u75 Z541 75)⟩,⟨(R u96 Z1546 96),Z5720,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2224 75),Z6556,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3056,Z7104,Z3056,Z3056⟩⟩,⟨⟨(R u82 Z920 82),Z5138,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5866,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2359 48),(R Z6723 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3248,Z7240,Z3248,Z3248⟩⟩,⟨⟨Z1201,Z5264,Z1201,Z1201⟩,⟨(R u54 Z1932 54),(R Z6110 u77 77),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2628,(R Z6842 u68 68),Z2628,Z2628⟩,⟨Z3620,(R Z7462 u77 77),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z346,Z4760,Z7714,Z346⟩,⟨(R u32 Z1420 32),Z5551,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2130,Z6409,Z2130,Z2130⟩,⟨Z2958,Z7000,Z2958,Z2958⟩⟩,⟨⟨(R Z588 u11 11),Z4935,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1579 32),Z5746,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2253 48),Z6592,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,Z7134,Z3108,Z3108⟩⟩,⟨⟨Z999,Z5164,Z999,Z999⟩,⟨Z1821,(R Z5956 u68 68),Z1821,Z1821⟩,⟨Z2401,(R Z6744 u68 68),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7261,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u96 Z1245 96),Z5298,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z6158,Z1977,Z1977⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6861 u68 68),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3739,(R Z7487 u77 77),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3864,Z7599,Z158⟩,⟨Z1314,Z5389,Z1314,Z1314⟩,⟨Z2015,Z6206,Z2015,Z2015⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z6897,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z405 u68 68),Z4802,Z7750,(R Z405 u68 68)⟩,⟨(R u21 Z1477 21),Z5606,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2167,Z6448,Z2167,Z2167⟩,⟨(R Z2997 u114 114),(R Z7038 u77 77),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z695,Z5066,Z695,Z695⟩,⟨(R u96 Z1643 96),Z5800,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2305,Z6648,Z2305,Z2305⟩,⟨Z3153,Z7159,Z3153,Z3153⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5222,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z1867 u68 68),(R Z6016 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2436 112),(R (R Z6786 u68 68) u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R Z7420 u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4032,Z7619,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1356,Z5463,Z1356,Z1356⟩,⟨(R u48 Z2041 48),(R Z6310 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2838 u115 115),(R Z6939 u77 77),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z489,Z4859,Z7781,Z489⟩,⟨(R (R Z1517 u77 77) u85 85),Z5694,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2188,Z6532,Z2188,Z2188⟩,⟨Z3037,(R Z7076 u77 77),Z3037,Z3037⟩⟩,⟨⟨(R u75 Z767 75),Z5100,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5837,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2332,Z6704,Z2332,Z2332⟩,⟨(R Z3208 u118 118),(R Z7201 u77 77),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1180,Z5245,Z1180,Z1180⟩,⟨Z1911,Z6064,Z1911,Z1911⟩,⟨(R u112 Z2479 112),(R Z6829 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3572,(R Z7449 u77 77),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4732,Z7698,(R u3 Z305 3)⟩,⟨(R u75 Z1398 75),Z5529,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2083,(R Z6333 u77 77),Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z6983,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z548 75),Z4908,Z7819,(R u75 Z548 75)⟩,⟨(R u96 Z1556 96),Z5724,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2228 75),Z6568,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3075,Z7119,Z3075,Z3075⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5142,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1770,Z5870,Z1770,Z1770⟩,⟨(R u48 Z2363 48),(R Z6728 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3252,Z7245,Z3252,Z3252⟩⟩,⟨⟨(R u32 Z1215 32),Z5269,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1946,Z6118,Z1946,Z1946⟩,⟨Z2648,(R Z6847 u68 68),Z2648,Z2648⟩,⟨Z3672,(R Z7467 u77 77),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4764,Z7727,(R Z351 u67 67)⟩,⟨(R u32 Z1431 32),Z5562,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2135,Z6415,Z2135,Z2135⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7005,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z595 75),Z5001,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1599 96),Z5750,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2260 48),Z6602,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7138,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1014,Z5178,Z1014,Z1014⟩,⟨Z1831,(R Z5964 u68 68),Z1831,Z1831⟩,⟨(R u48 Z2405 48),(R (R Z6749 u68 68) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7265,Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5306,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1988,Z6165,Z1988,Z1988⟩,⟨(R u113 Z2724 113),(R Z6866 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3760,Z7580,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3826,Z7586,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1284,Z5312,Z1284,Z1284⟩,⟨Z1993,Z6190,Z1993,Z1993⟩,⟨(R u54 Z2754 54),(R Z6873 u68 68),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z357,Z4771,Z7735,Z357⟩,⟨(R u96 Z1446 96),Z5576,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2142,Z6422,Z2142,Z2142⟩,⟨Z2976,Z7013,Z2976,Z2976⟩⟩,⟨⟨Z634,Z5053,Z634,Z634⟩,⟨(R u96 Z1604 96),Z5758,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2275 112),Z6620,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3133,Z7144,Z3133,Z3133⟩⟩,⟨⟨Z1022,Z5189,Z1022,Z1022⟩,⟨Z1843,(R Z5990 u68 68),Z1843,Z1843⟩,⟨(R u48 Z2410 48),(R Z6756 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3394,Z7282,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3877,Z7605,(R u65 Z221 65)⟩,⟨Z1337,Z5414,Z1337,Z1337⟩,⟨Z2020,Z6226,Z2020,Z2020⟩,⟨Z2817,Z6908,Z2817,Z2817⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4810,Z7765,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u21 Z1483 21),Z5649,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2176,Z6498,Z2176,Z2176⟩,⟨Z3009,Z7046,Z3009,Z3009⟩⟩,⟨⟨(R Z720 u77 77),Z5071,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1648 96),Z5814,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2311,Z6668,Z2311,Z2311⟩,⟨Z3158,Z7171,Z3158,Z3158⟩⟩,⟨⟨Z1148,Z5231,Z1148,Z1148⟩,⟨Z1873,(R Z6026 u68 68),Z1873,Z1873⟩,⟨(R u48 Z2461 48),(R (R Z6792 u68 68) u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,(R Z7436 u77 77),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z282,Z4212,Z7630,Z282⟩,⟨Z1375,Z5479,Z1375,Z1375⟩,⟨(R u48 Z2050 48),(R Z6315 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2844 54),Z6960,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z504,Z4878,Z7791,Z504⟩,⟨(R u32 Z1522 32),Z5707,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2203,Z6540,Z2203,Z2203⟩,⟨(R Z3047 u115 115),Z7096,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5111,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5856,Z1723,Z1723⟩,⟨(R Z2343 u77 77),(R Z6713 u68 68),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3226,Z7220,Z3226,Z3226⟩⟩,⟨⟨Z1194,Z5257,Z1194,Z1194⟩,⟨Z1920,Z6088,Z1920,Z1920⟩,⟨(R u112 Z2484 112),(R Z6835 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3596,(R Z7454 u77 77),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4751,Z7704,(R u3 Z317 3)⟩,⟨(R u75 Z1403 75),Z5538,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6340 u77 77),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2933 113),Z6989,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4924,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1561 96),Z5733,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2233 75),Z6576,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3086,Z7125,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5147,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1796,(R Z5895 u77 77),Z1796,Z1796⟩,⟨(R u112 Z2378 112),(R Z6735 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7250,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u96 Z1232 96),Z5283,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1959,Z6136,Z1959,Z1959⟩,⟨Z2671,(R Z6853 u68 68),Z2671,Z2671⟩,⟨Z3708,(R Z7473 u77 77),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3832,Z7590,(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1302 u81 81),Z5362,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2002,Z6196,Z2002,Z2002⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z6882 u68 68),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z377,Z4779,Z7740,Z377⟩,⟨(R u96 Z1456 96),Z5582,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2153,Z6434,Z2153,Z2153⟩,⟨Z2984,Z7019,Z2984,Z2984⟩⟩,⟨⟨Z671,Z5059,Z671,Z671⟩,⟨(R u96 Z1608 96),Z5775,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2285 112),Z6632,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3143,Z7150,Z3143,Z3143⟩⟩,⟨⟨(R u21 Z1044 21),Z5203,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1847,(R Z6000 u68 68),Z1847,Z1847⟩,⟨(R u112 Z2429 112),(R Z6762 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,(R Z7412 u77 77),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z247,Z3881,Z7610,Z247⟩,⟨(R u82 Z1342 82),Z5427,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2025,(R Z6297 u77 77),Z2025,Z2025⟩,⟨Z2827,Z6914,Z2827,Z2827⟩⟩,⟨⟨Z472,Z4831,Z7773,Z472⟩,⟨Z1489,Z5668,Z1489,Z1489⟩,⟨Z2180,Z6506,Z2180,Z2180⟩,⟨(R (R Z3022 u57 57) u187 187),Z7051,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z738,Z5081,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5827,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2315,Z6690,Z2315,Z2315⟩,⟨(R u54 Z3167 54),(R Z7192 u77 77),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u21 Z1159 21),Z5236,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6041 u77 77),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2472 112),(R Z6810 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R Z7441 u77 77),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z293,Z4248,Z7690,Z293⟩,⟨(R Z1385 u11 11),Z5499,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2065 112),(R Z6321 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2872,Z6964,Z2872,Z2872⟩⟩,⟨⟨(R Z510 u66 66),Z4889,Z7795,(R Z510 u66 66)⟩,⟨(R u32 Z1533 32),Z5713,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2218,Z6546,Z2218,Z2218⟩,⟨Z3052,Z7100,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5126,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5860,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2350 48),(R Z6720 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3234,Z7226,Z3234,Z3234⟩⟩,⟨⟨(R Z1198 u85 85),Z5261,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u54 Z1927 54),Z6102,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u113 Z2516 113),(R Z6839 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,(R Z7459 u77 77),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z340,Z4757,Z7709,Z340⟩,⟨Z1408,Z5547,Z1408,Z1408⟩,⟨Z2116,(R Z6348 u77 77),Z2116,Z2116⟩,⟨(R u113 Z2939 113),Z6993,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4932,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1575 32),Z5743,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2247 48),Z6586,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3103,Z7130,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5160,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5950,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2388 112),(R Z6740 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7257,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u96 Z1241 96),Z5289,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1972,Z6148,Z1972,Z1972⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6857 u68 68),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3733,(R Z7483 u77 77),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z3861,Z7596,(R u3 Z147 3)⟩,⟨Z1307,Z5373,Z1307,Z1307⟩,⟨Z2009,Z6202,Z2009,Z2009⟩,⟨Z2797,Z6892,Z2797,Z2797⟩⟩,⟨⟨Z383,Z4783,Z7745,Z383⟩,⟨(R u21 Z1471 21),Z5597,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2164,Z6440,Z2164,Z2164⟩,⟨(R Z2993 u114 114),Z7032,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z679,Z5063,Z679,Z679⟩,⟨(R u32 Z1631 32),Z5787,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2300,Z6640,Z2300,Z2300⟩,⟨Z3147,Z7155,Z3147,Z3147⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5218,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,(R Z6008 u68 68),Z1858,Z1858⟩,⟨(R u112 Z2433 112),(R (R Z6783 u68 68) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,(R Z7416 u77 77),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z267,Z3885,Z7615,Z267⟩,⟨(R u82 Z1350 82),Z5455,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u48 Z2035 48),(R Z6306 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2834 u115 115),(R Z6936 u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4854,Z7778,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R Z1514 u85 85),Z5681,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2185,Z6520,Z2185,Z2185⟩,⟨Z3031,(R Z7072 u77 77),Z3031,Z3031⟩⟩,⟨⟨(R Z747 u11 11),Z5092,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1656 96),Z5833,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2326,Z6698,Z2326,Z2326⟩,⟨Z3190,(R Z7196 u77 77),Z3190,Z3190⟩⟩,⟨⟨(R u21 Z1164 21),Z5242,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1905,Z6052,Z1905,Z1905⟩,⟨(R u112 Z2476 112),(R Z6815 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3536,(R Z7445 u77 77),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4620,Z7695,(R Z298 u66 66)⟩,⟨(R u75 Z1394 75),Z5507,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2073 112),(R Z6326 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2888 u118 118),Z6969,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u75 Z542 75),Z4900,Z7801,(R u75 Z542 75)⟩,⟨(R u96 Z1547 96),Z5721,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2225 75),Z6558,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3060,Z7105,Z3060,Z3060⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5139,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5867,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2360 48),(R Z6724 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3249,Z7241,Z3249,Z3249⟩⟩,⟨⟨(R u32 Z1203 32),Z5265,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u54 Z1934 54),(R Z6111 u77 77),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2645,(R Z6844 u68 68),Z2645,Z2645⟩,⟨Z3654,(R Z7464 u77 77),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4761,Z7715,(R Z347 u67 67)⟩,⟨(R u32 Z1425 32),Z5555,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2131,Z6411,Z2131,Z2131⟩,⟨Z2959,Z7001,Z2959,Z2959⟩⟩,⟨⟨(R Z590 u11 11),Z4957,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1580 32),Z5747,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2254 48),Z6596,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,Z7135,Z3109,Z3109⟩⟩,⟨⟨Z1008,Z5167,Z1008,Z1008⟩,⟨Z1822,(R Z5958 u68 68),Z1822,Z1822⟩,⟨(R u48 Z2402 48),(R Z6745 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z7262,Z3331,Z3331⟩⟩,⟨⟨(R u96 Z1247 96),Z5303,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1978,Z6160,Z1978,Z1978⟩,⟨(R Z2679 u115 115),(R Z6862 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3741,(R Z7488 u77 77),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3873,Z7601,Z159⟩,⟨Z1317,Z5404,Z1317,Z1317⟩,⟨Z2016,Z6208,Z2016,Z2016⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6898,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4803,Z7751,(R u75 (R u65 Z434 65) 75)⟩,⟨Z1478,Z5608,Z1478,Z1478⟩,⟨Z2169,Z6493,Z2169,Z2169⟩,⟨(R Z2998 u114 114),Z7040,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z697,Z5067,Z697,Z697⟩,⟨(R u96 Z1644 96),Z5801,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2306,Z6652,Z2306,Z2306⟩,⟨Z3154,Z7160,Z3154,Z3154⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5224,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R Z1868 u68 68),(R Z6018 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2437 112),(R (R Z6787 u68 68) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R Z7421 u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4124,Z7620,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1360,Z5464,Z1360,Z1360⟩,⟨(R u48 Z2044 48),(R Z6311 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u115 115),(R Z6940 u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z495,Z4860,Z7783,Z495⟩,⟨(R (R Z1518 u77 77) u85 85),Z5702,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2189,Z6533,Z2189,Z2189⟩,⟨Z3038,(R Z7078 u77 77),Z3038,Z3038⟩⟩,⟨⟨(R u75 Z768 75),Z5101,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5848,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2333,Z6706,Z2333,Z2333⟩,⟨(R Z3210 u118 118),Z7216,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1181,Z5247,Z1181,Z1181⟩,⟨Z1912,Z6074,Z1912,Z1912⟩,⟨(R u112 Z2480 112),(R Z6830 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3578,(R Z7450 u77 77),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4733,Z7699,(R u3 Z306 3)⟩,⟨Z1399,Z5530,Z1399,Z1399⟩,⟨Z2084,(R Z6334 u77 77),Z2084,Z2084⟩,⟨(R u113 Z2924 113),Z6984,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z550 75),Z4910,Z7820,(R u75 Z550 75)⟩,⟨(R u96 Z1557 96),Z5727,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2229,Z6572,Z2229,Z2229⟩,⟨Z3077,Z7120,Z3077,Z3077⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5143,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u3 Z1772 3),Z5871,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2364 48),(R Z6729 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3260,Z7246,Z3260,Z3260⟩⟩,⟨⟨(R u32 Z1218 32),Z5272,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1951,Z6120,Z1951,Z1951⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6848 u68 68),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3680,(R Z7468 u77 77),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4766,Z7728,(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),Z5563,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7006,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z617 u68 68),Z5005,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1600 96),Z5751,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2261 48),Z6604,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7139,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1015 u18 18),Z5183,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1834,(R (R Z5972 u68 68) u77 77),Z1834,Z1834⟩,⟨(R u48 Z2406 48),(R Z6751 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z7266,Z3339,Z3339⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5307,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1989,Z6166,Z1989,Z1989⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6867 u68 68),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3761,Z7581,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39549 ok39549)
