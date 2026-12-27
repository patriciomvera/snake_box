import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s30818 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 3457357) (lf 17314136068) (lf 17314136068)) (node (lf 11342749833) (lf 7527055302971760164908) (lf 11342749833) (lf 11342749833)) (node (lf 51132458688581) (lf 115459526344786) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712081577) (lf 11006263332) (lf 16712081577) (lf 16712081577))) (node (node (lf 95117487743115) (lf 878304192522305566) (lf 95117487743115) (lf 95117487743115)) (node (lf 103366442524836) (lf 9298140900131284402234) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948497) (lf 9224065665972369047560) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513849524) (lf 7305793441184017317910) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14161240211) (lf 8043483061248158040088) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 1157509776025010188) (lf 12685107357) (lf 12685107357)) (node (lf 9076770979996205891734) (lf 5682272791614206427148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020102025499227619388) (lf 1125990074983792676) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51129237069837) (lf 8043618171436002656284) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857246212) (lf 141297579835418) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8389369933) (lf 9076473702282449567758) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 1098986069003452484) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 7896044228741662457902) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 76974940848136) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772262573) (lf 16778215474) (lf 15772262573) (lf 15772262573))) (node (node (lf 7527046286980775231620) (lf 5829873768000938803216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16577388695) (lf 9372062995410194464846) (lf 16577388695) (lf 16577388695)) (node (lf 8929188018558074372242) (lf 1125974681821003784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672183) (lf 1107967979624972310) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118207768879251) (lf 7822257240352062128152) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243487) (lf 1157509776159227918) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 9224110704167666089996) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 9076707901557701165092) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52228882915351) (lf 9371927859933582409756) (lf 52228882915351) (lf 52228882915351)) (node (lf 12027664488512367419398) (lf 1157560355171254308) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8523604059) (lf 9224110705267177717774) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 1126008766681956422) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468943) (lf 9372062977818008420398) (lf 7449468943) (lf 7449468943)) (node (lf 100948774286038799349235726) (lf 9002650693891923230728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735087) (lf 134153975529546) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938927759) (lf 9371657637358869921808) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416524441) (lf 1319041) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 9002920909869565952008) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130745) (lf 84669777723418) (lf 16712130745) (lf 16712130745))) (node (node (lf 84628054252200188107210760) (lf 6420178592157042720796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499769) (lf 17248321572) (lf 499769) (lf 499769)) (node (lf 67626072629275) (lf 9076689873965052117004) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105585) (lf 945864778902454322) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 7822230222052832739358) (lf 270365) (lf 270365)) (node (lf 14027399367) (lf 1098986072023400516) (lf 14027399367) (lf 14027399367)) (node (lf 778333) (lf 909805197436993550) (lf 778333) (lf 778333)) (node (lf 3195187) (lf 9224471030620763357266) (lf 3195187) (lf 3195187)))) (node (node (node (lf 900812294652559497) (lf 3309947) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686289) (lf 9371900852629469298742) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 6051207670890045292552) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 693636813369327638) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898505) (lf 9371846788543219826704) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004373065261210) (lf 891787497707937800) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415315) (lf 7453124193896525578252) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067032763) (lf 945840591525789722) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421711769747) (lf 9297933718055750565916) (lf 87421711769747) (lf 87421711769747)) (node (lf 2105529) (lf 16510099574) (lf 2105529) (lf 2105529)) (node (lf 120410684874907) (lf 90169483231246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 1108019656671526962) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 8043708244528061857822) (lf 99517145063557) (lf 99517145063557)) (node (lf 181425459019851) (lf 1107994370789785670) (lf 181425459019851) (lf 181425459019851)) (node (lf 1810593) (lf 111060741341206) (lf 1810593) (lf 1810593)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3162451) (lf 1204363) (lf 1204363)) (node (lf 12416524425) (lf 7527109346167288709164) (lf 12416524425) (lf 12416524425)) (node (lf 12249052440094493458444) (lf 1157560358258262098) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16644964520) (lf 115459727441956) (lf 16644964520) (lf 16644964520))) (node (node (lf 95117487743109) (lf 1144021519950659638) (lf 95117487743109) (lf 95117487743109)) (node (lf 134153036538020) (lf 9372026963314640552008) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823505580115) (lf 7453223270889304653832) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511255) (lf 7453376400973216923670) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30238650343447) (lf 7379409281792660979736) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 1157533965281181708) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 6051225687487578062860) (lf 5973401673) (lf 5973401673)) (node (lf 16980599029) (lf 882795694300626980) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164998020239958028) (lf 9371783744745506291740) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111747289221) (lf 1125988427864424474) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853197) (lf 7305604285601620901902) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 9224471022924181962820) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 4094009357) (lf 9371864819434403758126) (lf 4094009357) (lf 4094009357)) (node (lf 13758931085) (lf 7305541231908302716936) (lf 13758931085) (lf 13758931085)) (node (lf 16980222125) (lf 13154238532) (lf 16980222125) (lf 16980222125))) (node (node (lf 25840603766799) (lf 7600761199080276983824) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 9298140915524447191126) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369477) (lf 882780301137838088) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371822294) (lf 738675004639838234) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 100615985488019) (lf 7822320290746845429784) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325103) (lf 891801246435426318) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 76973196328972) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118619870) (lf 9224317882944665042980) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 86441664369572614550798350) (lf 6862945487022662680606) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661167575234) (lf 111061479538738) (lf 117661167575234) (lf 117661167575234)) (node (lf 6375989279) (lf 945833992576712718) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 9002956974950468698186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110510650499205) (lf 3342709) (lf 110510650499205) (lf 110510650499205)) (node (lf 104465417232526) (lf 7896044232040197341236) (lf 104465417232526) (lf 104465417232526)) (node (lf 122609439695047) (lf 84671522357256) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161132323012656) (lf 134154512400466) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113810124955787) (lf 9371720687753653223440) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124059) (lf 725156514947497992) (lf 4094124059) (lf 4094124059)) (node (lf 1098999269653364932) (lf 9002956938666584981512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056315) (lf 7453367395972985421850) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711134344) (lf 7600770212876601507868) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 96718788214909369626001440) (lf 13288128545) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139091) (lf 9076707888363561631756) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 1126008766681628722) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 7379535385880762466334) (lf 1319069) (lf 1319069)) (node (lf 13490512009) (lf 1126007669787672644) (lf 13490512009) (lf 13490512009)) (node (lf 729169) (lf 9076743918260092289038) (lf 729169) (lf 729169)) (node (lf 3326259) (lf 1126035154961088622) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 1378133375436881971) (lf 9372080996614564446262) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965257) (lf 7748308125674411048968) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 7453223278585886048278) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82209907429036952849072136) (lf 9371873810140984098832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 945844441561317384) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631495) (lf 9076437672385918910476) (lf 122609976631495) (lf 122609976631495)) (node (lf 138004481663163) (lf 1098962979259269146) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 120407194820755) (lf 8043564128240474112028) (lf 120407194820755) (lf 120407194820755)) (node (lf 9445588753034933305504) (lf 1157509776696098838) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8191345281055680184474) (lf 115458251046926) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293453) (lf 891820485741428804) (lf 3293453) (lf 3293453))) (node (node (lf 98967322140804) (lf 9371873817837565493278) (lf 98967322140804) (lf 98967322140804)) (node (lf 129207314784459) (lf 1157562556476244038) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105553) (lf 135249997512726) (lf 2105553) (lf 2105553)) (lf 3293509)))) (node (node (node (node (lf 1089541) (lf 3293523) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 8855364991469339918380) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 134149076582510) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056427) (lf 137449960325156) (lf 2056427) (lf 2056427))) (node (node (lf 95118293049477) (lf 1135020368882270286) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307680279) (lf 9372026965513663807564) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410819158163) (lf 9076536749378697986056) (lf 120410819158163) (lf 120410819158163)) (node (lf 8523800663) (lf 9076689879462610255894) (lf 8523800663) (lf 8523800663))) (node (node (lf 47830836371463) (lf 9371720692151699734552) (lf 47830836371463) (lf 47830836371463)) (node (lf 9298010295745849426076) (lf 1157540562351046668) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973385241) (lf 9002704739286475030540) (lf 5973385241) (lf 5973385241)) (node (lf 16980549821) (lf 7748524313849688014884) (lf 16980549821) (lf 16980549821))) (node (node (lf 121508719730829) (lf 9371864809538799108124) (lf 121508719730829) (lf 121508719730829)) (node (lf 954873085387358340) (lf 891802890870751265) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16980353237) (lf 9224065669270903930894) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 9002920943954426413126) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 12684992677) (lf 9298086850338686091310) (lf 12684992677) (lf 12684992677)) (node (lf 44535523139599) (lf 78074452492296) (lf 44535523139599) (lf 44535523139599)) (node (lf 138554170245292) (lf 111063962566726) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 43432789794823) (lf 6862900443329807499280) (lf 43432789794823) (lf 43432789794823)) (node (lf 8120639529) (lf 9298239996915272777818) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 7453376393276635529224) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050111280234678) (lf 7748371185964799000602) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 819742003801809042) (lf 9371846792941266337816) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292319) (lf 141296774529038) (lf 12819292319) (lf 12819292319)) (node (lf 51133398278171) (lf 7453367388276404027404) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105473) (lf 9224480012531250675748) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076303) (lf 8043555122140730982430) (lf 122606218076303) (lf 122606218076303)) (node (lf 44535120437257) (lf 17247879218) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114587355) (lf 7453367389375915655182) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 1107996566927294538) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 9371873829932193398836) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 108860778528776) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16577896691) (lf 16509747310) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394321764490) (lf 7379535378184181071888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959840795) (lf 17248092168) (lf 3959840795) (lf 3959840795)) (node (lf 52232641470487) (lf 1125974681821495304) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827243499579) (lf 9224254827052323602458) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1269787) (lf 9150296715071022415900) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 13557309514) (lf 1564833) (lf 1564833)) (node (lf 138003542139035) (lf 9224317869750525509644) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293443) (lf 1126010965704917042) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 8043618172535514284062) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399305) (lf 909835985037639750) (lf 14027399305) (lf 14027399305)) (node (lf 1827037) (lf 9076897040647423164430) (lf 1827037) (lf 1827037)) (lf 3522871))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 8043708259921224646714) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 9224047651573859532808) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576181) (lf 9224110709665224228886) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 97316510998665) (lf 9372026932528314974224) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074925) (lf 1107974028146950152) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164759) (lf 9395650572) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034554964132026) (lf 9224470999834437779482) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6862900449933387776138) (lf 8043591149838238384156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1728707) (lf 1125988427595989014) (lf 1728707) (lf 1728707)) (node (lf 9224371956382669815962) (lf 137448483930126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 7748542345840383574084) (lf 3375377) (lf 3375377))) (node (node (lf 1425576) (lf 9150566932148176764958) (lf 1425576) (lf 1425576)) (node (lf 120410416439435) (lf 141300801060938) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925315) (lf 107762474844186) (lf 1925315) (lf 1925315)) (lf 3457353)))) (node (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 163831125229612) (lf 9372062976718496792620) (lf 163831125229612) (lf 163831125229612)) (node (lf 14832738507) (lf 1157560360539963508) (lf 14832738507) (lf 14832738507)) (node (lf 16175161549) (lf 14093533234) (lf 16175161549) (lf 16175161549))) (node (node (lf 6346382602072256233604) (lf 6346364587667236257808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639127) (lf 9371909873022863589454) (lf 12416639127) (lf 12416639127)) (node (lf 133605092909203) (lf 945830694041829384) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204444672243) (lf 945838392502534166) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10256777031044749778950) (lf 7822230218754297856024) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8523341883) (lf 10805690382) (lf 8523341883) (lf 8523341883)) (node (lf 103972048106303450790821912) (lf 7305649320498383061004) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69827243729007) (lf 9224263839749136498724) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 990895282853224588) (lf 9371909845535072895004) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4899528711) (lf 90170758905892) (lf 4899528711) (lf 4899528711)) (node (lf 16980353181) (lf 7453223274187839537166) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 9002956972751445442630) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9666409158693288476679) (lf 3408241) (lf 9666409158693288476679) (lf 9666409158693288476679)) (node (lf 1433647) (lf 9298140893534214635566) (lf 1433647) (lf 1433647)) (node (lf 52232104534031) (lf 7231763262812585050120) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 135253218738246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593105863934074886) (lf 8043492064049366286352) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416639129) (lf 9372081028500401651824) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 9076689871766028861448) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710125068344) (lf 9224110711864247484442) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 963870386419851410) (lf 9372062965723380514840) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325151) (lf 17248206870) (lf 17114325151) (lf 17114325151)) (node (lf 67626341195803) (lf 7453376395475658784780) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056881) (lf 107759522054194) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104910) (lf 9150368773764572102686) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614661) (lf 909834887673495620) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038111) (lf 9224254820455253835790) (lf 14967038111) (lf 14967038111)) (node (lf 3326251) (lf 9224480033421971603530) (lf 3326251) (lf 3326251)))) (node (node (node (lf 756688309946753156) (lf 3187075) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702697) (lf 9371783759039157452854) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378695822) (lf 134149546344456) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577880275) (lf 137455463252086) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 9371783738148436525072) (lf 1187857) (lf 1187857)) (node (lf 138001394393243) (lf 1157515273314795528) (lf 138001394393243) (lf 138001394393243)) (node (lf 65427317907479) (lf 78074720927756) (lf 65427317907479) (lf 65427317907479)) (node (lf 1702429936633724986) (lf 9002902905366661087258) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 50031738740763) (lf 8043537106642709839900) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 1319022) (lf 1548449) (lf 1548449)) (node (lf 138003676356811) (lf 9076897039547911536652) (lf 138003676356811) (lf 138003676356811)) (node (lf 3416479) (lf 1126015363751493682) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681179164676) (lf 9371783745845017919518) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 50033081294923) (lf 108862456578118) (lf 50033081294923) (lf 50033081294923)) (node (lf 1826977) (lf 90170020102166) (lf 1826977) (lf 1826977)) (lf 3440961))) (node (node (node (lf 24740957888517) (lf 3539327) (lf 24740957888517) (lf 24740957888517)) (node (lf 64324987412517) (lf 8043744288718243676218) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 7748326140072920563720) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 82470754467862) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850312) (lf 6346382606463792283672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 17248124940) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 115458116829196) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084829) (lf 909817289648783396) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8043618171440365453450) (lf 7379535384781250838556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412128261) (lf 882794047985975322) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241869853) (lf 7231799294908138962958) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 9224281871739832057924) (lf 3490065) (lf 3490065))) (node (node (lf 26940786647049) (lf 9371765736944066543656) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058123378647646346) (lf 1107996567665557578) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 909383) (lf 10335666202) (lf 909383) (lf 909383)) (lf 3260747))))) (node (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 1384613) (lf 7600842279266732589100) (lf 1384613) (lf 1384613)) (node (lf 42336231399437) (lf 141301337931858) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174882985) (lf 107763145932836) (lf 16174882985) (lf 16174882985))) (node (node (lf 112709673787531) (lf 981891931754414110) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675520925860) (lf 9371927876426256826426) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 738665109035188232) (lf 1728595) (lf 1728595)) (node (lf 1135043461982617780) (lf 7453367393773962166294) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 115459056910483) (lf 9371648634557661675544) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980091067) (lf 738678858970333196) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061472918) (lf 7748308127873434304524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 7305793448880598712356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164982626875817996) (lf 8855274910680699322396) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 117111747322053) (lf 1098966830100152346) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 6051225688587089690638) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 1107993268392411204) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 3288703013) (lf 8043618181331607306286) (lf 3288703013) (lf 3288703013)) (node (lf 14027432077) (lf 6051162634893771505672) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 108864805060676) (lf 16980517069) (lf 16980517069))) (node (node (lf 7527046286980976582788) (lf 6420169578360718196752) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1107989974287310998) (lf 9372081009808703979598) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206032956583854226) (lf 7305793433487435923464) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775308983) (lf 1125982378402889750) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985504407) (lf 7896044216647034552344) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341871) (lf 738678859104550926) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 882782497342373900) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711701987074490430) (lf 9224281854147646013476) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52228882915343) (lf 9372026939125384740892) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 1157562554194542628) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087583) (lf 882783596854001678) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 9076897071433748742214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567662002190) (lf 9372080992216517935150) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300615) (lf 9076437670186895654920) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 135253487173706) (lf 7449731119) (lf 7449731119))) (node (node (lf 113810124972175) (lf 6420241635954756255760) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622825) (lf 17247879201) (lf 16711622825) (lf 16711622825)) (node (lf 990910679573217476) (lf 9076707886164538376200) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712114393) (lf 1107970178647736346) (lf 16712114393) (lf 16712114393))) (node (node (lf 10330573028833030774792) (lf 6862900449926877265948) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499761) (lf 1318962) (lf 499761) (lf 499761)) (node (lf 104576584825608357357895706) (lf 9224263826554996965388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 108859033698354) (lf 3162371) (lf 3162371))) (node (node (lf 270361) (lf 8043591150937750011934) (lf 270361) (lf 270361)) (node (lf 114912455614601) (lf 1157559257807093828) (lf 114912455614601) (lf 114912455614601)) (node (lf 778329) (lf 9002920913168100835342) (lf 778329) (lf 778329)) (node (lf 3227955) (lf 9224480037820018114642) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597722763) (lf 3342715) (lf 9597722763) (lf 9597722763)) (node (lf 11879653521) (lf 9298140897932261146678) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 675614714251886600) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 9002704744784033169430) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175837705) (lf 7600977371862391160848) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126004373065261210) (lf 891801246032773128) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415303) (lf 7748272099076415275020) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578791643) (lf 9002956948562189631514) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 102814874558611) (lf 6862972507520915324956) (lf 102814874558611) (lf 102814874558611)) (node (lf 1450145) (lf 17248993398) (lf 1450145) (lf 1450145)) (node (lf 138003407855771) (lf 9529868302) (lf 138003407855771) (lf 138003407855771)) (node (lf 3383707) (lf 1126035154961088562) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 8855364983772758523934) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 1157560357452955718) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 115458787917846) (lf 1777873) (lf 1777873)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3195219) (lf 1597579) (lf 1597579)) (node (lf 1515689) (lf 8043618180232095678508) (lf 1515689) (lf 1515689)) (node (lf 12249052440094493409292) (lf 1126015366369067090) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16107765928) (lf 11006754852) (lf 16107765928) (lf 16107765928))) (node (node (lf 112709673787525) (lf 927848738104918074) (lf 112709673787525) (lf 112709673787525)) (node (lf 1098981675520925860) (lf 9372081006510169096264) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505596499) (lf 7748371176069194350600) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511223) (lf 7748524306153106620438) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836387863) (lf 7600770210677578252312) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 909815644810723340) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 693631311784656908) (lf 8120901719) (lf 8120901719)) (node (lf 16980599005) (lf 9076680879959936892964) (lf 16980599005) (lf 16980599005))) (node (node (lf 103914386186381) (lf 8043681221830785957916) (lf 103914386186381) (lf 103914386186381)) (node (lf 954875284611965122) (lf 1157562553523453978) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353243) (lf 7748326143371455447054) (lf 16980353243) (lf 16980353243)) (node (lf 3277083) (lf 9224480030123436720196) (lf 3277083) (lf 3277083)))) (node (node (node (lf 882795696314450053) (lf 3473761) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11068316686594672459788) (lf 8043708253324154880046) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738445) (lf 7748263089678137262088) (lf 14832738445) (lf 14832738445)) (node (lf 138554573144268) (lf 134153572876356) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 43432789811215) (lf 8043483056850111528976) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 9372026971011221946454) (lf 3825639449) (lf 3825639449)) (node (lf 51132995625029) (lf 9002893888271801679880) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371822262) (lf 7231862351899992031258) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 118208171532435) (lf 7896107267041817853976) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325087) (lf 1157533965415399438) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 1107962482066341900) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 1098968476817408036) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572614550765582) (lf 8043537107742221467678) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570228418) (lf 141300800766002) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523603999) (lf 78072707956750) (lf 8523603999) (lf 8523603999)) (node (lf 3326245) (lf 9076743951245441122378) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719405) (lf 8043618184630142189620) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 90169080578056) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200477232) (lf 135254024044626) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 113811198697611) (lf 7527055287578597376016) (lf 113811198697611) (lf 113811198697611)) (node (lf 67624059232283) (lf 1157502079175065608) (lf 67624059232283) (lf 67624059232283)) (node (lf 1098999269854716100) (lf 9224317867551502254088) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827377979483) (lf 7748515301152875118618) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454294) (lf 7895918118056491204636) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564861) (lf 13288874054) (lf 1564861) (lf 1564861)) (node (lf 121510733439131) (lf 9224281840953506480140) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 945866977925742642) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 7527109338470707314718) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 1157562556342026308) (lf 14027399365) (lf 14027399365)) (node (lf 1056857) (lf 1098956382189502478) (lf 1056857) (lf 1056857)) (node (lf 3391797) (lf 9224480056511715786868) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 168228903354419) (lf 8043681238323460374586) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 675614718278418440) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 7748371183765775745046) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907429036952849055752) (lf 9150566924451595370512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 1157540562082611208) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068499) (lf 9224011624975863758860) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134042) (lf 1107970178648227866) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 102815008776331) (lf 9371729701549977747484) (lf 102815008776331) (lf 102815008776331)) (node (lf 1614019) (lf 882794047717539862) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029675162) (lf 9530359822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 9002902928456405270596) (lf 3211535) (lf 3211535))) (node (node (lf 98967590576260) (lf 8043735266125826129950) (lf 98967590576260) (lf 98967590576260)) (node (lf 120410282221707) (lf 945866983227408458) (lf 120410282221707) (lf 120410282221707)) (node (lf 1712289) (lf 137449020801046) (lf 1712289) (lf 1712289)) (lf 3342661)))) (node (node (node (node (lf 872488965) (lf 3342675) (lf 872488965) (lf 872488965)) (node (lf 11342749833) (lf 9371873825534146887724) (lf 11342749833) (lf 11342749833)) (node (lf 121509793849541) (lf 141303619682414) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925323) (lf 13153894450) (lf 1925323) (lf 1925323))) (node (node (lf 112710479093893) (lf 1144046259834699888) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258007) (lf 9372062994310682837068) (lf 65424633258007) (lf 65424633258007)) (node (lf 133604958691475) (lf 9224110701968642834440) (lf 133604958691475) (lf 133604958691475)) (node (lf 8523800631) (lf 7748542320551616135190) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 7600842268271616311320) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 88520082178060) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 9076491715581447454732) (lf 8120901705) (lf 8120901705)) (node (lf 16980353213) (lf 891802893555384356) (lf 16980353213) (lf 16980353213))) (node (node (lf 990879889489084556) (lf 8043708243428550230044) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 954875284410613892) (lf 891802894830452772) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832803997) (lf 738668407570071566) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 9076707920249398837318) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3424615) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 9371873826633658515502) (lf 11611185293) (lf 11611185293)) (node (lf 61028331806735) (lf 5534662808028219293704) (lf 61028331806735) (lf 61028331806735)) (node (lf 138554572898476) (lf 115462009143366) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 43433863667727) (lf 7379409277394614468624) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 9372026973210245202010) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 7748524298456525225992) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 738675008666370074) (lf 2039929) (lf 2039929))) (node (node (lf 963857191877664914) (lf 9371864807339775852568) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325175) (lf 1125988427059118094) (lf 17114325175) (lf 17114325175)) (node (lf 67626206978075) (lf 882782500161093644) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 891820483057057842) (lf 1056895) (lf 1056895))) (node (node (lf 105014031999119) (lf 9371720695450234617886) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166948361) (lf 141303753916466) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967070879) (lf 882783599672721422) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 1126010965705211978) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670225) (lf 9372026952319524274228) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 111059801817096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 16778215534) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837190414786698) (lf 7527109330774125920272) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8254873651) (lf 725162012505718792) (lf 8254873651) (lf 8254873651)) (node (lf 65426781003847) (lf 9076897037348888281096) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936701104186) (lf 7453376403172240179226) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 32437673631771) (lf 9297870667660967264284) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105535) (lf 17248632906) (lf 2105535) (lf 2105535)) (node (lf 122610245066955) (lf 1098955282677874700) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 115456103563314) (lf 3318163) (lf 3318163))) (node (node (lf 10773132750418941878276) (lf 8855274911780210950174) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14564270217) (lf 1157536168196784198) (lf 14564270217) (lf 14564270217)) (node (lf 1827033) (lf 9224470993237368012814) (lf 1827033) (lf 1827033)) (lf 3350935))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579237) (lf 9298086856935755857978) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 693629112761401352) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 882787994900512790) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697043081) (lf 9372062961325334003728) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074909) (lf 1125988426656464904) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 107761535320076) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298289549712696230074) (lf 9224480007033692536858) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043492070650799079562) (lf 6863008536317934354460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 738675003700289562) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 5682272792713718054926) (lf 6241869909) (lf 6241869909)) (node (lf 3408145) (lf 909834884250943556) (lf 3408145) (lf 3408145))) (node (node (lf 1491112) (lf 9298140884738121613342) (lf 1491112) (lf 1491112)) (node (lf 8634058124478226456770) (lf 1098989370558283850) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990851) (lf 108861986488346) (lf 1990851) (lf 1990851)) (lf 3490121)))) (node (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 19998818348) (lf 9372080991117006307372) (lf 19998818348) (lf 19998818348)) (node (lf 121509793849485) (lf 1126035157578367094) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175161517) (lf 901170) (lf 16175161517) (lf 16175161517))) (node (node (lf 7526974222789667537028) (lf 7379382255796850196496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577405111) (lf 9298140911126400680014) (lf 16577405111) (lf 16577405111)) (node (lf 133605361344659) (lf 74774173073416) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775538391) (lf 9002956946363166375958) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10256777044239291965446) (lf 9371765728147973521432) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309039) (lf 17248141326) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 7453223273088327909388) (lf 14564384981) (lf 14564384981)) (node (lf 69827243663455) (lf 7748542328248197529636) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1302559) (lf 8855419025868775440412) (lf 1302559) (lf 1302559)) (node (lf 5839118407) (lf 141298250924068) (lf 5839118407) (lf 5839118407)) (node (lf 1826911) (lf 738668411596603406) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 9076743949046417866822) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 3288719375) (lf 9371927869829187059758) (lf 3288719375) (lf 3288719375)) (node (lf 61028197556239) (lf 7453124191697502322696) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 137452242026566) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105864873598982) (lf 8855148803294062952464) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622839) (lf 9372081032898448162936) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319301) (lf 9224263824355973709832) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130805) (lf 882790193923768346) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759301641) (lf 9372080980121890029592) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 10805788698) (lf 516157) (lf 516157)) (node (lf 67626072694859) (lf 7748524300655548481548) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105599) (lf 1107993268392067122) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843072142) (lf 9297942726354516951070) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125765) (lf 945863684692525124) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587343) (lf 7748524301755060109326) (lf 17114587343) (lf 17114587343)) (node (lf 3506477) (lf 1098993765584846930) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900803498022609028) (lf 3219847) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702673) (lf 9371846809433940754486) (lf 11879702673) (lf 11879702673)) (node (lf 999912930287337614) (lf 135249057988616) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 693636809342795798) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 7822320286348798918672) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610971) (lf 88519813251080) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426780905495) (lf 5534662810227242549260) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140467) (lf 9076689881661633511450) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1270046982769180699) (lf 6862963500321660567580) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2105533) (lf 2105454) (lf 2105533) (lf 2105533)) (node (lf 122610245001371) (lf 9224470992137856385036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 134148204118066) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447600132) (lf 8043681222930297585694) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1486237360290627659) (lf 141300532625478) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1810649) (lf 10066739222) (lf 1810649) (lf 1810649)) (lf 3473729))) (node (node (node (lf 42334217805837) (lf 878288799225069596) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950966136882) (lf 9371909862027747311674) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432081) (lf 693629116787933192) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863572) (lf 1098960780235522070) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7674638256168252833928) (lf 6862891440528599253016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 725162012774154252) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 9396142092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084797) (lf 945846087204618276) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8043618172539877081226) (lf 7527109337371195686940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1459212463857270853) (lf 891801247240732698) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820749) (lf 7748308128972945932302) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 945863681269973060) (lf 3522833) (lf 3522833))) (node (node (lf 1333096279248805896) (lf 8043618178033072422952) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8634058124478159274122) (lf 1157560357721391178) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974919) (lf 134150754304026) (lf 974919) (lf 974919)) (lf 3293515))))) (node (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 11879653513) (lf 8855220876281263800364) (lf 11879653513) (lf 11879653513)) (node (lf 44535388872717) (lf 1098993768604794962) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711753897) (lf 108862657576996) (lf 16711753897) (lf 16711753897))) (node (node (lf 112711552835723) (lf 927848737299611694) (lf 112711552835723) (lf 112711552835723)) (node (lf 134153036562613) (lf 9372026955618059157562) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033618231379) (lf 7231862342004387381256) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 882787997719232534) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 6420178589958019465240) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 88520081686540) (lf 12685058221) (lf 12685058221)) (node (lf 9076798001593970114710) (lf 675616917301673996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227422780) (lf 7453367401470543560740) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10478164998020239958042) (lf 9150422815860589019164) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 112713432342661) (lf 1107974029354909722) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369885) (lf 693632411296284686) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 1126007667170328644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 8855274920576303972398) (lf 3288702989) (lf 3288702989)) (node (lf 14832738501) (lf 630578717978099720) (lf 14832738501) (lf 14832738501)) (node (lf 16980517037) (lf 111063828348996) (lf 16980517037) (lf 16980517037))) (node (node (lf 1171471) (lf 6862891436130552741904) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 9372026969911710318676) (lf 3825655861) (lf 3825655861)) (node (lf 8929206034056095482002) (lf 7453367386077380771848) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 135805995245751) (lf 9076897045045469675542) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171548823) (lf 8043618169236979400728) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341855) (lf 88520215904270) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 891789696731332620) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889951) (lf 945846089083928612) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 52231030431771) (lf 9372062967922403770396) (lf 52231030431771) (lf 52231030431771)) (node (lf 963883583378350274) (lf 107762944606258) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604055) (lf 891790796242960398) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 9224471024023693590598) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 6863008549512073887796) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 9224011622776840503304) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 137452510462026) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198713999) (lf 6862963493724590800912) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622809) (lf 134151224172660) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269854716114) (lf 9224281838754483224584) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712114361) (lf 1125984577425653786) (lf 16712114361) (lf 16712114361))) (node (node (lf 119307280507017) (lf 7379409283991684235292) (lf 119307280507017) (lf 119307280507017)) (node (lf 466993) (lf 2105394) (lf 466993) (lf 466993)) (node (lf 104576584816600607743361050) (lf 909804097925365772) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 1098987168514752562) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 6863008537417445982238) (lf 270353) (lf 270353)) (node (lf 14564270279) (lf 1107993271278157892) (lf 14564270279) (lf 14564270279)) (node (lf 761945) (lf 9076707889463073259534) (lf 761945) (lf 761945)) (node (lf 3277107) (lf 1108019656671527022) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 9372026953419035902006) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 7231799291609604079624) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 9076491721079005593622) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361882121) (lf 9371864802941729341456) (lf 44531361882121) (lf 44531361882121)) (node (lf 137451571470490) (lf 909801896485855240) (lf 137451571470490) (lf 137451571470490)) (node (lf 119311441649815) (lf 639588120282644492) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578660539) (lf 9076743924857162055706) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120407060603027) (lf 7527055294175667142684) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105521) (lf 16778535034) (lf 2105521) (lf 2105521)) (node (lf 138003407790235) (lf 108861181181966) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424519) (lf 7453376426261984362564) (lf 3424519) (lf 3424519))) (node (node (lf 98967590600869) (lf 9150512888952648220702) (lf 98967590600869) (lf 98967590600869)) (node (lf 129206509478091) (lf 1126008766681628705) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105561) (lf 10067230742) (lf 2105561) (lf 2105561)) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (node (lf 1384585) (lf 9371783753541599313964) (lf 1384585) (lf 1384585)) (node (lf 114912724082885) (lf 1157562557281550418) (lf 114912724082885) (lf 114912724082885)) (node (lf 16644636840) (lf 134151425392676) (lf 16644636840) (lf 16644636840))) (node (node (lf 95118293082253) (lf 981891933633462330) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 9371873843126332932172) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 738665113061720072) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 891795196973989910) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 8043492068447412797464) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 1157536164304470028) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 7305604284502109274124) (lf 5973401625) (lf 5973401625)) (node (lf 16980598973) (lf 9224254832549881741348) (lf 16980598973) (lf 16980598973))) (node (node (lf 121506572230797) (lf 7600977378459460927516) (lf 121506572230797) (lf 121506572230797)) (node (lf 7822338331541218279556) (lf 882795697723179044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853149) (lf 693632415322816526) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 7748542346939895201862) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 8855364992568851546158) (lf 11879686309) (lf 11879686309)) (node (lf 8117504253868195217548) (lf 630578722004631560) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554573144236) (lf 135253084520516) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 43433863553039) (lf 9371648630159615164432) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 9372081014206750490710) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 9076680864566774104072) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117028513516011702) (lf 7305649328194964455450) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118209782145171) (lf 8043681219631762702360) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325179) (lf 909815644944941070) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 1125976880844259340) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118423230) (lf 1107975676206366756) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 87421577519247) (lf 6862963501421172195358) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 115459526115378) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 1107963581577969678) (lf 14967070935) (lf 14967070935)) (node (lf 3506473) (lf 9224317903835385970762) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110511187370117) (lf 3375481) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719377) (lf 9371783757939645825076) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 9127215112) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974481) (lf 137453047332946) (lf 1974481) (lf 1974481))) (node (node (lf 113811198828687) (lf 9150368766067990708240) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341811) (lf 725157614459142152) (lf 4228341811) (lf 4228341811)) (node (lf 1761367) (lf 1098953083654619144) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 882790196742488090) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7969822190145161576584) (lf 8043492070646436053020) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564857) (lf 13288611910) (lf 1564857) (lf 1564857)) (node (lf 138003542139083) (lf 945832894944395276) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260675) (lf 111058056986674) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 7822257243650597011486) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 909835981346619425) (lf 14564270277) (lf 14564270277)) (node (lf 1056849) (lf 1107963581578461198) (lf 1056849) (lf 1056849)) (lf 3359031))) (node (node (node (lf 13624369291) (lf 3473789) (lf 13624369291) (lf 13624369291)) (node (lf 168229171789875) (lf 8043699252721969889338) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 9002686722688942260232) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 738672809643114518) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 79724190736521) (lf 9298140877041540218896) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 88519813742600) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 84671790792716) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501134010) (lf 1125984577426145306) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 120407194820747) (lf 6862999529118679597084) (lf 120407194820747) (lf 120407194820747)) (node (lf 1630403) (lf 945844442500841494) (lf 1630403) (lf 1630403)) (node (lf 9224371956933029609626) (lf 134149948997646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 9076689904751377694788) (lf 3244303) (lf 3244303))) (node (node (lf 12282355881) (lf 8043744273325080887326) (lf 12282355881) (lf 12282355881)) (node (lf 129206375243915) (lf 1157540566511796298) (lf 129206375243915) (lf 129206375243915)) (node (lf 9445732885817342951584) (lf 90170288537626) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663)))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 3959808045) (lf 9371927868729675431980) (lf 3959808045) (lf 3959808045)) (node (lf 13758980293) (lf 141303753916526) (lf 13758980293) (lf 13758980293)) (node (lf 16846250187) (lf 13288128562) (lf 16846250187) (lf 16846250187))) (node (node (lf 112711552835717) (lf 1144052856904466556) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544570728498) (lf 9372081008709192351820) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 133605361377491) (lf 882780298319118344) (lf 133605361377491) (lf 133605361377491)) (node (lf 69826975031351) (lf 909809595483504662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832446984199) (lf 6862999526919656341528) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228341815) (lf 141296640311308) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 9224065668171392303116) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 9002902910864219226148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224602) (lf 8043735265026314502172) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630279) (lf 1157533966891794468) (lf 1630279) (lf 1630279)) (node (lf 16980353229) (lf 7231862345302922264590) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 9224281872839343685702) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 12684992653) (lf 8855419035764380090414) (lf 12684992653) (lf 12684992653)) (node (lf 61028197556295) (lf 6051171642093026263048) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523751535) (lf 13288456262) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448981879765196806) (lf 7526983229984559317008) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12416639157) (lf 9372063002007264231514) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 891787500392595464) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950812216) (lf 9002749782979330211866) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 963870386017198226) (lf 9371909843336049639448) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819226783) (lf 1157562552718147598) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 9076680866765797359628) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056893) (lf 909834881834975282) (lf 1056893) (lf 1056893))) (node (node (lf 8191075032088930599054) (lf 7600842271570151194654) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12101460473106039095304) (lf 141304022384690) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967038159) (lf 9002893891570336563214) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 9076897073632771997770) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703057) (lf 9372080995515052818484) (lf 7583703057) (lf 7583703057)) (node (lf 936862535504150670) (lf 115457848393736) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662547) (lf 135256305746036) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837191354318991) (lf 7896044212248988041232) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924949019) (lf 725164211529007112) (lf 67623924949019) (lf 67623924949019)) (node (lf 47834326425623) (lf 9224470989938833129480) (lf 47834326425623) (lf 47834326425623)) (node (lf 13946306041455445753914) (lf 7748524308352129875994) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 50029859676187) (lf 9371657643955939688476) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548473) (lf 14094180434) (lf 1548473) (lf 1548473)) (node (lf 138003676356819) (lf 1107962482066833420) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326211) (lf 1098993765584617522) (lf 3326211) (lf 3326211))) (node (node (lf 1315079681447624741) (lf 9150422816960100646942) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7969930299079227113608) (lf 945864784204152902) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1827025) (lf 9224480000436622770190) (lf 1827025) (lf 1827025)) (lf 3375425))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864371) (lf 9371873833230728282170) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448465) (lf 7231817306008113594376) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 891795194289471510) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674566190327676371080) (lf 9372080975723843518480) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107765) (lf 725157614727577612) (lf 8389107765) (lf 8389107765)) (node (lf 122609976533143) (lf 108861046964236) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372076526007534436538) (lf 882795691481907236) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8043618172539944263826) (lf 8043600157037493141532) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 46734412161093) (lf 738675009941438490) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869901) (lf 6051207674188580175886) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 9002920942854914785348) (lf 3440913) (lf 3440913))) (node (node (lf 1491118) (lf 9371927861033094037534) (lf 1491118) (lf 1491118)) (node (lf 8043708269824413548682) (lf 1107996566926999585) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16242262210) (lf 111061009776666) (lf 16242262210) (lf 16242262210)) (lf 3162443)))) (node (node (node (node (lf 4630814725) (lf 3178841) (lf 4630814725) (lf 4630814725)) (node (lf 19998916652) (lf 9371756733043346669614) (lf 19998916652) (lf 19998916652)) (node (lf 13758980237) (lf 1157562559697469558) (lf 13758980237) (lf 13758980237)) (node (lf 16980467917) (lf 16375513138) (lf 16980467917) (lf 16980467917))) (node (node (lf 7527046280383705464964) (lf 7895891089861657165840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819292311) (lf 9371927887421373104206) (lf 12819292311) (lf 12819292311)) (node (lf 8929206034056162730178) (lf 1098953083654127624) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775538359) (lf 9224317875248083648534) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 87421443301523) (lf 7379535382582227583000) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309023) (lf 725162012908371982) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 9002749775282748817420) (lf 14564384969) (lf 14564384969)) (node (lf 69826975227999) (lf 909817292064899108) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 17044242358287) (lf 9150566931048665137180) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834057990151) (lf 1098968479837356068) (lf 47834057990151) (lf 47834057990151)) (node (lf 6376087639) (lf 9002749776382260445198) (lf 6376087639) (lf 6376087639)) (node (lf 3440927) (lf 9224317901636362715206) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 13745036271623) (lf 13745036271623)) (node (lf 4228243471) (lf 9298239972726016966702) (lf 4228243471) (lf 4228243471)) (node (lf 61028197523471) (lf 7748272096877392019464) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 115462277578826) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96216999387275) (lf 9150296708473952649232) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622761) (lf 88519813898248) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 7748542312855034740744) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554745) (lf 891797393312727066) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345598984) (lf 6198817663272125448220) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516153) (lf 17248239642) (lf 516153) (lf 516153)) (node (lf 50033349713947) (lf 891789699415851020) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 1126007667169984562) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 6862999530218191224862) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 107762944950340) (lf 13490512069) (lf 13490512069)) (node (lf 14966972575) (lf 9224263827654508593166) (lf 14966972575) (lf 14966972575)) (node (lf 3457327) (lf 1108000964973805650) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900812294115631236) (lf 3244411) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174686383) (lf 7896134305132256542774) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 137448081276936) (lf 5436465229) (lf 5436465229)) (node (lf 1126035163149394130) (lf 7305604289999667413014) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 26939175854093) (lf 7896107262643771342864) (lf 26939175854093) (lf 26939175854093)) (node (lf 104466222637210) (lf 882794046778015752) (lf 104466222637210) (lf 104466222637210)) (node (lf 103367511432038939215052822) (lf 6051171644292049518604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067229403) (lf 9224263834251578359834) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1270064576834273307) (lf 7600833263271384809500) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515697) (lf 16375881844) (lf 1515697) (lf 1515697)) (node (lf 138003676356763) (lf 9224479999337111142412) (lf 138003676356763) (lf 138003676356763)) (node (lf 3482023) (lf 135247849963570) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 7600977379558972555294) (lf 99517413531813) (lf 99517413531813)) (node (lf 181424653697099) (lf 1098987171535028294) (lf 181424653697099) (lf 181424653697099)) (node (lf 1810641) (lf 107762206408726) (lf 1810641) (lf 1810641)) (lf 3506497))) (node (node (node (lf 9887652997286160605188) (lf 878304192388087836) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 134702591025317) (lf 8855419042361449857082) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 9002704737087451774984) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982863540) (lf 1107967979624480790) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10403111059) (lf 7379400274593406222360) (lf 10403111059) (lf 10403111059)) (node (lf 12685107381) (lf 1157507577001721868) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 135249326424076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727731888189) (lf 90167335862308) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1286173) (lf 7600896313666168111132) (lf 1286173) (lf 1286173)) (node (lf 1459208065542299652) (lf 1157536165243994138) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369941) (lf 675618016813301774) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 9076743947946906239044) (lf 3211543) (lf 3211543))) (node (node (lf 11879653541) (lf 9372026945722454507560) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1126010968322555978) (lf 1679437) (lf 1679437)) (node (lf 196820501119046) (lf 135250265948186) (lf 196820501119046) (lf 196820501119046)) (lf 3342667))))) (node (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 1450153) (lf 9371729710346070769708) (lf 1450153) (lf 1450153)) (node (lf 51132458639373) (lf 1108000967859552338) (lf 51132458639373) (lf 51132458639373)) (node (lf 16644964552) (lf 111061680865316) (lf 16644964552) (lf 16644964552))) (node (node (lf 86321394720901) (lf 927848737702264884) (lf 86321394720901) (lf 86321394720901)) (node (lf 134152768102564) (lf 9372080998813587701818) (lf 134152768102564) (lf 134152768102564)) (node (lf 185823237144659) (lf 7305649318299359805448) (lf 185823237144659) (lf 185823237144659)) (node (lf 8523817079) (lf 9076680872263355498518) (lf 8523817079) (lf 8523817079))) (node (node (lf 17044108140551) (lf 6862900447727854010392) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058205) (lf 882794047046451212) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 9076473701182937939980) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025498824769596) (lf 7748515306650433257508) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663781805736280076) (lf 9297996768450533867548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 1157560354500165658) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853205) (lf 7231817309306648477710) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 9076897070334237114436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 9371783754641110941742) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 7231754255613330292744) (lf 121509793800333) (lf 121509793800333)) (node (lf 16174915757) (lf 115461874925636) (lf 16174915757) (lf 16174915757))) (node (node (lf 17043571204103) (lf 7379400270195359711248) (lf 17043571204103) (lf 17043571204103)) (node (lf 3825655833) (lf 9372081013107238862932) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 7748515291257270468616) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 9224480004834669281302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782161559) (lf 9371783742546483036184) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325111) (lf 882794047180668942) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 945832893065084940) (lf 14564368537) (lf 14564368537)) (node (lf 140204578693311) (lf 9076743930354720194596) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 86441664369572614550798358) (lf 9372080982320913285148) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 113263121064130) (lf 141300398063666) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376054815) (lf 909805195020877838) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 945866979804856394) (lf 3260709) (lf 3260709)))) (node (node (node (lf 84122371432581) (lf 3309941) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819226767) (lf 9371765743541136310324) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 82472499068936) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323012656) (lf 14093762642) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 96217938911371) (lf 7600833256674315042832) (lf 96217938911371) (lf 96217938911371)) (node (lf 1531963) (lf 137449759055994) (lf 1531963) (lf 1531963)) (node (lf 1098997070630109380) (lf 945830695921139720) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812229816) (lf 7305793443383040573466) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 828750302635278472) (lf 7526983236581629083676) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1056825) (lf 13154656324) (lf 1056825) (lf 1056825)) (node (lf 121510733439179) (lf 9002920912068589207564) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 1107994367903711282) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 8043600158137004769310) (lf 1319071) (lf 1319071)) (node (lf 119310502125705) (lf 1157560357318737988) (lf 119310502125705) (lf 119310502125705)) (node (lf 761937) (lf 945833994456023054) (lf 761937) (lf 761937)) (node (lf 3309875) (lf 1126034055449444462) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 9372062982216054931510) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 7453160220494521352200) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 9224065673668950442006) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 9150512881256066826256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451705688218) (lf 909815644542287880) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804250415255) (lf 9002650696090946486284) (lf 135804250415255) (lf 135804250415255)) (node (lf 138005018534075) (lf 9224317877447106904090) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 102814874558603) (lf 7600842270470639566876) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105505) (lf 17249026170) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675210) (lf 111060204470286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 7748524331441874059332) (lf 3244301) (lf 3244301))) (node (node (lf 94569275629700) (lf 9298086841542593069086) (lf 94569275629700) (lf 94569275629700)) (node (lf 113813212455051) (lf 1126008767151816774) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777825) (lf 134150485868566) (lf 1777825) (lf 1777825)) (lf 3260741)))) (node (node (node (node (lf 106662426919044) (lf 3277139) (lf 106662426919044) (lf 106662426919044)) (node (lf 11879653541) (lf 7600977387255553949740) (lf 11879653541) (lf 11879653541)) (node (lf 14027432139) (lf 134148204118049) (lf 14027432139) (lf 14027432139)) (node (lf 136355549610152) (lf 135250937036836) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 112711552868493) (lf 954876383787122766) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796951) (lf 9371927886321861476428) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211795902611) (lf 9002749773083725561864) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528440148023) (lf 9002902903167637831702) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650327047) (lf 7527046284777389129752) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091037) (lf 945844441829752844) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 693631315811188748) (lf 8120901717) (lf 8120901717)) (node (lf 16980549853) (lf 7453376408669798318116) (lf 16980549853) (lf 16980549853))) (node (node (lf 121508719730843) (lf 8043699236229295472668) (lf 121508719730843) (lf 121508719730843)) (node (lf 918844288368394372) (lf 1157532867380150308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14832804045) (lf 9002704740385986658318) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 909835983762571334) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 11879686285) (lf 9150512897748741242926) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 9002641686692668473352) (lf 1695823) (lf 1695823)) (node (lf 131957100478636) (lf 137452107808836) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 25840603750407) (lf 6346391609265000529936) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825541145) (lf 9150666044325327929434) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230546) (lf 9224254817156718952456) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050661371592886) (lf 7453223280784909303834) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118209782210711) (lf 9298059816646293913624) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 945844441963970574) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 7305793435686459179020) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 1125990074984284196) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 105014032031887) (lf 7527046288075924013086) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 141301337702450) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070927) (lf 1125977980355887118) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 1098989367538335818) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703087) (lf 9371864822732938641460) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 107761266884616) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974449) (lf 16375513198) (lf 1974449) (lf 1974449))) (node (node (lf 783713206245908618) (lf 9371729694952907980816) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228341787) (lf 10805641224) (lf 4228341787) (lf 4228341787)) (node (lf 48934106587159) (lf 1107960283043577864) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727731871803) (lf 9076680874462378754074) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 972878685320454280) (lf 8855148809891132719132) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564849) (lf 17248600134) (lf 1564849) (lf 1564849)) (node (lf 121510733373595) (lf 9002956940865608237068) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 1107996566926999602) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 7896044219945569435678) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 909835987185123398) (lf 13490495625) (lf 13490495625)) (node (lf 106390194915959185433296928) (lf 1125977980356378638) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506487))) (node (node (node (lf 909811796654784651) (lf 3506557) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 168229171806259) (lf 9371864826031473524794) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 9076473698983914684424) (lf 14027448525) (lf 14027448525)) (node (lf 136905641320629) (lf 9076536757075279380502) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 114908697059465) (lf 9371927853336512643088) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107771) (lf 1098966828892192776) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 90169349013516) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034555501002938) (lf 9076897047244492931098) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 120409073868947) (lf 7822230220953321111580) (lf 120409073868947) (lf 120409073868947)) (node (lf 1663171) (lf 1157560354231730198) (lf 1663171) (lf 1663171)) (node (lf 9224362949183415074970) (lf 135249460641806) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 9224263857341322543172) (lf 3293455) (lf 3293455))) (node (node (lf 12215238824) (lf 8855419026968287068190) (lf 12215238824) (lf 12215238824)) (node (lf 129207314800843) (lf 111061479833674) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990891) (lf 10335174682) (lf 1990891) (lf 1990891)) (lf 3424585)))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 163831125229612) (lf 9372026947921477763116) (lf 163831125229612) (lf 163831125229612)) (node (lf 112713566560397) (lf 141304022384750) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517099) (lf 13556596786) (lf 16980517099) (lf 16980517099))) (node (node (lf 112711552966797) (lf 5829855753602429288464) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544570728470) (lf 9150548944137946316878) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 120410953375891) (lf 909801896485994504) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 9076707893861119770646) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856673923078) (lf 7379508360984463310872) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228341791) (lf 1125988426924900364) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 7231862344203410636812) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 9076689887159191650340) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939724) (lf 8043744272225569259548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5839069255) (lf 909817295487451172) (lf 5839069255) (lf 5839069255)) (node (lf 14832738461) (lf 7305649321597894688782) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 945864780781600838) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 846773498580074636) (lf 9150566940944269787182) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 639585917232857096) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 134153707094086) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593097067841052678) (lf 7895918111459421437968) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416639145) (lf 9372063014101892137072) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 9002902895471056437256) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259286072) (lf 9076536759274302636058) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 963870386419859607) (lf 9372026936926361485336) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325167) (lf 10805755926) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905947) (lf 9224254819355742208012) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056889) (lf 945863679390810162) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104918) (lf 8855220868584682405918) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101460473106039078920) (lf 891820489163980868) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587351) (lf 9076680867865308987406) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 9224471026222716846154) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702701) (lf 8043618185729653817398) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 9127706632) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846348531) (lf 137455329034356) (lf 16846348531) (lf 16846348531))) (node (node (lf 927837191354310794) (lf 8043618164838932889616) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254873627) (lf 738678858701897736) (lf 8254873627) (lf 8254873627)) (node (lf 65426781003799) (lf 9224479997138087886856) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702428837122097210) (lf 891797395997245466) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 50031738724379) (lf 6862945485923151052828) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 17248698450) (lf 1548465) (lf 1548465)) (node (lf 122610245066907) (lf 1125976880844750860) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 1108000964973576242) (lf 3350935) (lf 3350935))) (node (node (lf 1315075283132653572) (lf 9297996769550045495326) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1663051) (lf 108859033698337) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 84672461881366) (lf 2105567) (lf 2105567)) (lf 3408193))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834789) (lf 8043735281518988918842) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 7305604282303086018568) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 945838390623223830) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 5829873772398985314328) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 10805673996) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068439) (lf 111060070252556) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 891802890870865956) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 9371765730346996776988) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 42336097181701) (lf 141297579343898) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389369947) (lf 675618012786769934) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 9076707919149887209540) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 9372026940224896368670) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 1107996569813041226) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974959) (lf 115459056353306) (lf 974959) (lf 974959)) (lf 3244363)))) (node (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 19998916654) (lf 7600896323561772761134) (lf 19998916654) (lf 19998916654)) (node (lf 14027432133) (lf 5239505895649074839560) (lf 14027432133) (lf 14027432133)) (node (lf 16980467885) (lf 16509747250) (lf 16980467885) (lf 16980467885))) (node (node (lf 7527046286980976582794) (lf 9371630615761105649680) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577454263) (lf 9372026966613175435342) (lf 16577454263) (lf 16577454263)) (node (lf 8043744303020015894674) (lf 1107960283043086344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204444672215) (lf 1098960780236013590) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100615582834835) (lf 7527109335172172431384) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341879) (lf 725164211931660302) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 9076536751577721241612) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 9002920925262728740900) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696870935) (lf 9298140883638609985564) (lf 34636696870935) (lf 34636696870935)) (node (lf 5839052807) (lf 1107975679092113444) (lf 5839052807) (lf 5839052807)) (node (lf 6376087631) (lf 9076536752677232869390) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 1098987168515080262) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (node (lf 7449600047) (lf 9372026949020989390894) (lf 7449600047) (lf 7449600047)) (node (lf 61029271330831) (lf 639585921259388936) (lf 61029271330831) (lf 61029271330831)) (node (lf 8523735119) (lf 13556891722) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431691) (lf 9297870661063897497616) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622837) (lf 88520082333708) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 909801898902110216) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130777) (lf 945840589646479386) (lf 16712130777) (lf 16712130777))) (node (node (lf 10330573028833030774806) (lf 6346391615862070296604) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 516145) (lf 11007172644) (lf 516145) (lf 516145)) (node (lf 67626072694811) (lf 9002902897670079692812) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 909835981346619442) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 7600869293167915466782) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 141300398407748) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587295) (lf 7748542316153569624078) (lf 17114587295) (lf 17114587295)) (node (lf 3162419) (lf 1126015363751723090) (lf 3162419) (lf 3162419)))) (node (node (node (lf 900812294652502148) (lf 3277179) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686313) (lf 9150512902146787754038) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 5682272789415183171592) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 7748326147769501958166) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 8043681215233716191248) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705696443) (lf 1157532865501102088) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 7231763265011608305676) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067229371) (lf 9002920919765170602010) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1270064576834289691) (lf 8043555121041219354652) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515681) (lf 17248977012) (lf 1515681) (lf 1515681)) (node (lf 138003407855819) (lf 82472901722126) (lf 138003407855819) (lf 138003407855819)) (node (lf 3514795) (lf 137447141654578) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 8043699237328807100446) (lf 95119098552453) (lf 95119098552453)) (node (lf 181425459003467) (lf 1107994367903711265) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105565) (lf 108861718052886) (lf 2105565) (lf 2105565)) (lf 3522881))) (node (node (node (lf 9887797121270329483268) (lf 981891931620196380) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702859460773) (lf 9150566947541339553850) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027399313) (lf 9076491713382424199176) (lf 14027399313) (lf 14027399313)) (node (lf 1117027414004367540) (lf 1125982378402398230) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14161207443) (lf 7895909108658213191704) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 725164211797442572) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571222) (lf 137448349712396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227619420) (lf 1107975676205875236) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 33537051025421) (lf 7822257242551085383708) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463588810756) (lf 1157540563290570778) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6241820701) (lf 9002686725987477143566) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 9224317900536851087428) (lf 3277079) (lf 3277079))) (node (node (lf 12416524453) (lf 9372080988917983051816) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 1157562556744679498) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081609) (lf 137449289236506) (lf 16712081609) (lf 16712081609)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p30818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc3c250c980d6003a863c2fb0311246e331891aa18b430441250c38b9e1dde3c1885310511d763ae8776a18321d43cc416d82da003a85fc14311ca062285ec73f0e7a1cec32886a90d5619f4266828d04e242ee24390b99ffe09aa85bc06520d942d629d9082a16717bc33d50b181f623c2857c9390d1e24d2856c73f0e7a1cec55d868f155942ae159909aa1531d0439f860ea14f1d0439f85e90bca0f5430350a586c20d6c14050a3879e0e3a523c381148e0762549c7410e7e0834304477b8ec21dea548c73f0e7a17942ef867d0d0619542614a8f80ca0652546c5e906ce0d9402a80fa94df1d0439f82030c11024612f8608811b0244046873d0e8218cc39f8a4f03ba1822048c08d0122293c10181e8949f1cf43a090a30c6528a61be8a4703ad26463a0873f0e7a19f42f7862a91cb1e444348780811b1cfc39d8a930e7a2a540468663214a293a046c73d0e8218cc038873b15221cc42f485d706ca0d4c31586110c2629bc4c8808d11ca071412a846d0c9621043af877901ce02941248457145202b45464a6f8e761cf454a87310bbe175c1ad83530382161417d870710de1d7c3cb818702a20b8c2b68a6f02ae2a3a41ec75d10790206040800ea14b1cf41b087410c6608cc1ad89338cbe0a2a048c73d0e8218cc39f873b15262a5439885e506ce0d841ad90a50122264400f814f214e24cc52785170566426c32f80250515429e39f873b15260ab439e8a950cc61cc42f2836706c242940488991029e426c28b8932a14b1cfc39d8a930e7a2a5439885e50bbe0d9c1b0835b214600840f18a4f029e066433182ad1266264428b909aa1470d941ad8236a1431d0439f860900ae181a84fc73f0e761aaa84ec101001d1fc641f87f094cf00940074a65876e0dcc2654a6183ba0a2a52dc0fd001d2966033800e93f301b4007488984aa11b4075446994b21cec39f8a670e821cf42f285df0c562224234850f0a26298452d8383098525de12a846d0c95246e17a870688d322243a0873d14b218ac316873b0bbe0d9c1ad909d08d225dc04b819888d31cec39f8a670e82299439e8a690e6217941b383610b0a0bec383909b10ce0d1415882b30eb227e448d8839029e192c02b846914b5427639d873f14ce1cf453485e50bbe197c33084c514c1426e17d85850d721c1c84cc84f212f21a443350958bd20d9c1b2808f01f5222644490938e7e1d043044a478f521fa641187e891131d0439e8a590c5a1cec39f8a6714d222241b090912086291a848c6550be91e1e3b0878694b3184439d835b06a62d9c16f8b4505a62962847c73f211b1d04303508b82ae42263678b8a948f291c843c66316bd4216813884ea1070b4c800508180d205ea83fc48b101f000440788350e9941f60d68172a0f713bc1d55079820241de034800ea0eb14ec24450738e7616ec2f6416b865605ac0dc4961a0e60bbc1758960a0e7256c17c8986a0e31cdc285859d0b9d41be41687d8a0cb11dc832506d86a6175c0dc4167839206520b1c16702c6003a835c065013941a618381c902ca065282ed05d0ad1241605680ab1209419e32985f4a0cb0e0c1ea417780ca003a0bac177001205d2831c36b08e216bc5a090570bda0f8c2918392a0c30e0c2c7842c9683161c2c4839292272d0459f83689217242c0548912a0bf1f5c1a4505788e2415c2f6505d893e128432d856ca0b70dac1c850598ca21aaa82bc3bb08a541560328098a0a70b4c13750518ec220c2416c75b10a12056434881490071d7c41685ce88170be42c0822b08161eec4178802a09f0a9434a83490e461f54439c87510e5216e1f185688efb216c3be4f299e5214f479147cb90d21f2a826c48902be20343c4c84b0f11412e308863084bf097c18281dd046d41260e5814d0bca0da2823c6570be94116042800ea08707741828282828f072c0a350418c2217d281fc75f0fb940f61b6800e8fef122c3fb877ca07720d43da50399e4217dc78e503787fa0f7281ac3dd1fcf3f9c10e414d83960532819c36b001d40c61ef902f8f662032816c82310c140ae425876c874b0db41d2502987fa0f7a391c7330e45409e4348790a04b0d2441e883f0fb51d3e0af878b0e9e1fe41f05023901a2176425885c903721d440d43ab86da0eaa3bfc8350efd05a62ef85d706ce0d4c0b4856b01fe06da810c5e906ce0d9404780f69fe33fc41f047498e92000280fcfef0f1140760318ffaa037066c0af47578eae1ee23a9c7b70ea300043a98750a0330f8480bcfe7043d1dae42d876aa02b13bc09c480b8046003a3fbc85b10151ece42587f68e971ecc0eb874b0f491eae3ab87aaa0071d0439e9002a0270dbc0138417072540463d187aea01f3f844044fd980023f640ed500d8cc61984805c26d20133ffc244481190462042803c835101d40161de8606a00710543155001891609bc7ffc81110461f1a7fecc15086a2f8a7fdc027001d3fe63df87a390b21e8a7fbc27904d93fd641a87c49fe70f7c7f8c0010fee3fbe42587489fdb018c0694aa18d1e2a827f5c01d03ad3fa67f1837c9fcf1edc7f2c8230ff53f8e3fa8fe190b21f8a7efc73f0e7613b43544a358e821cec51a8a3b0c720f827eec1d91fb700047ecc7a310b21d0a7ebc01f0be23f56031800e9fa70d6c1a982dc9fa3212c3d94fcf8be217bc7e6c4ef0949) (ReplayFast.packedGroup 6 0x11a424684ff0d4a17d20b6d0990d69014e39e873b0e822ae417d8585038204ac39f8ab70e6217a41b383650cc2143c381886710d621bc3ac875b0ebe1e0441388170f2e173c25890c7080a02341f18a9f08c6117c4788a8901f62a34029803b13fa24dc158814282d71234261411d8e821cec01183850239058e3a0873d0c6505861ad83530c2a0b8a063c73d0e761d0455c82fb0b0a1cfc55b873106c20d6c063875910ce29bc48d87071266294a092c7850ebe215435c412380d2296a08eca890e761d042f4836506ce04ac07d88f10bca0d840a78ad1008624da06ec73b0e82219c39e8ab905f6161439f8ab70e62198438340c78e761d040e0873f156e1e0406389370a2e0acc09f40c78bca0d9c1b0814b02561cec39f87410bd20d9c1b280c711e203ec02880530c1d031e39d873f0e822adc0928aab01ba294c0ca80c7056204744fe40c78e761d0406e8a53024a2aac3eb81c10e7a1cec3a08ab905f61cc4427873f156e142c0ca8349104e17941b3836106b6053c08e80c700420a2c32f86b8818f0d9c1b085e5029e036439d873f0e822adc28588930e620d6c02e80c7001e058c142865f0d69031e39d873f0e822adc285873d157216140e0812b0e6217a42eb80c713ee169c19085cf147e119c231808d153e433406583e7077e114a063c7410e76175c1b3812308d20c5418d8a85147e031c0b5411d86ce0d842f2814f00761cec39f8741156e142c41387730e7a2ae42c281c111261cc402b804b151211ac2e7907101d2169c55980a513ee04740b6906c824b1cec3a087d70e7a2ae417d81c10e7e2adc3988125024e27dc23482a9063a0d2439d874101ba294c39f85e506ce0d840a78161032a23c4028860e832b04ac3a0873b04a609444fe825f142d05863a0873b00a6015c478825313f903763eb879b0f021cf439d874115720bec0e0812b0e7e2adc39885e906ce0d941568161126e06542e1850b0a262aac54490cf024a049c4fb8469063a0d240d580a501ee23c43cc87410e7617941b0833f04a603744fe81ab00ae27dc092814c8f331cec3a0873f156e06542898a890a162aac2e1878102c224dc15687d70f361cf455c82fb038204ac3988afd024a049c4fb8469063a0d240d5825301be27f402b8aca832b1cec3a0873f156e0ab439e8ab90cc6213c39886b882c71cec39f8741156e048408f8aab0d1e11a20b0c2ad0382145c09f412b8e7a1cec3a08ab90e7e2adc03887d1126e070c28b82b320de42dc83781610e761d0409589f70fa224dc0e188930bbe0d9c1ad819502a201940b19087001e2a144328165062e1d8c55987990b46069a843c73d0e761d0455c873f156e421c529866305ea0584449873100ca058c0078a8502ca2acc2bb86cf0e0541be39e873b0e821cfc843812b13ee1f4449b836106a604140858109155611a415186a50cfa41ba86ac1c30b0a431a844c155211142fe0e190bea1a313b4151508786c20d6c5378280a0b31cfc39d9058a10b1cfc39e84bb0caa19ea426c0fd02ed1e0e429878282c30d841ad8025004e05843e6c2811521058639e873b0e822ae439f8ab706c20d6c843412b909a1d0439d873d1572224c39f8ab706c20d6c1a9812b02c20a8c09487cc82c304ac426873b0e82224c2eb836706c20d6c1a982a103760584007901d004a007c14090850cb23f7c85350858e7e1cf42f285df20de130c34141618e761d041a985d706ce04ac15081b702a21a1439f8ab70fa224dc1598517038601c439e8ab90e6205844d1906f0b0a0bec32f8187210a1ad2095c73b0e7e04ac355865120dd04ae234884d0e761cfc3a08ab70e7a2ae4449836106b604ac3e6c00f004a009c1408a530cc61f3285bc9a30b0a431c472813e8fb31f641a447cd95222d7a095c73b0e7e1d0455b85e50bae0d9c1a987cd0d1e2aac09584ff020206da426c36700c642da3e6c73b0e821f4449b85e50bae1f3407e810116de13fc86847cd8bae0d9c1a987cd036d05862ef836706b605840ca47cd820a1cec39f8741156e1f4449b82b30a2e1cf455c87310bbe0d9c1ad835320de065432f89a30d6a161417d884d109e1d8c3ac87cd10ce0a5c381831521b5434e3ac884f0d7141be39e873b0e822ae439f8ab706c20d6c142906ea1a304345555087851641be8438a52981341bc1a44b878386050c0758a8f8f06214c3ba47d1a19e2a3c08287410e761cf455c873f156e1cc408e90d10242047c07f80fd13ee268c55584690d5e142c34782a9063a2e1c6048bb302aa054c80686b510ae0a5c3b087d0951f434c867810500e21d0439d889306ce0d6c1a9800f00c601940338a8f20da268c4fb90d521b211a40938aab0b4e435c39e873b0e822ae417d858503821cc41ad8353030e1e3c3cb87630ebe1e6443781a70e060c5c86dc6c905c62a1286cc73d0e761d0455c82fb0b0a070439885df0bae0c7486c81870f1e1e5c3b1875f0f3221bc0d387030b461b242b68ab2a1b31cec3a0835b06a6435e0a982dd150921d643a87cca1ab1cec3a0873d15721cfc55b836106b6197c331828514a5434e2f2836706c2007c0a750d18bbe0d9c1ad90cf01fa0652547c5df06ce0d6c54750cf86ce0d842f2814aa19b1d0439d85e90bbe0d9c1b2835b085a0fac035806d07ce2acc07b819720da2a7c47889a313ee02ac0aa8b20a197)) (q (ReplayFast.packedGroup 6 0x1cf42eb80910a1e15b42b5865508c219f433d8491001e078c18d81628a1f1cf439d86530c221bb2230c35b06ca08dc527831b87d20fb2048c0910e7a1cec32986ee8123177c1ad8367032e1cec2f4836506a60c6c0488a8308c203dc83688d913b2055459080a9049204aa230c73b01222a0c2ef835b06ce065c18d806f0bca175c1b0835308c22e2c2878b7d0a762dfc22f814b036e2da449389d90212042c23490d114f5143e1b6844b0c260fea230c0a50e761cf454382fb0b0a2a0c32f839500a61cc42eb836706a605544ec81b708be143c60687030a7a14dc4328bff0ec6112c4028a7508c21102287c53f16ad117e1b680ff0caa3f32048c50f05ae024218dc73d0e76269c4d089890d9e143c048c2d1176901be32f85df06ce0d6c048819700de01ac18d845f06b60d4c16e806b0b3e169c052873d0e760324065812b0a26269c4aa89a113121b3c307c1591715169e39e873b0119167e39e873b0bbe175c2b685690c22196c376451386b60d4c16e873d0e76167c04685128b3f070439e873b0e622a1c54189d90b0a0bec38385a30642055443881a90a8b1d843d045138e7612c4287cb8b05a62dda18dc06f00d602942ef835b06ce02440cb80030cbe0db43a0873f0e7a1cec2f485d706a60fb42f7867b0c66184421690610ada0b8c84283a7075202fc06480cb0256143c2a2831b161a2c0458882150a7a2a0a18dc73f0e7a1cec39885e506ce0d8418d814f00e623cc47a88e1113e144c85545458e7a1cec50d89b3142a4224506431b8382014c127873f0e7a1cec39885e506ce0d8401d805b0296049c234854508da01cc0748a1b14321de417d903f0635151639f873d0e761cc447988f511c20aa4289909a87db1d0439e862c80df02443a0873d056201bc0b183ed0c59143e029873d0e761cc4456896108da095428788670eb220e4325450f8e7a1cec4d387310bbe175c38387010aee1b242b689a089b3409432544b182ae054c4fa445f86da1d0439f8609074e0ef422f446385aa400222fc5e90bbe10b4527831583ba2a42158c36506b60656537823682571cec095896a82d30b5c10e412b8e7a1cec5218a3b2116289a048c7410e7e1cf40958991012218ca095c06d0bd201a4001812b20c20db42f485d708ae0e9a095c5df0bd210b406ec36d077a0e42029c7410e76177c1b3835b0256014c0cc89a2818f0efc02d408d8c221bc2029c12b0e761d042f4836706ca037407d88f100a6023403a8af880a71cec39f8741156e0d941a9835b06c2031c08280dd209224dc2f48367025603ec47880530e7a2ae40b481950cc2198c5528a5320c22a248548043159601cc5308a16832b1cec39f8741156e0d941a9835b06c2031c08280dd209224dc15985170e7a2ae4398909a82d317a409580530bbe10b439d873f0e822adc1b2835306b60d84063810501ba412449b82b30a2e0d9c07d88f10e7a2ae417d858503821cc42f285d70cbe421438388670eb2209c42786b50d0a13fc55584d709b22c4457580e50b9d037639d8741007603745528315126e1cf455c858505f6065439f8ab70a2e05a20cac053018e04143a0873b0bca177c2eb836706c20d4c0a881b713ee054c0aa8a85156615b4374819481bb014c06381050e7a1cec3a08ab905f6161439f8ab70e62177c2eb836706a6198428780dd02a206dc4fb8155156615b42b486c909061c0c43581618eb6205c25740dd8e761cfc3a08ab70e7a2ae4063810505f616142f2836706c20ac2029c0c7020a1cf439d874115720bec2c2873f156e17941b3836100a6054406e803b02c22a94158c2b10a1e05a60e082b3028623940c2416181ba014c3a0873b02c22acc2b0806d018e17942ef816909861d0439d8893101505a62b08565020a1d0439d88930bca177c2eb836706c20d4c00281690296130c4fb89370212042c2348aab054613f435285f5077e0fa41c740dd80a61d0439d816115661594063810511260d941b0835b06a6412449b80dd02d227dc084810b08d22aac15186a5023b184c2fa40dd8e821cec06e811d1549037639d873f0e822adc1b2835306b60d840638105209224dc15985170e7a2ae4398866121a6037208ec73b0e82014c0368893001e129c39d874106ca0d4c1ad8361018e041482489370bd20d9c09580fb11e2014c0b08ab30ac2004422f8a8900862b2c575807509120234404811d0e8a2b7c3f1838088bf17942ef8387098505863a0873b02c2167455580c7020a17942eb859f153e0d4c1b385a313ee06ec22584fd09061cf455c858500a605441eb845f0ec6207c2a286c90a5e0404036817d02f20d6c16f445f8e7a1cec3a08ab905f616140e0878f03090586029815102c10c6e154831b06910586063810502561d0439d85e506ce0d840a5816115f1014e063810502561d0439d85d706ce0d4c0db89f700a62acc0aa85a316020c540b0c9370e761cfc3a08ab70566145c39e8ab905f616140e0812b0e6217a41b38365030a1e443ac8781104e050c2e7803b01ca42c2029cb3d0e761d041a985d7018e04141b381b713ee0d6c0d08153150a058455280530d920b8a18ac0c7020a433a0b0c73b0e820d4c2eb80c7020a0d9c0db89f702a62a140b085e506c206560ca82b1829624da0cac73b0e820d4c2eb80c7020a0d9c0db89f71126179408581091556) (ReplayFast.packedGroup 6 0x7240c943f786de0fda0ddc1c7037506de0e381b6871b0dac1c6439386d60e4a250c3710941127e1b8849e893b0dc424e438b86d60e2a1d4c36d07510e9e1b683a689470dc425144a586e212921f9c36f07e50fee1b783fa829f072c0a74149839605220a5c1cb02950fd61b783f487f30dbc1fc49338c26400a397c73b0e5d1b1e39f86c6924f03fc7e741b5838e06d20dcc1c703711cb639d872c8e571cec39547298e761ca238ac73d0e291bc61b586f0832f072c0cb49118b1a41a2481c26f0f8a08723efc3490b9e41443ef47d58faa0d223f0c3490fc21f7a47ac26f043e1f1681d87c491e706b406848f180c603b404e480581fa06b4840445b80d2201222ac45b0baa115246cc5df0bae0d6c1a9856d05c21e5a465ca93214d22b6146826e8d1717ec60e46898d121cfc39d868a8ff704a415147d78db240b43fd474d8e9a00023cbc7970fc61cf439d87d6913f036c05c476f90461dba44ac9b901562332449c9e9015223a234ac9e50152239a344c73f0e761a2455084688d131a2434a8a5e90bf20d442f468b8d162a62433c88910ce2f6a444c43b087a2f4a433c43717e121460808566909f15041f0468b94ba1a2c54b483b8db2408c245483981fa06b409c47b98f721b643e98862903f1cf439d8a3314621b343659018900b06b406b47e38da21b3c0b147d78f2e2a743668a9a8f2f1cf439d8a7114ea1b2c53946398e76058c51d86cf144d183e502863914050d9e1b280a506a609241eb85df0bae0d6c171856d0c1e0d9c50f8a7104821f421b3c3d70bbe175c2b68367014a41b421d87d113a202cc511460f87ae177c2eb856d06ce0294836873d0e761e84120843b0f2e28cc5188a2b0d9a183a31ec6450c7a014a3e8cb810a82305a3d0cb8105ae305a3ccc8cb11c602cc45a47978e821cec4f489e30c7626d23b6c19d006602ec0008fef0ed91e460e082af02851e16021825100e62e1a3bcc5b10e5d1dde23b85890bd9192639c86488ec711fc07b4647849e191a3b0c73d057e19d43634199839206623afc2fb0e091bc601190a2832f049c15c81968ccb14742da84710bd9142e2e790c5035512c60e280750b060622249c1c105ee01cc0c4438784f238520adc001203e056a12fc2b30a2e173c3bb813e83c7019c1fa41978a42052a0b1c73d0e76078c2f281630bbe132c553873f15760d841ad875f16bd058e3a0873f02c60f3c303416389620e1c0b1806315f2078c5af873d0e76177c034835b06ce065c4d385370e7e2aec2f485e506ca0d8407d814f15a223d449d8041008601d403989ff15162a5450d906504be142a1c3c1e30e7a1cec39f8abb06ce17a42f2836506c20d6c0118027005203ec145814f11ea295449d8b5f15a219940218aa7070e2a2a0b1c73d0e76225400781e30e7a1cec39f8abb06ce17941b0835b211e2d7c1e7814f12761d840f185e50bbe1314249848f01fe0aa40b145a78b3e169a29bc7410e7e4012258c6f10962423c1de81e30a6e2d7a378c4b10e7a1cec39f874106ce17a41b286f111ea03e41e486068de312c437883c90de2008406c821300b91bc625881e30e7a1cec39f8abb0bca177c1b0835b0de22a2c5af83bd09961d86553875f8cca0a1452a475b8cb23f7a378c73b0e7a0d9c1b085e5029e1bc449d4759882e1d16033809a8de3010c56844b196362d3c2588b5a8ddf15fc85f44b18e7a1cec2f485d7087a12c229bc1e30e7a1cec39f8abb0bca177c1b0835b0516132c285ca550cca2a9a258c45915451246417877887db095423680e683c7197c39e873b0e7e2aec3a08731211e0fb40f1893b0566145c35c885110a620ec2488a8d0c111246029873d0e761cc44bb88f483c742840f143ed83c61cf439d83ed214224ea1f6c07103c600ec32f873d0e761cfc55d80530e62070c15985170d722144429877507da222447a43ed8e7e078c847874100aa18220f1c65f0e7a1cec39f8abb0e620d9c2f28361029e24ec0f181050249078e84781e3077a424c548836106b6080c14041e3a11e1cf439d836706c217940a7893b0bd20f5484281e285531cfc39d86a883c717942eb84fd0e7e1cec0b186510d51058e39e873b06c20d4c151816282db019484e4163855229a2048c585218e14dc383406f83c60244037836d0e821cf40b180fd02da18ca0c2c4ef026505b60c2873f0e7a0d841ad800f071200a4140868282c7078c0b1816d08d20d841a981850546194439f873d0cf60e0c84642f986da008c1df838e82db078c0b690850e7a1d0431981858bd2177c216861307d905b6146905906ce0d842f2814b06b6177c0cc81e30cbe1cfc39d85d709fe05b40c289a513321a3c2484185851a41642f285d709fe197c0f1835b0bbe0d9c0cc8361029605b415481c301220544398818485531cf439d90ad09222ab20b6c73f0e7a1cec3988911120624e449d893509620be42c282a90a1605b438341e386b60d9411b836d00de02440f1800f01fa040439f873d06c20d4c5a28b3916ae1bbc23482a30ca242f4253867a8ddf0a34149905916c504960e182b30a2e049409f41858b0a0bec38381850a6f21bc289c82f0f2d143e32885f489631cfc39d90ae83c7078c0148a90892304345b740919fa60242230c461134226240ac895488c312c44ec815515050c6e1b685f48123177c037836d0e7e))) (q (q (ReplayFast.packedGroup 6 0xff421483dd162a1fd411387a312ed0d9e86285e90bae11441b2835b06ce29bc11b860f0bf22e541138b0886cf28443a085e90bae4314228873d06ca2a4c53788cb0852009c31583930bde184409480f906ce2cac5f488890482207a1b3c5e90bae114421a82a986ce009c1b581f5055227fa1b3c5d706b60d4c85682e30f2e0d9c59a42a98bca177c2eb836106b60d4c004809b02ce03f408082a309fa0aa2094c429004e17942ef85d706a6018c4b581f501ae04a485281b71322410c2624a11a18a17e45e9460f8e821cec30748778c8e20f443b4a07840207c231dcfd1043d183e31d860f140d18ee31e87410e76284431d8a12a18f184c033841d07ed431649986130e821cfc39e85e90bca0d941ad86070c5a18ac30483d5083a084c11b50bd85a6240a85bc61307ed42c612a846d215f2104325505d8bb6174c293852120b942b62c3856ca157082c0f950a9849209640f950a7866a06e202bc0570582053a851c65b0ac604042514a15942a035a850c25b01f5427611c8a22a13710d41ee509984063f3c0f981e9056a423619782a2a1171ecc1ee5089835e091c06b508789ae121a55dc28d157542167e88bb4a0f30a340f950718ea60872837c20303e541b610f82391f9d41a61d483c108ad41961018fcf03e6418611c828d11e9416600d8b86a0a3129c24e504f8ac60404586504985fa0b720b6c37102d9410e1b89078a07f06dc06b4b11860a095c1b44b0f96222c3c1b4501fa03e086a33cc6530cf21bca81dc753043540ce256866c95fb13ec099437b86f61f943d983dd085e2bf41d5502d8a4e052a812c82d0d71407e11081e6a03b11cc1d350038f660f7a7fdc52f09113fe60128fd486f70dec1d683a915fb133457e4fef84260f243054fdf890e3f4e1d684cd07513f3e10181f09f9b11bc22b4c0d87fa0e4a54dca9b0ff922b645681f497ff0b4447a49b3877a26ca548c3cf15212ed600b802f0e912e2e11c821e970f1d2457587b313712e061378b7f9fea1d32051cc4b002e380a04fc0a30006027a5bec32f04912dde37986ed06661de25b7c57307012da615d86c696c70f041d34b5f852609ba5abc21d0f8a09b25a7c3bf07512d16297902894b7296c1c04b4189760e4a4dcc9b907b9155658d84a28a9315242aa85ec967b009c1c74b3989762c862508b1b800a0e4a586c65b09492c0610581f095fb121c40688090f663f841ee89b906f52be6818848a95d7296c1be4ad184160a640f94acb831605c255dc27104d52ae61f08ab7a05e1222553c01d154d2ace10381f0955b00b46bc4aab82e607240c685ec954f00546544aa58ede1eda551c29314b92a864078486953f0e4c54ec4a709112a6e3ab821a95330ee41d34a97877a0e9a54ac24104352a46011905a951700545024a89899a29d2543c77d02352a1613c8015134929ee3cf834894eb0ef41d44a73804e416c1c7851b0b1e17b2534c51f0d8d297e1b585f494bb09e41354a5b9fc2000252ac7b70435294e0168750949f1d443e3826a948707d40f881af056f0adc15146db85b21b6a51fc47b01f11b6e16d83688b331b6c2fa430f8b320c3c0cc4a2b83fa07c2513c4270725288e14681f4943f0f8450dc4cd085e0eaa50cc53d074e0ea421784cd07c240bc4184a1780d206b422d8a1581a2091407d4a05805e1d42501c8110f5127fe0328ffa93fb0a343b3c1f503e608e40fb876693ef26940ed828d0f4a07d47e88239043527a629e883105a220348008fd1051a087c4f2c23903e926e61d689b3885e0e9a3b3c74b043501fe01680db00261d243b3807e934f09e44d2c26b13473fe40ed49a185a2240a4ccc21b131307dc11c81f092ef00640eb491b80ca009c819490b86d6419a482c2d104da087413888d9844207aa434c4ad090d216612187bd0e8520ce1b6883290a700a40f5484b890e403c1c0484586da213241fc53d05a20f8441ac26f0f921ff2419c025109920c629e848a905f20f440e431f863e413a3c2c46b0f09097e0e1825e81230704048482b8e6a426a414c6c911b11bbe28886ee904f241448547918a221e42323c7390c8d049639b81248ebf1cd43af48238e6e246a3f9c1c1218d1ae639b86b88d6f1cdc35b41878382061a0c1c1c1030506260e081888e3f1ccc38f47218e661c8235ac7370d691c0639a870081d7071407540e7838a039a325c7390c95050e0e18142827f070c09f413d838604f20a0c1c302811c0e39a87028e0f1cd438346ff8e6a1bfa382c7350e091f4e41787f28f3f20bc3cf47558fa61d523e4c7d30f911e36411878c8ed3208c3b44807907e201a400c83f10011ef641f87bc8bfb214c2fe403990a600e240bc853102d1fbe42987ee904321a441047ff90d21ffa3c5c8350f151d9e42587668a33216428c482590b221122fec8330bf9173e41885ce903b20ac2e747dd9052173a3edc8270b9d1d9641285ce8a33207428c43498fba0d223a1c7db069100e63b2803880031d0c00047558eaa00023a3c747000125ae1b5901c834f06fc0d341a9837e06a2074c1c501d106ae0df81aa8ef31cec3bc4763839a1d8a3acc0270eb10e46014839083c70dbc0f143ed838a0fb24aac73912ed24ee1b58b409273148c832493788ee418249ac2bd208503ee0e680fa81eb073407a40f9839a03e21c7c36b071d03de0e680f68327) (ReplayFast.packedGroup 6 0x1d04304805303da29bc30383c90e7a1cec0478b8f15be00543b382210c5a17bc355824e811f1cfc3a0860900a607b45378607079207dc158873d0e76191c110862d0bde1844355808f003a0df43f28fd10f660aa42d386388c8f014c11c863d15b2005c10d837d1fc21eba31ec01d145118de39f87410c12014c0f68a6f03ee1cf439d86330c5608842f786ab0c6e093a31ccbfb0bee2fc231bc0530472086c3d787a31fd6023a127c24f178d18d67e882188c1f115c1d345df95360f722d3c05304721d0439e821b043e08843f190290c65167e1588ffd17f512663a9821e8873067405d408f811e2e6a1edc01d148d0ac630987410e7a0ac21b3c7b9043d0d8615181f285530aa460b43158442086a127c5f7177d023e2fb8ba080a7014c309808e8253217c36c405380a61844047c08f063604a2029cb6700a62d6a0b1c04901f501be84b87da80a71b241ad835305be0f6c04781290e821cfc39e873b0bbe175c2fb806f049e1d6c84f86a90ace0a34266816317562fb484186cb00a618d451e424f80de2ecc16980530e8218d4512406f94de1b2409485df0bae01bc3ad856700a618e2037c73b06c20d6c5d9806f17420b4c60c828304f22932037c73f011e1cf433d812906c20d4c0fa806f05460c542f285df1066167c22f84c282c7023c094909f0e761cfc35484cd051a1d6c3a0873d02c6300c5d782d311ea240c137863d04421f1c3198fe5206d058e29d90831762122c40687b307c218f451a412b851a133485a40978a76122a047c24f011e014e320863700a5023e0948537025207d4146808f049e1d0439e85ef0c5a088404b812b17861d0439f860714de0f245d38b8f150a2b7a095c6530ca22f2c38c8bc6812f04a40f881f5011e1d0439e85ef0c5a18ac39f873b0bbe175c1b0835b06a6058c520836708722f0c329865500de0a8c20e8095012e211416f8567025510e632f8663126a28721b3c73f0e7629040b18651126a0d9c5e143db8a6e04a21b3c6631439023e047873d0e8217bc158c62b083a0ac431642a98bee3072047c12906e61cf43a085ef0c5617a42ef842d0c5a023c119822107fa175c154836708ae0eac35281f486cf195c3a0873f1fda10bc1b383a9075a07c40fb8b53079210c481a837d0fca1fac3d987ab07b6075c3f18ba288630dcc00e80a2855304a41b9873d0e8217bc31585e90bbe10b4316808f012a0214218836d001e0aa41ad83530cba10e407e82dd0b4d10e61b08353054607d2218c36d001e17a42eb835302da126407f81b70756033c22b42a986e60aa418ac36106b61f32154c73d0e8217bc3168373062a424a127c73d0e8217bc315862d049e2fc44998bbf083a2c5400d8a2303e22ec411083fd0e7e1cf41548c130ca6195460b8c030862129c341827103ba26945cd443187021fac3f387c9200e09bc3f18488855308844d38a6f1735093e51183d702521d0439f85df0bae093c342875b0cae19446018c170ace2ec4609853b08720aa430783230c8e1b342189001155e169423688770e45191e19186850e821cf45318ab10d4a11b455486470b4a20dc43987228c1f1cfc39d8163156a198c3308469a01209aa154c129049e1d6c6018657182e14ec2ef83d70bae159c3a0873d0bde18b4315873b0bd20aa4477860f08d10aa6094873d0e8217bc315862d07ae093c3ad8c030cae305c29d86951762194460985df0bae159c1fe873f0d9a10c413788eb0f8e40847f282a9085e0f6a34ac5df0eb6175c32b85670e7a17a44768a630c1f425404786a5169e10b221cc73f0e7a1cec51d8a37147210c6366900c849f0f5c3a0873d0bde18b431581290e7e1cec2f485d7182a183c22b8b31204207d41d58797020a049c0978695049e233434388ce849f1cf43a085ef0c5618b42f483d70bae183c22b8b31204204a40fa83ab0f2e0414093812f0d2a2b0c39f873b0e621bf421884390166225c45d88c1117a22fc19182b30a2e093a37ec73d0e8217bc315862d0bd20f5c2eb860f08ae2cc4810812903ea0eac3cb8105024e04bc34a8c150e7e1cec473868711d1093e1278647106e210442188730df91a56561822107fa1d0439f873d0e761cc441387a1015a224c34a8323049a02a415989e313ce11b432488430fc20bbc81a47a195861d0439f873d0e621e842188439112a02ac1598517136e26ec12a86491082432c40181410b0a036c4a0809716291e863a0873f0e7a1cec3988a33145a28c4517846d04aa192441b8841108621cc4da82b30a2e16ac19286fd8fc2200c37e87208f2f0d841a982a28c1f0aa40f8820d025207d43a0873d0bde18b4315836d06c20d4c84a860f0f2e018c04a80cf0ff6003a3cbc12907ae1d0439e85ef0c5617a42ef8a750859183e09487410e7e0d9e1d18606855304a43a0873d0bde18b431583a7075607d40f882a900aa4252154c5d706a6034c06a8069025e06da094d0c506ce2fc439f87410c12181c2f485d708a21cf42ef836506b60d4c5378b9b0552219c5988129162a2a3411b822701a618b403486110fa21e842b682e3141504a61b390c50552219c59888cb14de17a42eb84510852009c094839285530d9c5378b9b11962a4c8628bf10e7e1d0430481f70bd2175c228873d06ca0d6c30782370852009c31583930bde04a407c86110551183e3a0873d0c66)) (q (ReplayFast.packedGroup 6 0x22cc0e5889b020e04ec00282e31582072445381bd02d6236c2bf874916ce3f4417981d10312144c1a48317042d06a62d583250351060e0e681c71166072c44d810703050b8e0e681c71166072c44d813311ba042c59b40e195ee007c56780e1008200f41ac835f004a0d8c1a88913166a2d1c008800083070d641af836306a2244c000c1cd0392000457587a307fa2d6c0eb40e195ee2cd400f8acf000a00440e381c9039623f448480e102aa24b4171857f03050b8e5a381c7039624a41bf816b0fd604cc3aa802f166d060e57b8b35168e03840a881cb038e24240e488fd02aa054c48e8183125a009419f82e30dc22cf4497886f0a261fca171c1cb039223f40e3890901c205440a9891d06b20d44171433f86be0d642f081cb0cbe12b41458b55122e157c3338715125d060e0e5892d038e24240e488fd0bb217842b686c90dca1b84498892f0b560c943f9878f10e61c842fb871e81c3072c0e488fd166a00140018011038e2cec0b981830afe03820c1c1cb038e24245a3892906fe05ac7f0813312562cdc088800081c3071c0e4800500062bdc59d817301c2158c012835f06b217840e581830cbe0a2c38a89170cce24ba0c1c1cb039223f40c187950eba1e4c40b878f218203842418b3b038e24240028003002212bc2e185c9171e06a419f80e6971f071c0e481730ac22d4429781cb1212029c0558ff081c3000c00281c9038e2cec0b88173039623f459a8b470bce17642f08b55098624a42bf84ad0306144c4378b3d01c2159a59ec6c90dc224bc17d870281c3072c0e488fd166a2bdc2f385e1098624a42bf8183204e2d545a384a9000600140e38b3b02e20b1c0b9852f12122b0400f8acf037a15945b28b3d015203841b385ab0fb52cf60e381c9000a000c59d81730aca05c40e589090bb207341a88b1901a22e3c3968b3c971f072c0e3890906a21e3c86081a90b5624c43728a0296cf00043d181cd03922bac0ed83fd16b7088404f4b53839a072c0fb804100c22b2259ec325126105ae2f385e102d52cd60138af69663082451d8060946711d45194b2b857a0ad40f94b158bde0c1418486309623009411981ea961314fc2454adf80d206b440280fd15b305c42c68198916f0f241d3466f8c120afc3378284913b22dc084889c958700d421b8ab5a1161d22558c25904ba1822547c25508da1922282c2b30a2e050454780e88a0314142e98500955f0ffc20087dc95570acc35a4aa98a7e1222552c5230a360ea254dc56f0ada16bc27483aa952717442ee8456951b08c411682e6950b121c539d00f06fd29be0318247019e0cc40fa4a6380d6112c1fb4a4d8c2a411a523c29d03e9290626a8486947b08040108fcf03d20ac4029c1f3065e0ad40294a3b857207ca51bca37147328e421d843d1e7d28e67a684371e8507860f081f0946f36ac6d284351b4d28d610182bb03e528ce12d80c501ed28c62d886e50e5526de1d383ab0b5a26da517c5b9214d28b629d8ab89453165c0cc4a2583d60af40f34a1d804208045084a138b1e0da2508c1e7060a07a2501c5bb0e5927fe2dd872e93cf0b0409849e38a7626c24ecc55f161926ee10681f0936f14743bb49b588760f824d8c3e1205e122a4cfc5890859264620983bb06d104be198812f0b7206ea4c3c3310b7a115422b81bb08e204bc1d44977840618324a0c1cd0396008410080589267403c24448ff85be05c22cac5950e2923ce2dc81b491e3146c477c5b506d123b62af83f891d7018c076801f0d16026c474c30b02cd239e5b4869d208123963518b68919b03fc27886590941061e2c29097204e1c1416b81869197105485b48c18a5a0b140a748bf84ca03ea45ec52d029522ee00f8198915b13e41d5489791ca04fa44ac3cd0c19224e2148b3c911316242c784a284c3028404d826101f121de019876b0efa02ec50d811a90cf082c14d81f280a7014c588484b80a629ca414c0531555152602985488db7014c36d477780a61dda332c0530cc9209e02990628bdb014c82b436980a617b2173c05306d10b9616982d71bdd0a26172834b05cd0a1e1448355050d1cc639889f2903f05544c347fb8f46075a3f1ca0309111f46256884a8f9b252c08488fe8f73263c4ef815314d91e86080856302e51e5e49f89b102ae26b23adc0ed00b51d4e11c88ac85530f8421782a907551d0600f816c8e7f0b5c10f473d8a5e2be239dc06911e51cc65408153133d1c8e16988f48dfb13bc25246958a820b5c80c468b803e23c2344c7a303b1191e29e848886fb00741be4639895a0dfa31bcff504d517a67f383de88c714fc23145e58472035a2ebc06b01ad169e38c883a8b3f01b42b083f88a6f2a9405d4503939e2714086890686cb1b2c4ec408b811603ea1adc067082e0fda1a9c6850e3d0ac6010808e85531334245424f803a0e020cad01707b9023e10081e680a7014c1d6908e80a71d0439e836506b6023c029862d0c5610a40ca40538e7e1cec2f78741011e1824029853703da1aac127859f0bf617dc5ed424f8e7e1cec2f78741011e182402983650a6e0d4c0f686ab049e0ac42f485d708a2092430383cf05521a2460a85f917c50aa639f873b0d5617a42f285d70a0613ec07f896b142e20a2127c73f0e7617bc3a0808f0c12014c29b81ed0d5618443458be8811f232c31b83fd0e7e) (ReplayFast.packedGroup 6 0xd220eec1cd11ae0754505825105e629f403981cb124a0724536809f03ba267430085ff16a627ea0eec1cd11ae119c0ea8a0b00e6094432f85e706be0d642f086630cc2292c53b828b0996073c1b9840a83ab197c0e688d706be0d640ee873103aa094c12a89fb14fa18044ce866314c2292a0eac1dd0e6216140e688d7038e27442ec85eb05e629f43138a6d08ce01d417d875d1002039c20480a50156075217dc1cd11ae077439882f314fa189c536817f0f2a12c2179c5850e6a05fc0e688d7039624940e389d117c606f40e485c908da26745e389551082210c41e84910fc2400415389fb12e618143508a6b08c214542d5881c83bb05fc0e688d70c4a18a453e8a6d00ea160c0ee8795031107760e688d708da09542ec85eb0eba200441e83ed08121924052843b03ab0f5c22b8a7082ff2f8c0e688d7039624941a182f702fe0bcc17d8a0b14962a043128a7d03ba01040ea89fb0cbe24d20eec1cd11ae11b40758491215d0756505861f1496073446b81cb124a2234020803f007a27ec3a881dd0f5207542fa8671173901be383846700dd136612a846d09b120560e481cd115626045f1825104aa257c31288de8fff188c4eb47cb88da20bc4aa478788ce01d43ed87ff081103960e381c917c6268c3e584af02aa2fb423085a10e660734458857911f6197c0de86730cea273407289bc895f2f8c3e588fb1346197c0e681c7037a0724452894317da168c230873310da19cc33a897f12da15cc072c51105562d942a0853f16a212bc3098c131032205457b87870fb603940a1486d838e07244a183250b46073445288fb0396207c4eb85770dfe21944368873107a1c7c3428955130618042ff8fed12ad1f2e4d18be3038e07245f684610da22d9213dc1c703922f8c4d18bed08c2253418b890d0cbe06f41658baf05aa19d44b882ab20be1f2c13d48df838e07244cd815313dd1cae0e381c917c617641a8872b08c224340e681cb0c0217fc030900914ae010402288dea013071c0e4895902a626aa7fec6bb1ff9400602082af01d605fc3f04ffd839a235c0e589250c0217fc4fd8fed80c2010452bcaf315e21c64576499d97c6267453f473197c6071c0e48730938b0c6438f499d838e07244ce497397c6071c0e48a57138a05544b94fe7838e072c00281329fc3019c1fc4c1d8c221bcc37a8c1b8c22166260cc0331fe1305e0e681c70016034260ac6131827019c20e83f8980701cc4bd4bfb86de17d25f8c1cd03960f3c02d4bed8bb20d443964be98d7618222efc43b0482177a5f1c1c7039205d459d49f58e5a0d961b286cf0d9a27d21b2c36513a12f6e0e481c7039623dc286851712961a7c4a84bd38f0e050a5e5c46d08d6274c2ff89c8834b069423682550fbe0d240c0849121960fb40ce813e834b09540d245c984aa145c15982fb179606960d281a10b912f2e17d858508da095428b82b30fbe067c12f4bc7838e27440e48325063a11843508a56977f432c28a8bbe9787071c157860513552a3e2f3835f038e21e4438871f0d0a1b1c32f867317851a7e2ec83510d3e1cba38ec6a108c10cfe157833e8e07071c0e481530d4211840e688b908da0bb42f381bd0ec22da45d889f3011a197c60d870310da21bc41e88030e3a2a3a350c5d906a21a843974bc38e0627ca5dfc04302850cfe0208253067e050a5dec6870e3d2ece33b899493e3071c0e489d502aa261240fc1c70392207a47dc1c70392072c47d8155120d26764ce815313e12ec60a9858513e524360e381c9039624340a9890094f704241538a7b03552ebe0e381c90da21b3439849d7838e0724365881f903e275a5d5c417004e0d6c1fc8a63104e0e3a5d3c2d50a82213c38c87d6974708340f9805f0c1a0ae445e4ba1954a0da25cdc3a707560eb42668a84972b38342568e0283af089c0eb407d8382071403e4b8f897a12fc1b44b67882a0fe25adc3a908e20eaa59ec30505012cd61868ac184ae08da518c6570c221bd229bc537043d289e1fc846f07f5268e30886530e121bca498c371212124be016843b1fe124b6002800320f924ae2df872a9253009c513491d882e0fd248bc3bb20b523c6237865b1112196c58688f10945242627683aa87230dac1c848fd803e3f52470c48920461b5a46ec8cb0b5e0fe246dc3bd0c152346101860a9167001404d48a7839a0724012809a91370d8c1a88248912f0d641a882de902f135c800479b838e072c07e878f854204c2390c1cd038e0342372c1cd038e0cf622580d086772cbc2b08b1e85c72edc2fc8bbc83f30d7c1ac836306a22c3c2b08afe83a3268c1364001875e00020c2c1010f4223fa0c1c1c7039603fc0c2416b8d7619f209dcbd50bf23002070c1f70c1900060e681c701c222cc0e5889b0392229c57b801f004a2cd4002800300220d7c1ac836306a22b3c5608b4712260b8c0c1816b0276236c59b857f0a2204c40e8833d0002069c59d85ab02e20cec4704001839a071c45981cb1136072445381bd06a2054c468833b11c216ac0d5802d00022d9c15781f905e6172609f833f8f061f6219ec79b0f3a409c3c18189068204fa19dc6a71461074619d833d112e06220c1c1cd038e22cc0e488a702e6237c0aa8b3a82770d7c57b835906a20d8c0128913003e2b3c00880e1166a2d1c0c181f703e208e40fc81cd038e)))) (q (q (q (ReplayFast.packedGroup 6 0xd442308a310b5606ac53d8105055506960e581c9012224044ac898b0c0a2674159851706b2178438a865f0d7105fe07381a5039202444c081c7129a0c5c0e688ab0bce0d7c0de80e9092205fc167899d0d8e07743b089a312e22b1c1748348859f07240e68091115606940e3894d039624041af83510a0a041408482ab854625d20bfc1c9039a024445581a501d21dc443984911302071c4a68317039624045f1868502fe26742828109021606844ba89970e3e1a9c230417f81ce07240488981038e253418b887f037a0774155834905d60ba44af89710c3e05fc34c85f485570724048887f17c6071c39983ed158d07760e581c90122240415382ab12ea25c4350817e81cf06940e4809113022f8c0e3894d062e0734455873103ba17042c0857d0f7226540c080e708c20234167833f01d21dc4176887306a50cfe0e581c9120207344558043007e00f44c58aeb05e70e0c5e442ed8302072404889810e620bbc39a81c7129a0c5c0e589010bce0d7c0de87730922425c1a487010566197c363899c859f039c04681c703922f8c0ee818101221cc42be89950b021ee44a681cd1156179c2ec85eb0bc202940ce80ab16e2264c22c84570306105426140e78392024443f85d906a2039c4c989ff0e5a195c60e40e78392024439881dd0afa26540e38be30b021ee42e0898105de1cd40d2894d062e072c48081cd115606f40558a7b12ea1a844ce82b30e861d7440380e901ce00ec0218071131624dc49c83d7072a11020eec73103ba060636485d906a2071c0e48be30e6202440c0898083bb0724048898105de1cd40d281c7129a0c5c0e5890117c6179c1af81bd0e0a2194437887110e61f8415382b3055625d44ce89710d4211842d5871f10061a142888bb30d8d06960e480911302071c4a68317039624040e688ab17c606f42e685c708ce11b43dc88df0c4e188c3988961034a1c1443887e1055e0acc4ac81d58c0226720d2cbe30bb2071c0e483510d920606366813f8e5a1182048cbe3012206040d282cf027d06960e681c717c602440a988b903921ce439a88df13e6188c31289df013e01d455f4181839a071c5f1809102a622e42ec81c906a2094412a879711be186c31281810e5a1cbc0c3c6570de506060e681c717c602440a988b904aa237c0e482510f2e189c4ef80750c4a2ec4398890d06ca1d7c437851321a904fe0e38be30122054c176890d037a07241ac85e1027e170c2e2850d0a22145c28a89ed13d626744ed869f178611843f08a8f0d922ebc3398714827f071c5f1809102a624340e4813f054e0acc15589c7133a270c350846102fe1cc45d8808d175e1d7c437886510e606042d289ed0d461cac38188de830307340e38be30122054c45c81bd100611b438f88df0d0a1caa0bfc5e706b217843b0867514621c5209fc1cd038e2f8c048815311720bb448681bd03921d0c82f8349107a2efc09f833f02fe06043ef8bb10b061ee431184d911bd06065f1809102a6071c4d589db0302192430188de830302940e38be30122054c44185d9039217ac1a8843f13c2115c22c8613074627b42d284610e5a1cbc32b8c1b0de505fe0de809105da417c09f87e110e21d0c3ae81cd038e2f8c0a988b90bb207241a8818101ce170403980750f2e1ee431487310e0a1b244fa413f839a071c5f1809102a622e417681c908ce11b43dc88df0c46189c398879700e6061a048cbe3039a071c0de81c90396274449288d702fe04fc04881d5133a1cdc28b82f313462fb42308325034a077453e41818e861f7c3ae818101cd0bce0e5892503aa267428b8737012205fc0e688d7038e27444468be3037a07241ac85e105e629f42e481a515020c9438a83ed98361182179c1c713a222345f185d903920d44179832508c20d1e396872f05f7195c82042f3839624940ea899d0a2e024409f817f039a235c0de81dd8e6e20ac35c8a8110ae18943f0825114150756048813f02fe073446b81cb124a2f8c0de8bc703aa2b1426c8a7d0c0217fc4fd806100822bba0eacbe3178e024409f817f039a235c0e58925038e27440de81c913462fb4230873303aa29f412a81a50fc21714288887114ee1c1c3398a8083ab071c0e48be313462fb47fe8460812304fc0bf81cd11ae072c49281c713a22f8c0de81c9068e0a9c15982ab12e6267452586a108c216ac0ea86750cee1cc453b85850a221c1c048886f00e601d44018a0b0f7211b43138a7c83ab072c49282b3133a0a9c4b982af13f60d1444685e706b2178430088e714fa1c541798730827f072c492888d0bce0d642f0865f03ba2a0438a813f054e0acc4b988e7133904fe0e688d703aa282c128817f039624945f181bd027e172c2e28517092626742898bc7069104fe1ac85e10cbe077454087150c22073446b81d51416072c492888d17c6179c0e381c90f0a29ac09f85830afe1ee453b8383098208ae32d85f4827f073446b81cb124a0754505878514d601cc128817f038e27445f181bd092642fc3c9851300821e0c4fd813f0c0a067c4ce87370691077617d899d0cc229dc3318a4b0396249415981dd039a235c0ea8a0b00e6094432f817f0bce0d7c1ac85e10516132c0e78383045629ac5df87ba85f7073446b81d5141609441798a7d0e6a05fc0e5892517c606f45e386010bfe27ec53582af177e) (ReplayFast.packedGroup 6 0x200c3f0846708da25ec4c186270c46258209fc51701d71a1c55540e9839207344528be3012223ec037804312f201044ab82550c06260a037c1c703922f8c07289a317da118404889430b460734452865f014e23ec15985170e6e06f407480eb130604fc1a1825112b6189c312897b00de207a09fc1c9037a23ec0e688a5038e250c2d180eb13060c940c0846702fe1ffc4bd40eb84aa11b40c040e997c603944d180910a662d92072c1c901222f8c072815511f60d642f0813f0aee15d42b98531103e25ec4bf87150c3a05045f1809101ca05540e481cd114a03ac4c180e9014a02a444d8962828307244bd887d039a2294021803f007a25e457585f50706196c5dd40e9839a0724452846d04aa03a424890b0827f07340e4809117c603940aa88a501d6260c2d180a711f6145c39b81bd0f9503ae0e4809117c603940aa85a3014e23ec28b87370bb2071c0de835103aa05044ab81fb0b9e200c3bd886f0346256c075897b0c46093409f881e834707540e4835f06b2189440f882314c225b2075c1cd03922294128807701d6010c0d1424d83aa0724313862312c21c1440f41fb81222f8c0728155039205044ab81cd114a11ac0d1c60312f105065f1809102aa07540e681c9114a168c05388fb0566145c39b85d9038e06f41a881a308ce25ec311881f028204fe36486cb027d05060aa81c9039a22940de88fb0b4607540d1846712f6188c40f862712c20104129817f0e0a067c4358783028107560e485770aea207c311897a8347010412981818346173c3bd80e882ff07340e488a5037a171c233897b0c4e188c4b0881f0fc221c438240e5814e2f8c04888fb0566179c0e681c703921784458894301ca26a402081d508c206040bf846708da272c4e986270c461e5c04682f700e62c5c3778429099627320eac1c701ca26a40e688b1014e02445f185d906a20754233846d1396274c397872d0c32188c0c341d591f6071c0e688b1008207244a1857911020acc28b8737037a0d642f08bd310e2173c29c875f103e306c38a40e58122071c0e489430af2073445880a717c623ec15985170e6e06f407284610b42050c07389c883032f8c04881c7039211840bf85a1128615e405388fb0a2e1cdc2f385d906be06f41ac85e106a2072c401886f0ebe207c38a861114621bd432d825f020a0a8c27f850282ff0d642f086c90e2a275a073c1c7039a22c40de860301cd050e021846b027b2f4c2e740e5838e220407240e78f96274a072c5d906a20d1a053c09117c607340e381bd0392072c05381550af2055c458890713aa0394302860113922f2c4e985150e7225544208bbf10060a9c2d0871d12e503960488be3014e05540e3815713aa07244d480e713462fb4072846113ae2d92073cbe30122029c0ab81cb038e055448381cd1162010412989d51102179c1af81c90d8e2f2c07380eb00e601d43cb89cb0c5218842fa881f0d321a7434d865706ca140c09b8b7081cf071c0e688b10bce2f2c0e589070082094c2f0877509221e0c3f788410f22192c4e689d30bfe272428a8a64814f02445f181cd03920604257817f014e039c47d88a5027a050c236846b130617fc4bc4143839a072445289570082094c0a180e8827b07340e488a512ae010415781c7128602940ce80ab12fa07544c189551082432c09e41d58bb207342f581cb0bfe018422c8ad3034b13e41d44143839a072445289570082094c0e389430b46179c0de85e103961dd4248877b0fde210432589830bfe01844bc8abd0a2a0edc2e783730ae6132c4bf40e7812205fc3428be3039a071c0e481cb02b2228447b81a5127a0abc129804101ce253c2ff8061128a2bb40a187ad03f5050e0e481cd038e228423581cb11ee14542ec85eb09221f4c07483b5014a0e5421e84591291039e0e381cb03922f8c048815911ee0734450804112aa20dc420887301ce2f6c23086d11389039e86582af0285029e5f180910302039c30281d5039a071c0de81c911f622944a1898312f2168c39c825508da255428a8043108212443e9880301d203ac1db85750ae6029c0eec01b14b507560488be3039a071c0de81c90396056445088f7129e251439c825508da255428a8043108220f424887d301d203ac1da83b7006a006c3aa87eb034a20742ba8b6e834b02445f181c7039216842ce84610d3e252a0c0c1c7039227c40ac895082ff02442f3835f095e1b1a073c1c901ce18044c240e781222f8c0e381c902b218044a8409197c607340e48091130222ac073825304aa256446f81d50122039c5f181c913020734455825511be05fc1298959049a25a41a281c7129a072c48085170302050408481ed12e9060604880e7102a1cc40e481cd115609444af8be31302095446f8627131e16041a18781212e060438241a3833a068c861814082ff07240e688ab04a625640e589010086180c4c540e7838e072404880e7014a25340e688ab0152226c4b440e781ce0724048898117c6071c4a68317039624040de83590bc205fc36482cb0e2a197c5f684610e6609ec4ce8517056640943ec417f839202444c08be30592072c0e480911202039c0e688ab02fe01044ac8043131618144ce82b30e6e26040e3894d062e21fc0de83490fb21e7c41681a50c2216640e480911302071c4a68317039624045f1835f037a)) (q (ReplayFast.packedGroup 6 0x22f2477cdf501fa3782476c53d2062191e256864691d317e471f48e7803a006c68d48e58bf23eba46fc5f91d650e66256839891bb220468b48d7803633ba45fc019044e3f6245ecde301fa37da45cc5f91a9922ae2de81b6914b17e46f248838bf23ce2440c0191c0521fe2568e1c90fb12b45204399873e0e64542487b94b61d541fe88131ff60fe2439c22710e3086c436c98903ad21ae13c84d8872f12b41cb48658ed602da42bc15f0f1a1f1a42ac031006e31b2421c03510831d4426c483d8bf237e241bc01d1c1920be2fc8f52905715941fd40f381e611623e5c0310f9520a63a9821e904726647f5481f8f6e087225ac4b50939106e002800908363f842c680a0903300d43a848159da20b4479e480f8bf23a123e0ca870f81201e6ed80fd1bdd2006168821c8fff08343dc47f385a21fbe10687e783e641840f847e39bb203f46f647e19bce03f46fd47d381fa37e23e5c03718c5145625685148f77016c02c83ad03ee18f23dcc2a103e51eb62fc8e9e8f3f083483c47978bf2393a3c9c7c910c51e46409848889232a2c2484787806e135423544c9875e12b4264837e8f0303b400287808f0b14f416447838a7a3fc23c0c255027f04fc02e477b8ba21774228414b829601623bac031006e31a23b9c5f91c8d1dc62fc8f7a8ec317e47df475f9c6a1d762fb8e388eb700546274743895a38da39cc5f91c511cc62fc8f808e5712b4174471d866a06da38ace050e0f17e47054703a0061f920a5c147029614ac02e47018a36130a37ec42b06d11bd62d790ac8ddf3fdc3df87c30f463f440ec8989043d1ba63f48fe513720df2372cfdf06fd1b8627783a88da3019c18f836908860fda366c0f308ad1b2e1fd83f70b5a16242b546b988920c7a353c099147e0282351c0050792017a350c1c9039a026234fc7c71fed1a7628d84ca8d3300dc3a8428b96560a2a346c7e303b11a1e7ff84868cef2444050411585a21f243aa811504dd19c63bc86ec8cc317e46c64361869e0d7410383608c97007c10680f307a20172208c3370d550c9e19382e6863f104418f42b783ea0adc0f84649841a07ca31dc8e9013918de1778d688b9b0c9c2e643c7878e0ea2314c6e106061c5230fc3fb144e23ba2e7c29913ce07ca2e6c32903e9172e2e885d30995172610481f2821729244de810b1229171e15c814a8b8b026c185809c8b8712842e184a48a6714cc6b645c38b0e132a2e0c4df078a0ea22d0c7eb07011666168821e83df0a340f74585844202722bfc1d90c6e1e9a2bec3370e5915e60b8856c8aef08d411782e68ae308e431d456f8e2e1aaa29cc7ab0f92131a299c2791ac5145e13c84c68a2b24cc1bf45058a7a0b4480545038a7a0f7a26cc7a90f8e131e26381d889931f9c8038a40872f1fa44088396898f07dc83c826a898317e46b544b1841a017a257c8130fd60e5e243839706fd124e1e284e5075112463d481d888db161c2c783f888d71d544098830888314f41f0440b8d1a19aa204c0ff1abd0fb62af81d511e20fea1dbc27903b20d963d187bf1fed0d4e1e483a8869314f47f943478ffa0f7a1a2c4c90bb6131a1a1c2d116fe3fda19fc4cd051a1acc356433d87fa093a18fc41b06d10c662b5803c862f09e4179c2d50a7e402a177c4ad1ad90b3e29782ce85db0fdc175c9b707f50ba601b84d515410b3e1fe83f8859705f411080a08593203c24442b3838a1e1a157c733063d0aae0328828854f019c5d5427b8772264209ec46f027903ae32a80ea80830bfc02041d78032075a12fc41511b9095600f875a84a7184c5b3425180d60cf2126c0ff0df907ee033891c83ab185447641a38b0a1fca0c3c06b0dc9060619c892a82ff250451e41578a3e23920a1c481117d050616288bc80af14ac02b413f8582052a09ec471071d03ae25d84a101d3001482d40e78ae217442b740e5854207d2053c58b0e290246012823303cd01be1ae83570501010e2d8872c80831ba416f403fa0821c5201ec5d9038e07241a88be3007e118401e872d0e5e18440c3403d838e07245f1803f08c2024401e815902ae21ec60d8bec807f029c5f18091007a055c0e381cb0392056447b82b30a2e07344508737037a1b442d08319007e254c2bb82ef0e0a21bc43888030fc2119c2368251128e253c3138796807f00f418c8091014e2f8c0ab81c7039607240ac88f7056607344508737037a00fc2ba89470c4618a44a7879705d6136201fcbe3012200f40ab8159007e0c642d086d1014e071c0e581c911ee145c39b81bd0eca21cc5de403f839207340e388a108ce11b44a38623129d00f6053873701222f8c0e681c7037a072447d8517056603944d1803d02aa15e44588bed08c216840a18091038e07245f180e5134600f40aa8bed08c216840e688b10af2197c05388fb0a2e1cdc0de803f08ce200c42a80ea807f02445f1803d02aa071c0e480e513462fb423085a1039a22c42bc80a711f60acc28b8737139600fc02086270f2e0bdc03990be8083071c0e688b1037a274c236813c807f071c4e481cd1162145c39b804101ce26a201ec0e513462f8c04888fb039a0724452806f008600fc01e897901d215d42b9853312f62bac179897e81d302445f181c70392250c0e688a511f603944d18bed08c20c942d1865f014e0acc28b8737037a03a409f885510ae) (ReplayFast.packedGroup 6 0x312a022c1250a26049408281030c2629cc0d181cf005e00ec2f783731c8a1d443aa8b870f521fac1fe840319fe24cc43380a102922ebc72b8345095a09e448c837f008a076206cc0d9044241aa289c2d313dd09d625686e4814300140048b3d01420a020d1c125034609d43098e070a26382a322c2d3170109d613a81248a270b4c18e42758c2609d400282d313d60c7629d8bb51fa21ecc42e8bda8633191436c4275800a2d6402941a3834629cc70841a3800a2ed47e889e0824b04940d1801d1202005c5e989f118d1068e092801b003a005c0068c1b0bea195c328868506321b3c25681a317a61a920d1c2d50a7e0bcc554904d04ea203440987890f920574137831d052e1f3c28981a311c11b3e0028e0d04023162352c0051c2208046384319800a1f8c1008a3c829b14ec1699018824b2f4c3678319001a29cc74e81250bea143c74d8279029a0b547fb87c70f7e1f0c7fa87a310ba076c0ec822103ee1f8474989611af61d340168c6903e61a941a947e18a821ba436b83fd0dee18c20a6c6cf1179049674e86131d260b4c47888bd01ce0a242a087e703ee24cc433820d029a249409283b71d35049632f86bb024a29fa367cbd3127a1b3a26ec81b09b90c5e25683168d9f003460d85f50ca2195c18c8bd311de37ac3f084ad04f2251429c87c7108e204c13690330d9e1222477cdeb11de1f8429d84ad04f223dc2444c1b97a624f460d4c1d8d7624d260dcbd30c2618443e985ef11de37ac16987e7182613341d583a90c0a24da609c53b091620ec40687b30c7e0f82539c00d05f525ce4b98a729813164c26145158a7e14524e6c2d50a7e0bcc35d88e104e22732539c4ad14e6191a5edc21f0db219141f0431997a624f45ed42e186a217841ac82e106312fb641f8e0697c714ec4974bdb966e001402987e2957314ec2178ab897a703f40d246b598121ad25d9cbb31ea52f2e7a68bc78bee3d3a5e1c5f71ea52efe1508102977b41441bf4bb38bee3d5a5d8c933175f1aec50e867d0b22130a5d5c5f71b5921fe70d887f0ca22d4a5d1c53f05ae2c245cec11102bd2dc670f8b6f8bee386a5a9c5f71c3d2b165a98ac496cf17dc72c4b538bee2642563ce4d020237fa562ce4b020237f255fc44b0755265e4cb8e46951f2a3c07f8abd8bee3792555ce4b01fe37a2547c5f71c8d2996019819d14ca1d32365c0090d952a1e2fb8e52950317dc3e94a7d8bee38fa10cc239043129ee1388a1c94ef14fc538c2d512ab00cc0ce89550e9924de49b86a894db006c3a84a6b9bfa03f46f44a658efe046a531c5f71b3d298616b853f161220ec4068fd10c82087a52bc59304c114de120819d006614da4ebc01713ad292e7e882211001275e017800513ad24163db89049483014c44dc89b1f9d28fe2ee85d508ee15ac1fa4a3d988e03f4624468789ae1a1c5af420192820802518c651143927be01789ee90f317dc79045458a8a21e23e9c7d31bc9287635d867e8f0325ec0028009078e1e02365c6cb0755282e32886bb0d5127c610983c913e21a8a503c54107bd04b609681f293ff0c7c1b489fb8a9e0fd24fac5f71e4d09561a983c904a927ce1e48ba293e3050430649058f8e24124f7cbb50ea23f443e38828840328745038201056207cc0f48257065e2cac17349ed959e014a4f5cb5100a5279e0f48a110509014e7e7820303d2014c0f349e19f9e080c11c901e93bf17dc76149db82be043c13749358d5a1aa449a83aa93af2ed43a68fd11fea24124dec6eb065b0cb4397452188760f7212ac52104a9156630a8558915b00b43aa41a5834a03944de88ad0b7a429a4e9c6f713a508ae30a822a93a709c434049cd8dee19f24e5c43b130127266ef80ff1c65271e64f89c58bee326a4e1cdad0bee36aa4dec8ad034a033407249b98bee39f24dbc337140520fe168853d13d213341d5842f107e427480c49ab853217224d4c2d1105126762fb8e54933700b4630499781fe37920d2c2a109f2265c0d24999858e09ba4cbc1f300af015c09b49958bee316a4b8c4a706fd23ee0ce82d10a6d1bf647d8eb08847108c37e4871844e100c37487a90f6e21c23c0c0ed0f02026c1e189708ddf09e400e86ee93271eac3e485168d1307dc34446ef85a21bba4c8ce47020237e24c7c4ed06a5262e2fb8faa930b17dc7254983820238ca4c0c2410ed925fe120821e92fb113c223836892f713cc22783aa92f310ec7cb45218a421e024bac565182925ce1d68a188b7316e4068485790ae09ba4b8c18d06d11c0e38183808143062c050496d8aca0fe24b4c4ad12a10ace2c182b292c700bc61a496180120baa2acc6b90ab21534368495f8066256e120903a8f7b00cc57547958f7a1e524acc055074d255e0af811304dd25563c5815e8d730fec35c83f8859f0b3c1c04953820a24f2175c18705d525463aa894f90261fac372494b8bee3ada4a2c0090fd220444a1c24f059f0b3c244493d82a2040a3fdc80903ee1fea49cc0330ea924de35689358666280a499c3c509c60ea21e3c4e3078d0bae531844b05d524ae73980fd1d751f4626a87d090630ff4345439b90620e6c1f047c18f8209ba48ec2d110021f163e28ff692230b4c10f490d9c7a03fc6f049079bea040471e49019bb203fc70448fb8202382247bc81109b122f647888bd01fe375a478c1510202))) (q (q (ReplayFast.packedGroup 6 0x393c100805309922bb24c9c1f70c151f4e2fc87d290fb21f44c988128d2f17ec4ce431d82520c747028e1505a604a48328e14863b04a418b86971c2a0b4c4e686131c6a38c418e8ba38fce0834628469782521a5c70a49cd9be603f46ef46978ebe04a4006850f1c6e12b44c986971026122429d8e308e2f14bc60a4697895a264c38b43178d2e0c5c4a1c5f91ca51e562fc8f5e8e2f1fac409800912851a5e18b81291c750c5e18b8aab062e1a5c2fd871705aa27cc25690651c191c5e00685f91c163944092850e8d2f007418b839f91e220443a882f7873e2c22121c6130a1d067e00d8754831314fc408848909562c243c6815f02ba2e8c0ce819f022629b447a890304960bdc121879503111a4634b869112a609ba18bc1291c2a04a40028bb102520b5c29f8317139a38d471b8a610bee133471c865101ca0a8411c86b10e2e0d9a4e6c12905ae14fc5d38c1d18d227347484c6982520b5c00e853f174e31a412a87ef197131a616b8c1d139b19444e64c1d862e007429f81291d1e09543f3820d196d306e32886bb0cf52f6e32889d39fea217c4e9826c97632d2c0298e04975f3c545ee8052939b007429f89cd094e1aec50e867b04e21bdc29c88630dad274e4e986d6974f17dc74688178526205a5cdcf43158b17dc7a34ab7901a204c3c48b9d0ea92aae2fc8e1a951f14fc29e8f94943f14fc7ca49e58bf617dc71a49e19c7226762fc8e508253120c09449739a5217dc69549619c1e17dc77e4945844224661fe86308cef18443098f508c2f305420e82330cee2c42094c617123204a249ac26301f124962db87289233011448c48ef8c2623ba48cce1b1c2e184c4b08d63128a00cc309800d000a002449c874910261fac2fb8fd11c3e143c4f08e1d1c0212b44a146898ca2307230bc04516e22494539800d1c4214ec48c84a7095a387428786510d76287409289350cf609c470084cd0c2e122c5f486891011251600e80171c0204846264925800a007400b8e0104023132403c9e50e7d04a602281291c2e184c403487f8e320d9a403c00d0bea258440381511c362d0c43f89251c0225143db85f71c3e06945268e7f0dfa35da094c0451c360114403899d1c0200744b98e1d140a388416b8128933b01145a1892492a71e4c36c46cb883a18c2022c04512a62672022c6cb008a2b124cec6cb008a2a3c555477f86721cba0acc4d705261d3483f877f1fea046c0ac8b5e8f0317dc79846fd84821cfa365c6cb0dfa011450f89ef003a003455b85f50f0225844ce865317362a1c16985f716be35ac7fa80330e992e6e7288e591ade2e061698ac780662ae612084988f03003455b85f51572194c3c04ab993de26764ce8e4e956f184c30887818f020a4c26b85f7150338fc85a8e528f03394472187811cb129fe1698a6b806628f65bf8b5e943f383c2fb8e0a940b00344f849f3955227b640888f08d9727b402286cb0dfa01144f985f71c16007416888f10fce1d441068c57005a35ac309896093e7383c00e82d111e2184c3f3875112c235bc016820d18b527b602286cb13da17dc41f8e3e93e3184483349ef803a12b44c9894e93db390c41f8a6a937b1c244de89a293d71c2434049d788920eaa43bc19d10ed26a61698b5e8d472e9c50d85a6824327c41a9821302421a8a4abc569007924f60029098920f080c0f346fd808a00140298b590bee2d82365ca8114d5186e151906e8a6f19445d74125800a080c0f3861b17d101160928105127a01120d1c0171409011629b81a30c2625840068a4d008a04945638d690dfa0b4c019801d0ea226443db897e8a6f00340d1861312c229340228125000a0804483815105a2275c3658c3d198e10bc29b4907800a080400681a30c2625845268045024a2b1c6b48c5505a62ed47e8821f0482264247bc403170d1ba63e489da834723dc0d143b78ea223c20d1c045024a04140d1801d002e1bf44f88c54834701145398ac705a61f9c0fb81a31c92255c1db86fc834704940828103008a241c5398ac705a604943f381f7020a2d544ab86fd13522a2c3a886e918aa00cc2018d69034633e24d4c65106e61ea40ec82711761255e5aa8925800a014a480c53d156e140a47bc953024923c63e387b713511b9616a853f04ab00bc5da874d20fe1e247fa8956814329ec1364045824a0284499800d008a17d43288125020a040c478825511ee258449980331632240212ac255001a17d43288105000a1b9448c84ad13e6316248ccab9173523c64998125020a040c00680450bea194401788f711e1240600488ef074e0eac1fd83f709e61dda47bc0090eaa253c2568b5d11de0bb2478c00d008a17d43288125020a040c12a802f0fc21d54720837b895a253a12ac933001a17d43288657020a00245b28e57095a2e6c4778e45129e0dec3aa8403006600bc67f8d7104aa3172477c44308920da420c881b8a9e0fe23f1c40306f51f8629d85138eaa144a022c125008a028600e801701411e0616981288dcb314c367c3c906a6083430681f30d76055a352c28f0fbd144e83f87fd143d0116022812514e6184c28986a5020a0014169812913e6314a352c105000a27cc62e4513820a00144f98c56825314ec60984cd075610bc1f090190ff2190409443c78806089c2f441a392f60f1c21187808143041400289f313da) (ReplayFast.packedGroup 6 0x45443e87870142390c050811504aa0bc443e803709aa41fc29f82e98bf23f2212ac0a1022a1fcc43e803709aa1d54174907f0fda12b4297853f19a63f2c1d7861504aa2baa050c115062e19440504317862e04543c382e9095a239218bc11506de29343958243006e135483f853f1cad09561fe83a1085e0fca125c2d104da1f0c7e8880083432e2c06740a185d20b4434c84a70f8e02820acc47d0a3a0f5208ac105024a120c08a81590022006c00e801703420db4007851904960954033846a84ab308c56480528497324457880528343056400b801d002204540d0846902fe0c5a0d0cf1702fe32e20acc115020a120c0ac81a10496146412a850508d720fc2fb8cbe84ab120c082851909ae0a4c2318a6505e213442828c44849706840ac8115020a120c28c824b09a21414235883f1981092e26b829314ca14142358c40834305641b68115020a120c0d0824b0a3215c44f882548a3322dc1a983c9041a16d4306851f09fd092e0d08115020a05641b082f10496134428c8a771cb114666ea86e5188506860ac81150342056408a81050a3217f4017857102fe15bc6cf89ef1ba117f641f875506f63ed212ac2d1107e095429f8fb88ae320fc661456f916e0f2410681f10c9203141978b310545146608a810502b20d8412584d11ba2310c25687d889a3184c175424b916e08340f8864908962df20d0c939129e12b472a4159822a092c26b829308c614640ac802f09a215bc32981a113d232c20d0c105041a07c4324832f05462cac362867f094e06822b7c9e91f29146612584d70526118c28c82f102b200bc2b78cba85e30dbc178456f841a07c411c8bfe8a3313441254505805e0562268c7d308d712b40d042f18c2a419a125c1151c7106861688686822b041408a81a1049611ac00b883f0a7a0bc2235c24b0342195c08a853d020a11ac41f82f088d71aec01781a308d61e143e384cd094e1ab455d8a1c85e3195c24190410e12001c60d82f1094e0a342b781f3041a11a2125c1150496004400e8017107e1fcc234cae300a6321a125c115107e068408a824b08d2195c29e9041000e2ebc40e8646849714f41254469822a1fcc2828cb686ef07c40f982f384720a345ff42f1983605ac253827108d1092e16882548343045441f81a0847f27bc72b41a1822a14f4342857105e2005c11f82d50342092c52041a18a7a0b54256864711da238463482f3209a20241bb87350cc6118c60981bf0342042428c85fd155d0bc629e8a610d660bc425384d11c750bc61788785005e08fa530c53d095a191c3c2880d102600bc3c487c9150a08fa520c01700363c5469f8cb7042602422b8c1150a7a007428286b30ca229042538a1d04e21344168825504da32ec3e1820d0ae207c2520c53d091220761688ab713d1141625682790a091ace7d282d504aa32dc10681f3051a118c13787c70f1a2e743a844d185aa134208ac1150cae1acc3f8c36d20811f6601789508f270db417d46b3822a14c43598f0f02fe32c400b802f05a21d247e8906c8e4b001c02946b3822a14c408284830d663e44384856f094e306a2b7c6110add1ace00e82d1095a09e47fb83430f8e1efc01787e9104a32c41bf866b041a1aca19fc4ad04f219ac243833f04d51b561138902859f204c3f582ce8adf1aec32b8709183605ac138833d051a1aac35687250a3613f219ec01d04d626943e382210fd20cf431845318c2a0dbc823424b84960bc635d865105aa14fc55482f3101a204c138885d0f9205ac13786f7051a15bc36a424b894e1342100c9db033d06262568e40822b0454729811505aa14fc34289f3094e12b426882d50a7e304460781890f6e1f1c43085fd02d2087c136826f0db2092c1788323051e1f6208ac115094e12b410085311f2a2ff47db836d0ca21aec2878a1d1836219c5d38309053e0b9c10386a583e209745f4453186de090c72b4201822a12b4253853f05aa080472084d18ca2287460d82710dee09b4267c7930dad08062568a61099a080455f8353075610bc34484cf0022007400b8a41191d133e4c082d50a7e095462043b586de4322100c36f04861d0a08acaed099a31a408a8011003a005c11f83530402324a11fcf1902fe32ea08acc1d09a2133c5f38be505a2045440987eb09120e041bf853108ca20743f883b503461edc3e38801043e09bc13682f1049608fc3524c698a7e0b5455488130f9209bc089904c983b04544a742eb80d60baa576c9ed090d2a1616a89da82d719440b54a818e12412a30bc0050012185a4a2c945070126767c985f71f1d25b600e8a84825318544b64125825217e42fd81251ca120ae30a882a82530494094875e824b29cc092487d806e05623e9c5f71f3d1ace1d686b30c1908061008af300a504960928943025238ec092c125002e007409487d3000a38141008c508fa700142fc8e0b00a6080457646d3853e091c0fa41c3837e070c08b431d8bee3d0a18bc5f71e25049618e83170fa60c740928aaa872f1ccc39a86d2824b0e5c18e85f910fa1a5c7058125133921f618e8697063a17e41cb84d510fa1aec5d3828d0c262a025d3c5ef0afb07d435586ad0b6e15f21cbc31d15560e5c00685f5063a17e434b865113390e5e006831d0bf20b4c1cb869f8d2e143c7274397872e1a7a43ec5f910fa393a4cec0051c16)) (q (ReplayFast.packedGroup 6 0x259a57fc04106da2bec8208a7095f7196432b8a7095e7071c0e58bd309f204ca020c1cd038e072444d804115e60fac0348101019e03440b88173047210bc163852f2032071c0e4889b15e60fac0348041020205cc2978171058e0734067823917ee391443f8bee95e7010430dc65b06e24102020c89b012a0d7c1a8895700d2010430d4add80d205ca47fd01916a115e62fd8af089b717ec5b0416f89aa136c603404192ce071c0e483510af2255c0b88173008205ba44dc89b012917a61fe85e8887b10f45e788ff17b110f621b843d17dd259e1f5818514e125260e381c912ce02a44a44ad581fe15e2569c65b208129c62ec83590bc20d4416f85670079255e2ec83590bc20d444ab4185838e07241ac8351030915e62ec83590bc20d4407e8956812b0d641b18237012a15e4459c1cd039200244594579812a0d8c1ac8237039a07242bc809b001601941f58611109a17d247fc43508762ca2426c3eb0bb2178432d8569164515e6003836306b208dc0018579038e07241a8904111fe0faa2b6c0070be90fae2ec85e10ada18f204ac1f906c60d6411b8429012a07340e583eb15ba1a6e106805887d70fac0fc836306b208dc2148b8d002a07e411083fd06b20d8c11b842916d62ee401787550ea21ff43db8b9887d717641ac85e106c60d4411b8095083a1a6c1f5884d01fe255e16e89568d37179c2ec81c703960db400683710c4304c4099855f854213ea1f5c09520890cee0808b548433135483f41f986e608841fe81c703920d642f585e106a202142168dd703f20f8c1f3803d1d1a00f4163835f039a071c1ac836306a2049419d80fd02022db42ef8ae9161e00bc03f8751165e1edc10c80ce867700f41ac835105b907e66eb835906c6021431085e10bd60dcc216822107fa0d7c0e681c706a20fac004812507f603440fc833b0abe2ba4597807f161d0cee29785d90bc215ac07f85df06762b3458f8b33163a42140b4433b867601fc5798ad515a629c456d433b960a2bec57f82d112a907e60a88101067607e403f8ae887d70d6404286210bc217ac1b9842d0bb2071c0e483510d360fac00183fb17f6195432982df1c551a6e748836306b2021411b81df1bae17842f58373085a0dbc31386210bce0d7c2fa860b0c120f54363869b07553a462f085eb06e6021421683eb86de0d641a8800f10420fac4c94e8d82e60b72715c1710ad5375e042836306b2250411b47bb80362bda31ec8970079021611980848bbf005c56743e986b20d441f4861505be00f2042c085012a177c1fe841d0c42189c31e45df86e608841fe85eb0bc20f5c21682330c42025404287bb1bae177c706c5d9039a071c2f5845101a1375e3dd83d70bb217ac1b1835108a21c8412481f103ee3fac3d487a51fca3f445ccc3df043a14bc163803c8af317640e381c906b217841a88b231732196c16f8578973317640e381c90bc215a42b386e702e12c8e2f385d9038e0d642f58351007a0aac16e47bb86da0c6c00781250f7601145d647bb86b20d446eb45df9732177c591463d84422e5c3dd8b9706b20d4431e836d0636003c0928beb1baf040424d899385ba00f231ecae706e6179c2f583d5179e0ebc4c9863c8f7707340e587ba82df1b9c2f385d9038e07241ac835103960c6c16e816f0f421e6c57e42a990223f941544825904a40ca6bdc1ff03e535a62da84fe9a1331a40fa833505cd323e519806098d307cc12c81f496ef18445bb4c1d84c603ea609c2d705a63aa2608c06500ce15b2607c331026a06d25f3c38f0985287e5f38ed3143e3e325f3c9f91f3a150476a49f98a7a14ec76e482186de27e22a1c7db1042150a5f2c205048a07c25d7c36f0be20dac31686310b2e11e42164ba1818207c2240c30b046d09962408264973b184c1674b8b8b26131259cc4b914810c9e15a8326945709145154b318e1218444d186ed0b62161c2b44aed8b0e16c41b44abb95762bb429e853f1ef12bb67bf85411ee12aee7688ecb0a763b2255bcab71d723ac429d8eae956f3ca42a0853f1e352a164c385bd214e07d253dcf2f1d66150478e4a779742116230fc46d0c3d29862c483e30ad91fde2c4856c82371fdc08d4a4d8a0213fc28e83a69157033c45580d284cb099407b4a418caa128a51fc32f04ba0b9a50ec4e5029e04c230fc51b0c3d1c062c3848d0e01284e2c3851b0b5a0da24ffc28d217123be20183de91cb289c83983fa913f0ad415d867c91030bf4140487d8b5e0da241bc5b508ad20ae82d838f0a36284a40ec3c1203a181a404c417071d200629f89548fb340ac44f47d380ce01b468447c1895a0b3a3c3c44b0d0d1e160498a288b4b01944ff42af8b4a0aba2b7c0650add1cae2388a3e8dcb01b4477422b86de08aa368c8371c550fb630a83ec8d73006c440425f8c26097a063c023018d1ace32a8b38825301b4094468780da20aa2b7c56f0ab61ae233fc5f71885198e05d852f0c8f0b1c2fec19b02f515c6297817a8adf1ae42a786d08a0b129c53d44d786da3f52235c6530fe10bfe17f82dc88d31c2437542558792183208ac2f11e2902860508017003a045426a82550fe611a4179c20303e60bcc7e7446993d2322212ac0a1002e007400d8011022a00dc26a812504aa0c5e2fc8c5684ab0ed41b7817f0c92003c146806719ba0b440ce87c08143) (q (ReplayFast.packedGroup 6 0x207e017803315991f662a08ff28df7100c5a846e98a822552191c323113119060e681c70eaa12643fe823907c210bc06a4497839a071c0e489af127e01d4457413b9292071c0e5821d121e26bc09d87b6871307340e488e3141e01cc4c643238392072c47c8075121d0b8e5ea896f16f50a3e0348e0c844b088483841859272252209dc1070ea104262ec81c70392178401e885102e102a63ec874880f30d641a882df02760b8c4518b43015204245a38b5d13822cec03c8b64821302a41f58b43027607340e4810917822c1c5bc8067013e229c110891d17190426054835916860b8c451835105be07340e48b3b15ee2d9404f82d304420422054c5e106b22d0c17188a306a20b7c01e85d9038e07240b88389030a304457b8ad5015106f6113891c80f3006c4a4803d0a5e072c374810900f2255439a86fb044a1b640de878d14da05740af810700f6247a0dec949037a1edc3e3821f20a61904191828f10b10b8e09d835906a20b7c01e835f000a08a40808497050a2d1c5a18949038e072c4e0810b16ba2cec5b282790212236459f4229968e04945aa413b86b20d4416f835f06c608a44518a7111660abc09d8b0f024a2c1a09dc5e10bce130c56a881f030e0b8c092813a903f25244308221113604940228c0b17aa0b4c34c881e913725245e48b2705a600cc8384861807a14bc4a4886117922c9c5dd82d30066205c3a68bdb1789218601e852f129204945978c0b006624e4169874d10c61b5c4e986f70bde18c2157c8c7174908a61ac835105be00f429789490bb2071c0e485e112ce27740b88389030a30445118ad501522e945d48229164902a60208949007a14bc0548bc917fa2ccc114c40312720d1a054c1cd03920b4c0548b27165a100c5048c0311a502a61698949007a14bc2ec81bd0bd600cc3a887490f6e1f1c43087b3043a087c8298b5f04da1b64112822904720904157889b015602a45fb84ed08a52b5600d8b469447252457a8b05160e2c5c01987bb14430b4c4edc7510f6e1f1c10f8923a13a414a490ca8b103d0de651190528213252401e852f039605a448187b70f6a1e347fa815f13b604240898751123e248c1bc848d12412806309863080f32184431878d0eae1f240ae821d13b601e43a849dd93ba0faa374c6d710c2218c3c686e914d9259e004896713bb19541b8811c93830b441698b8892df04044b748c3803e270446146a18016001c35049cf8c22297a1c4c1c7039201b41c4817292df071c0e4896e938307e43504993838e07244c948ad820215844564999808241524c9c06902e125be2b0806d02e5259632b86ac9293032c59b48d58bb217841b783710ad1231e0928bac918707340e4801f013522b60e381c915b922a60118bf08f33115c05540a9839a071c51089cf01522352056c52f20fd02ae0e681c7039202ac3cc80ad140201cc4b240ad815202b44ee489b8a5e0f7c1f0842f0155216e00e81d8871315842b288a28003179c2f58395000102160e681c90d42021404d40cb81962d0a000c3d50001060e1fe8aea81970e24065818301fe071c0e581310542216c5f0418580d2061242dc5f717b11e6e1388a4e8c43010404f439187222b3a245c415071d0e460098af68713032c07f81c7039604c415084da85c30e2425141538bf62e7a09bcff7002a2dfa065c0cb026e03f4059c0b30a62255a09bc1530195038683f87510a5e1f1c4cc803c8197038406583950bce17640e381cb09f63f9c09b828d072203f42458621024a18842f085e7098a1764170826f058e2d1c01e885b07250b861ac83510f8e2044170878f8a5e264a310c5fb180d122e5aa80cb072a072c0e385e70bb213ec09b839101fa02cc004828d0c4218541fd852f09160b4459d462181960e540e581c70bce176427d81370722178407e828d0ad200f4163826f0f8e204417085fb170a14f45fb448b84de1f1c4088b5505c3122c2698b6081c3032c1ca80e101fa0e443cd80e18166032c1ca80e1072202cc0708153838e072c3c740e185e22b52065c15305c203f407080b30ca6032c18d415385c203f4461812501c2054c5db43918bce17640e381cb15f90b8617085e70bb2071c0e5862085c3038423588a282ab115c54b415385c202ca070c8c30bce17842628b4b16ba0e4459d80e112822b3c0aa8b47095a177c4a788ad1632061c4ab40e196ba0d641af8285167e09e40a984ad168e038400280dc81c3072c0e680c7159e00545ae8279038e04c4099828d02ae03821c8cb5d06b20d7c14281cd038e072c07e813102660a34266815707222cfc13c89ef168e031c567801501c315fc1de80e08723071c0e48391090e122c256852f168e05cc01488a900da226c0f54391838e072440987c904de0b1c1018171000607a20aac3bd0721054e0e381c912de27040aa81532015230e5ea8af3180e17dc60048a9830e01a44ab48a38166071c0e4835906a229c416f806d02e10b8648580cb8c2a255a059c5d905c102ae0e681c7019602ac451807b115e02cc46148a3839a071c0e488a301662282055c1c7039201dc0558075127d032e04a8075129102560e681c9118e01ec454404186c60d442ec85eb0196114402082491f9e0252020c041039a071c0688c1700d22bee17d83ea8197010457f84ed07562bec04a85d90bd6115c7e780cb0fe2) (ReplayFast.packedGroup 6 0x2cc0ba82c700ee214403c84990bb217ac1ca81550a5e025403b80dd008208e43cc40dd80ee2c6204ac0b3025218f203bc0b300d2071c0e4822902e605bc06e8e0c80eb07241c4809500ee01d44ae422982de14bc0aa819f872a08a20b7c0b300d200041b580791292179c0e381c90bc222b40948721085e18f429783ef02aa00dc0cf8171000a1d541c9838f0fda13141d6850f02de0e820cfc0b30252225a06ec0b30202001400085e70bc20ef45f380dc830f0cec059415582aa2d2c544800082ab061c06a80b302a205540c381f905c5061e0aa8001039a061c0e580c7033e02cc4b7832282ab05540598079039a071c0e482af00d21e8417087550ffa0344217907f07c22faa170c0b300d200044a481cd038e072c01780d1085e0b840638e0c85c32ba44d88ae6855f05541578b4b00f200040e681cb018e067c170432380f20b8683f8b54855f02cc03c8949209e158c5a58b1909da00f45a1803316c20b1c51e41f980f241fa0aac079129207e40aa8bcf165200cc3aa87fd087a0f820aac0010bb217ac0aa428f877a0e2a114c28f016507e653880b300d207340e380cf04720344217810113260b1c47f40d581aa00020a9c4151196000c1c740d59152054a059c0d50166136a06acb4b0166000406585e70bb20d641a882dd007a035453a84ff092a273a06ac3eb06a202cc0c380cb06be0a8c1b180d4834310d44274185882a184c315413b800a0b82059c00106d602cc32c85f50c2604ea0c1c6592081054e4a48037005e2b8a09dc00106d62bea03cc0791152000203ccacf00f20d7c1ac836306a20054489407980f2004400081c9039a1d640208906810b2d4421d8b5880f713b453a4079800201e403d8019002622a456b407b80f20004581801511522b2203cc9410721000603d800107d201e203dc085000201ec4b78228810b04ec000807b12de2d0c5aa8949038e0724000807b00da05c416381730a5e02141b78b4700f20ff440b8b4b0fa2023e5b0850f16b90216000807b00da2d1c0088085011d04ee000807b00da01e40e381c9027605cc1f183a7075a00040c38079038e072403d806d02e60f8c45b819f06de2d1c1fe800f00222baa09dc00100f625bc5a38045055d01ee09d807b000201e41ac835105ba0e9c1f1803c8277000403c841d011e01ec0c38b4707fa0eb41e4819f15d502ae3b6909d14c901ee5a5800100f210744a48b4703f207340e58037011e1d543f5807b03060ac405583ad041a0182055cb4700f20ff41be815280f7000403c841d011e184c1b7807b0a1e02ac5a3407b8276252401b8b47000201e420e808f0ea21f1c0c1807b075e2bc45778ad715462b6a0c1c0010c260dbc0c2413b800201e420e808f0c260dbc09d8183030b17d432c80b2830717ac2f383d506be1b1c4bb413b968e00041b7850f015701ec1d78578811f01e45a381f90022007400d80171606023c564407b929200dc5a3818300f1000603d85e10bd601e421683eb168e00040fc86a107fa2cec5a888ed15a62d5203dc5e1000207242f58079085a01ec5a3813b039a07e482a8025038e07240328171058e25245a18acf167e00bc09b4001830a17842f58079085a019403d81c7039205c416381cd168e07e482a813b0bbe01c41fe89490bb202ac573802f00022bac24c8bcf075a08e419140ab830a02ac297807907fa0f7c0c285e10bd601e4216806500f6071c0e48171058e2d1c09d85df03410c8e067860e83431ff43ab87b3039a071c3a481a1033d06161f581850cb6255a0c2c5eb0bc201e421683eb0c222d1c0fc86a1030a419c2f085eb00f210b409d8b470bbe01c41fe894917e62bbc0178001170e2f720c2c5e10bd601e421683eb02762d1c2ef83fd010a0024031819f0e921ecc19184a7092e2fcc5c18185069214bc2518c04892f17ac2f080790c222d1c0fc842d0d42419a191c13b168e177c2f085eb00f210b40428063033e0aae1fe8a5a833f207c4a4418587be2fca09dc5eb0bc201e42168b4711860194004884d03f21a8482083ea815701e42f385d9039a071c0e485eb0bc210b402082ab000a415203dc1cd039200144cc4079968e01e403d87bb039a0724310407b80f2006c00881cd03921d1457b407980f604ec03c894901562d0a03cc22b00f104ee03c807b02522cea088c4d5006e41fa06ac24903e902ae0508b5480f701ec0e681c90082027c57b407b8df6035403c80ab008225240e381c916762d4403487a116aa04940b981710a5e0b1c57c813b0c82044403d40ab96322d444a48033008206143fe83dd07be10bc29780ab007a08e4083c2c7093101ee0e681c7039201ec4a38073116901ee0e681c7039201ec03b88a081ab041c191804116a2067c3fe81cd038e100c47783dd0a5e10bc01e82c7093208e405580d516310c8e0838949039a07241918041013e2c2c2b4849715e915a60a88b0b06b20d443c78640892f272c5894323839a07241688041013e2c12083c15100f217642f081070d360b1c01e8569058e196c0a8803d11aa4102083c1cd0392010404f8949005e072c5858ae712822e5c1138497020e0c8a34dc1cd10a205440e3835906a21a6c06780d1047210bc3c790188d3701040018907039a0724020809f129200bc34d8ac915ae100c113813a8d37000c0e681cb0d3521464a480331631)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ce23b852907a922be0cf839287db0ef41f6471d8e1218b2069c0d10e3a034a3efc01514a51f3e6f38de3095a377214ac8030fbe1f3c13b829486bb0d740f248ad9c3238742568e12811701240454785860e1e12454c02900a513f62ea85e309f9103620680e0914f194c4f548a3800a0a8443044698ca6184423448a18976290244ec4431531023e047806b03961114465489b894a128c44cc4e9096e0382037c06f064d225e1dc80e088e311c423f80d087db0ea41f683a690fb0ea46b483a6832b009c0ca413b897619541c5813b20b50e861d7801700620e841f084cd0a5e0dfc253849e90e718f4402886586020662430c13511821ab2096c12d075121662258a96873714f47f288110735214e3698c6901b921461238a46909b004402944318022014c218484b86de296241cc13109ce053a415c06502f5209e413801b002e3082413cc4f002633ca1a5c2a306960a1202ec20d00b907ee1d58a9903f5207e2d990a68fcb00b406d88650e8d1f7606e8177159512161d0848507c11f4600287cd89da1eee25286f189420f3e1d58b5b0b5e161c55280e084f7019c13d432785fa0c9a09ec5290d8d00062da80008047008c1a98a9105f222dc28d858f0b6a04f407040f78d76194451885910cf9025617385f48107019c114405d83e20dac1e7802315221bc404a805d08f6003c05e808301ed1e8632c84a30942151c27080e08f3305ec0b9830114511e3e60a90c70b5e1074013848b027a0e4c291893b01c11dde13c8019044e26923acc43b08060f723a5c6150ca60c6a3a2c0cf0bd6035a392ca47053a0cd4098432b82e60cac0bc47219f7609e4792471f9e2209e47cc46418c823a5c2778f928c8313b42788e8886730ce432044598bc6147c1d484588e070d2c1ab824881ef096c07b46fb8b5e115a37ac43b18311b9625b838b0dca0e8c1c98555000617bc37a462b8c562cd431746f587f21dea372cb1b093d1b6e1fa800307250b0e80288db058629a453a46a18a3a038234dc6c301c1199e0a780e1057216d409c466581c20a3c27a83aa86570cac0dd46418b7e06da31ec92d024518862c7847701c10b1629682c50d8d00fe01f86dd014d187e17e832901b9183e7fa900710be09b424486670dad17b64658253023e122a0fdd013067607ea2f5c4751839179e00b801b1845178651384ef0896112424f846d0645177e29d82d3145a12244068fd110ba0c6410f45d98a5211c407045a589e60eaa2bccc8d193609e466645459cfa39bc13c8ea4859b388c7198ddf1c2a02846f941a7859a16ac16882d3034e151438f4577844e006481d456f981e06e22b4cb951c1115663db878d02b91526710852784f2395a27cc2d31bfd136e26d8d2d05a2345226dc2d705a6342a264cedf1dc614ec77841618b3a121428381610fb90d761ab835d050912c63f587ab0fca3f4443944978b5e0eaa020c1330272149c0204453835a04ca21ec17306020b7a211c2a109f20eac1d481f503e618144b289b70d5d0d9e16b83668413081410480dc8843312c626827918b10fb62da838f08de00021f5c4a10dea1292158c74b043902061b6801f0562084c090808107d106561c7842103290fa61e4805c87233b9c1698ebe8713129c85d43698c2a0baa1b1c2fd01b90006000882a86bf000451f43598002187a1a8c00111c90d260008aec86770004509432780020c9a191c00114ed0c7e0008d0885db00042b742e780021c92171c0010845014e000805285c3000437242af80021692153c00105d90a3e000897c84f700042ac422980020fb20fcc001063d07360008576839700045c741c980020a9a0e3c0011519067e000827a832b00044254187800215220bbc0010db505be000877682ab0004332411f8002209a084c0010bd90386000836881bb000417340d5895a1c0a065c0170991031e20a828e816714ec57c40958c9212c408f82b92059023e035825e810b01a40d88a1480f3007c0bb40778002161c26184ed16b621f41d54075835a20e4039c13300830ae40a7403d877e1b82000c0010392073401e8759016601940138041013100f603a80b3007a01b4034885107fa01e45a88b190eaa1ff404283dc807b023c01e8075012a01e457b83fd00ee0b1c0398ba91586067c5924073819617641ca85e7090613f44a484d5006e01e43a887b7039a071c0e481cb01c21f3444e8073043900f603a809500f2252404780370eaa1ff41fe80b3018e0b1c01e81090a5e158c1ef8bea818f01d41fe808f012a01e44a480370eaa1ff405981c70392031c3d08beb21363002063c075012a01e44a4808f006e1d543fe83fd0c7a14bc1ef8949006e01e41ca84990bb217ac228872117de09045964077816625240478037038e072401e81710a5e01dc0c3408f80ea0ff40598949039a071c0e481550a5e05d4163808f005e214406880cf085e08e4063825101a9031e0e6800103963834063819515cd023e0aa809500f202cc0e381c90a5e1d443e3800102ea0b1c1b5894901ba18440208b4316be09b4138885302de3fdc047416f80020dac8238b9e81bb02cc0e381c90a5e05cc059810114e10256000841500e901de4a484d503f101d603b8b1915ee025403b80b3000217642f5807500da116446540758bb217ac0208453087a01d204acaf7072a055429781c70392) (ReplayFast.packedGroup 6 0x3c6008851280b704fc02d405981e2081402c492789de03fc24f49238b5a250247cc5fb1ca91a862d686a091d7274c3a6443d887a05ea1a7c34f06ae0b7a44dc227003241c239bcad902f50a3e26f828e8e53089c85e45bb8b761ca235ac73704f209dc35a47a185a63bb2310c621074d1b6e29d85411d7d1b5621488ea8cf710d47f8456f8ade04ca1acc65909460d64463432588d216ec19245ed94ea2a5c25bc4cd085e278a23bc4ef01fe01ca15cc14f02920ae41dd44458db6167a1f9c6590f42154c251415589761acc0aa838a830b0b5413640a78c26061412980a70c5d0c362228922814f0c34053413984b604e21f5c06d0ac2167c1fa89270cf50eee07f901487730a3436a43a5804e019c2f64187896e22640c3889b07d60e9212dc4b307760e2a09cc139113a0fcc416844904b504e61d185ef164212cc25b83a90772275c070407380e604e21c1c1010b1211dc1c183bb11f2127a52cc0ff008116262c4858f093d295e38c88d894a31c6416a88d8948f291c16882d71e91291e75e82d31db928fe25d8655093928f6252849f0caa172a469c65911a624da51dc28706211b6e2f784a287471b6c27484df081a110c1d1889907151b6e54c84e909be103444c882d0db50fce44e882d07e507260e48889804e212a0fcc06b105a03841fa81f911120404209467b889619ea487c06b01a6243c1d3438d804e12dc1c64a23896e24a20cac3bd032913162ee85e3098a0ee41c5846f1531138e27984e2943b0ef409d441381a603ec850834f207d1036209840c8917103c3098a0f09160fda50ac61300da0b841fb448b888620b222dcf3d0e323ce219dc613018e105444e833b04a60fcc00183a30915096e37280e082c7048c034845b01a2096c0b149bf952e124c147483b85ae20ea0d3c9bf034e29421e2cb5b078a0ea24d2c06d0a9e0fea41dc53f107524ee00c80131895235600d8017183d20b62a989a4881f106420780e0902b2054411c2d705a63aea3edc02d0aed1eae3d58019002632123d5cd17002a309a3c2cd1d095a345a3b1c02d09310f161e280e085f33f6c17c4757844e1eac3ab88228e0b01ac20a88d504a60e4c49d808f09891a4e0ab82bb027a0ea2348c53b05a61a44169853b216a1a4c41d44af9d1e12b4745439987321d5425746b79df23abc78d80a11cd1148e236852301c119b669a85f71a6519ae2fb8d3c8cd31bdc81940bd9fbe259a02fc00300be016405e825b0ec5010e32c8043094912163c2817886830c3c0bc42ad890a0ffc55787db105a425c17a86b706820ab4382866c85eb19ac33482f50e09121639a87370cd10dd62428375095d284e00f884a8e4f0ca438182dc88f7147c23d872680a30144098487780d2035a436c04908fe03ea3d8c06501ca22d40d68aca8bd30a6c8374263869e098a1f7c20903e1026604c809b044217a217cc86d0aed07ee21d82412031078e120897f10ee1ec20e4c0050012105c80988090392078c17c8aa50772112c2248a5701c107260e483ef03f5283e51383f908320382491c44d01c122ae1dd84df0751051e1608146855314ec15487b70f8e248c488426384c622aa21cc033087123ce00a8019184906d647981b50b7a0eaa160c2c11475282629e853f1ea123ee0168840884f090447d438d884e0e3247dc03311f527ae7c285f71f1527762a880e0938303f476349bd8032337a4dbcf7d0bee3dea4d7c5f71b6d1dbe3b787c68b7300241d585b901a526962a380e080871aec50586ad0666010a4ccca1d0271264e4ae820f8422083c06e498d8e5a195c397497d8a460d2245ac24511ca214a23ec2a102710f5635d8be90c1a11f41ea403f8b1600fa2f0c0ff0bc11f9659882be8cf7040445a44598a5211621a5c2b50695175600987e480eb03f403a40858baa0212192c6110cf506ae19281aa8c2f0dbc30b408b88ee022a2f3c01d0bcd114e07e845292df00342fa4967803a0dfa404c02710111f462d78a608eff19643e846218a461882314c58b0c5116fe2df877e8cf7194c4de43098d76194433d8309146116de35685b70d55257613f89578e2205aa4a9c2d104d1015623f80551269252600283ec928f17e476044fd89fa0cea4a0c51f01c124b60188813125a1d5249fc1250e7124b62fc8015125a22a4705492d824a00140298f08923f0b4424c41ab8b5606aa489c47308ad243e28e847f01c1138e27180e0870f229c7a283871ded23fe38686ec82cf0d5c0b348a79c0a09e471b4187830e2c3226ec4dd0ec91bfe19b83290dd90cb62db832c8ae71bcc2d886ec82c315cc0b045818bb6178c21643638e6a11942c087db212e1bfa15fc8a706c6194c384867b057e2cf432988818c220252393c5890b5a03821b1ca810c221c2431684790ca619ec1b18c1b0d8626f42c480e086c727c400386110e1218b4329867b114e0afc300864f03ce0d8c2d888810dd90d8e23489a30e4e0d8a44dc89b11f3155c07044858eaa1fb43fe8485095d23b629e892e91cb0a7c14d80dc91c7007c26b48d992a62d7a46ac4150916148c1c94001800a00041d448d389da11242ec83a891971fa44088274918f1964252455982d20b5c2ac461780ce009430b800e81ab100c06a48c380c603b445548c186da011400748b58ac201b42cf83f50bde112422184a3094a0cac28d859301c1)) (q (ReplayFast.packedGroup 6 0x3dc6fa87b9054203942d88239034a0a0c1c484a9035212ac264805d01ca08e4640814d086a31ea264c01500620f6c3a885770f6e345410d8429112608843028603174e18ba255cedd148e27e448887b70f6a204430790751db2129c5ed41a99daa06a41ed8ee6895306940d34389834a039411c8eb91d623ab4754814d086a3aca141c657139d06a602e8c78834f251c75e418381ee37d40c18289071206a475b8ec31de639940d3848301ce0a0c2808edb09aa1322141c3b9050631fa1dcc2d3002a0ee20d3cec31de612a40d38eda89533b0c7328ef305a613cc7778ff70f8e2a2c4f141a9830637d40d484a909551326169853b14f112a60c184a9035313240c183891bda03dc02e81a90bf639745448c770c332a2c3e344c983060e2426480f689e728740118c79002a12da264c05d14ea0ef41f68a97002216d46f784b7143a22ac16184731132104407044b79dce397c1c883b918f10e260c180f7071212dc75b8edb1d863bcc0d3c1a707b70b4c1ed44b7871229b2255c5fb1d7a1a4476e43db802a00c44ed43899bea060c07b83db1de612ac1c480f6895717b477243db87b6060c254cdf501ee0ffe2f68dfe87b703dc51f838989de29d2141c3bf05062d3a160c02f0a250a0e25b83a68307060c53441a98bf63af20c1c18301ee37d40d48ded090629d41de8a97112621f42178aa50a3e0e2c30683fd03ee0f743fa87a303ae33b20d4c0f708d6060c24184c5004618444e78a7509262b441de894909ea053c07087250e1610944c6863107160bfc2c3808c834f017463f418381ee273c32d8a6081ef37c46fa82830306120c07381a7003a03dc4c481a91bea17e46c68eed086e00d429d8ff083530a2400e8125035217e47768ec10a760b4c4c9888d078e00c446d850e8507069c07b8989030600742418619035317e412d8ee8834f237c07bc1831312069c0d48df31bea0074092848308460a0c4f780f71de2398c26482d30a260f1c019802f1a22363c4718c7c81ef37d407b836d0a1e24cc34486bb099a13cc40e845701c20e9c38783ad2166129c4b640f785061b4c1b6897b0e5a143c32889330d121aec266881d0d56038414680f70e1e09c41c490b285070db400e81251d8a396c29d8513006600bc37887570ffa23ba0d3c183035226243c981a71cba3af4308801d0906186476c84ad04f20a0c146882514b90a0e0f9864903ee124463b41a7830606a44c481250f26041415080e507b61b8c1608d8918d23af44c486570d0a060c2418df50e0611543938ed704920c7c3f2843b20820cdc76c8283111609e40d343db803a0a843b382210f7207dc75e86110906219c42986190e1a3b6431884ad04f20ff41ed41a9830626242418df51d5a108c54880e7156e3ae460981a91b0607ec75941a99d72304c1448ea916ea2dcc05286d312f606dc3968eb313a22a0c2ef81a90e3612b425484ab21823ad43b2865107fe1fda548c36d05f62622546c245156523ee0168512919b00b400a89da917b09e400a88fa8307060c6fb46198cae1aec3f287090cfa17348244183830637c21dcc02f13b5060e0c189890b6237d41dc8ded003a18644a388bd006e17e44c948bd9cce0b4c3f389db041a00c462f4619803a233445e86191dba291c4ed802f0fde31da30cc65909da24241d48353085e0eb430c802f1891233632c8e5b1d7a13b448483a906a610bc1d68c73005e18621dcc183131216c454688cd003a0ee401b85f91d82264e5108eec877300741b88e671cb60b4c1dc8a911ae62ae473043b985a602944ed803118be0ee44c948cd803a08142d883711dba39745238ebd1dae23345638d88919b02944ed802f18ee23341dcc3b90c912abe84e8498951b08145464a9d8d3213620c1c18313112a4601b80351ae516c627885b083070dc40c14a8d91be3ab2544ce5d148e2d7a421c279108529a65348a6d8bee17ec76b498994da37f2134c01d05a62a2414682690f7e1f0c3d18fd103b226244884a8983e607d40fb823910b640444884255841a095253bc02d026d29c61498033149d261e4c3847694db17dc6fc447588ea115a534cedb0bf23baa530cee5147f17dc77047d78fae0f82517c02f149d187607083c1051d1556276868882df17e463d40eb8cb2297c25d80eb18360f341e5861d02de15542c586a093a709e4256900a8fef304c1ef87f9200e2a744e94619803a1d547f887eb0a5e2ef212dc4ad073104ee00183ec81d712ec09d80eb071616b43fb418794be25241de86190c9a096c0c3838a943b0ef425d8a1d152e1f441c549e3804631fa4c9cd731a0223f462f495d8b7a41a246dcc7b1fae343a3e6c4ef0f9923366c48c7711fa3432147c28f07511bc66398d8511fa342a126c4ef049a03fc3784825867a1efc37b88248dc704c451781348d670b4c09b41cb8d76194453a869b103a219c27982070426072c184469b952e29d42da83bd11b61834239869b03961046212838a8427239406e841103e902fe1388a308103008410988b701023fbc1f480bf04c91a964ae89930d4a0372358c4a7146116c632c837101fe233415088c70d6217d42d886e3215905be51f80eb0d66282c2d8816e93af0ebc4b34159840618240ac897692830c241408a308f9b195407f86f108bd0a3e14783a6848700a41f642058cb21f3209fc36f0485) (ReplayFast.packedGroup 6 0xefc0b6838d01d606742a08a9b036a0a2417289d082ab258400e86ea8213045c08483d702a904263338e1100220f5c1ed816d01d6067416a854102121d3c149843b1e59199e00e866713d519b62fb8f848ccf007400883d70cce05b4075819d05aa1504084874f052610ec7c14667803a006433642b9803233c2084c19d05aa150442b403d807a03fc2778b5b20f604244558a930b7a199c099418387ae059e03d8182821341ec37080ff09de00f445581090ade0ae40b3814e913324641ef488d8a5615ba41ac02f14411516737854504d1202e798886b1f950af615e8b150509045e1eb81170feb00842e0906f00a61dfc3d8898720f51ec6837820303e20cbc1b08248824325c44934081a0f610bc427402182420db40108081001d045e30d81168d6700b4359415982fe05623d5c0fd0f610276013809c84c70dcc45640a7882a029a12cc25904c517862f0907a896712cc44c45ad8c26283a22cc5d308b1125e2d68496834f19540d3471d803a235a2f3c4151401016600f805889fb179c3d5448d8c221c72152c48d09f90a5615282948ccf199c0a4450b837e142a0eec40303b9187632a880b0f76137c30e47e5906a213a3acc913152d1ba66d08d9f1b360b542a08a56830713b432c81828d6b368c6d98db714a235e233fc5f71ba9155e6578f3d117a3e220c1c90916b6155437d818308ad063608082050b821954339881d04aa0dc4080800f031a13a42ab8a3c831b03840c6802a8a9313bc11dc23b075514364d9884e870726bc6d943798bee3a1a0c3ca1d030e0b0a18cc84f0d2a1fe411ec2391fea0de211dcb5b0fc90426277803d11560e0c23b85bd0211045e3fa811682b728f422b411786320f5c2a480eb022e056c7388d7514420ddc016820d18c1056e0ad8da114420ddc017820d1869056e16883d712aa272c53d4117836a045c6af815b047600b463883530792083432489bb09da183415d908c84770b4455c8ea282b70b442a084ab06ee07ec1068c6a822f0a2408b815a838301ec0aa415b8cfe056c0178c450792083432489bb0c16183415d870306bd056e16883430ea2374c3e38b5f0aaa375208bc2d100661d440ce8747123e1f1c0ad877d047208f411d8b5f038207c40fa828d14ca254c08b84cd0a1a09cc1d486b50c0a275233fc6e907720ddc1068c308a930c642a48101040a0f5c0aa8101040a19fc239882b0eb2222e0198962905717dc73747598eaa1d443a48a210ffa1edc8158da11e1a26d44bf843b04821d6429782c7017634840cd882a8cff19fc73680331b3519fe5108f2e8a93040418c83d7040a05544458101040a11cc2a4867f0bee31bc0168d808cff00cc017867e8a9304041028549144217dc75346738d8e2da485545498b8204041eb875114421ea43e385490caa202c3dd84e901c20f0440e864d074e182c2178fcd03ee3fc42978a410ce618cc110895f1fd636e2445c101040a2094445888c919b2ab4632488d88e635f463584ab1d45222e0808205006600bc429c473187d20965108e529017040440545498a92131a405c54b16710c6618c87f589de2d6c3fa907a821304242a586e48feb03fc27783d714ea1f9622b86fb14790c661eb87e501d61fd44058daf06321d944c7847286330b5c2a0875510c63fc418c8498901710ec12089cb0fef1a5473f47f59b5639e47af86e985ae1ba23f2c1011c3608145a947658eca30dc0198c628ecb00b40178d7688e70d843248b7d1375055653a8a9709d22a4c7e6845708e60554161418d80ca04042e8818d0a960caa223c44715311d6e62d88e319f91c9e47e8c50813b10a404e471b8ac61b6c85146ffa036035a125c22704951bc6034860e8dd715c479c46e3803a389230ec4e90c391b6e31e859310e518be48d83bd06d601a40d689bf0aa21e6431e85930715163e1fe862e82c706b40b1457580d215740d881728987163c26145718bee3cea196c6eb065a1bca0edc27903b51196711896b19e90f2e449842907960982127c7e91022093c4b3848708ca12222a1c19b0ae111962ce85750a1211942a146cd8a5e3fc2200c9a3168a2a02156c401055918be1ee8fe30701183e1b5880a8c07268c19684688b97184432987090dfd168629286a88afb100c2d0450187fa2a7a1f4c01f116e0d4c1f485b50d9913ce01383ec89d70ef450c44c98c22242a25bc6530fc90756004841503a912d6249827a823f009c08f8808895300441f643ff844e257a1edc8d711b90e3e6ca801b19b90e26785801b1a3d0d3649d8cee8373129c15f856882cf0d340dc40f984c2059c07c4365803a1d6a04ec1cd0139076e1b281da8433009c20b835b1fc2047c1c7408f811e0e2a0d4c01d1c25069e26f84b4830713ac2e5849c82df3f941f040f7802a00c410c40eb81ee37d40c181a91bda0e241ff81a701d605bc02e84a90a760f6c01b85f90432005463d43db85a6017463b8015005e04dc3228ed9051a194435d857c82df399c72e83db00ba317a075c4b700ba12a416980eb07b605ba075ced518ee03ac01781371db112de7338e5f1cba0b4c02e80eb18be398c018813689533b742fc8eec834f069c1ffcdf5071206a40c180f707fe12a2255c2d311990ffe02e807b07da00441ff84b68953396c762805d00f60fb463986db1d7e0044160438981ee0a0c0c141a98306))) (q (q (ReplayFast.packedGroup 6 0x13e3bf8005000600f432d82290f76133426f804f01d6428c2b18590809f00cc008819d0eaa02ac53287470fd610bc21f8433051a0a4c148876b0efa0e9c0f981f51eee2fe45fa8119075a07dc027823906fe0df47ee8cc3016a15ec28880df0529015602a80a3016e38040908e1a827b04f43044121824206a4309831b0cb22eaa0d4c0ff1c4206a4309831b0cb226e20d4c03303520404120895f157217dc2bb81c30442136c7618613218e106c27688d282430db410288211096003c5d581210ae226e4370907b075a0fc42fb89271a56129c2588966824300cc0908241036a00740f1c9df03870b5c24c41b58aee348a090cf3d1a5a00741ff40b7816e04840da8d9b1aea03fc0f141b5824202dc02a81b51afa03fc3e688211096372c6c681bd19c906d609080b700aa028c204820510960e3c0da867e8243048470580550386048405b805501460814410878112960b5412088f5051a07d48548335077620aa090c0b700aa028c2418121132e20844258389084e00740c98d0509de1f341a98d53117a30b2213ce851d9a34cc3e681bd1f010e267518eed1aae1f341688019044e076c7e34121816e015405181c30241059e2e0861309161124153412186da0814410884b001e059c1c4801d0bee109c7328d130dc241ec25883ad07e20482213c01d05aa090447a828d03ea1d9c8548227066a0eec68343898bee3a1c7678d350f9a06f47c341678bee3a9c7798d5d0f9a089c48e8fca816f015405b81671b36184c18d865914c5078e1028a6282cf02dc6b580a300aa02dc0b381c38012184c18d82a70b82126c22485ac82cf0814410884b071e059c0dac5f719d2064e1138767051a42f20b3cceb1baa36441138293134102de02a80a3016e059c70581b50386064c080894b05aa078c5358e0e83c71ae40848719182a14bc46c41c380660db4102884b001e070c3e982d300362ae20e1c03305aa11cc0f18388836b06d40808eab0bee070c78541b5840a2084785881503c63aaa0b3c0a300aa02dc0b38e29003a06d40c9848313220ace00e82d514d639420dac033040a20843a68ff5036a26a477541b585aa2d7c72841678146015405b803302ce00742394167814601540b38101036a00cc40a8ab8836b37c40da81c3884e24220dac5f70211059e01982051042212c40a8ab90032090447a82931a6902de05b8e111ca638bc00e8167032719640b6c6130635059e08081670bee3bca0b3c03302c30b4455c40b7840a208442580b71e5e3cc423a8eb8816f02dc7c28fc91dda00741688a6a816f00cc05b801d0bee0be46ae40b79f1620540f18ed080ab00f402a86e902da040407f80eb016e3c7477c8e6905a22b1c6cc40b782da028c02a8167007a120c486803d0d6a2f2c08080eb01fe06d414486e910661f941d483ab16b60eb42178a930b76115c37d81930b3611843998033033a1d3c49c87510e921d1c57587eb0f6e1f1c815877d12ce1fc405b85070386297423382b302c225320b6c03d00aa1ba4051820502da40e4102803d0e3a0ea41d58b5b075a1bec24f84a70e9e0dfc3f585850bee12c46a245858eae35220b6c03d0dd205b478e8ef91b322e04791447385a62ae20b6c205007a2f2c0b680330d6905b6102816c84773ed42fb8fae82db1d443e3816d1f6226a47d9416d8bee0be46a44055847600f4241890d02da028c11d80ff01d600f441983a9075610bc0b3800908e622ac6b383ad00661d3c3b687510f7a08e43d483fd03e207dc02a85851fd520ce01e84cd09da1f9641988aa847705b407580a3007a1f9411d871d872a13bc38e47e5840a00f44558833099a1eec1d58b5b0caa1bec24f84a70d6a22ac41984cd07520eb401987e512721d443f589671e6a21ac7ba48ab9e3a3be479082d103c63662419c6b500661f945328751051a1edc0fa82390fe21cfc7a847f185263ec47dc82d512fd1f9600e874f9ee617dc7bb471d8c8217dc74a459188d61844265859106591ba64738d3100323c12213c42f084d11ce239805a8d6b37042fb8dc488eb0b440f1c29303c50d362188e28857317dc6484183857232b200bcf09002e32320aacc4d002a380208bc34d1276005461041099c5a0074707403d807a028e32d87f0807b060c01e4081886237c202dc365014500f602d84ef06a6016c1eb803d0212045c008805b0cce11d435a8833086236e40408d86821305540844081920a3f9404041098dd2042235cc6b90e3a33ca374c05b0aaf13bc1a9410980b60f5c01e8108877f0efc00e8017190504261eb81170022016c27e884501d613bc2188815077e0eac54287cd085e0eec084828d0fc90efe77a8015192904262ab8f0c80b7016c0108109077e045c0088c33002e0fb46bc405b82120efc08b874f1aea007402d8d78877f05541df46b59b46005c61b447591aa337c0098c38877f1d3c35a805b877e045c00883d707520e9c45584e908ea016a35ac3d7022e0044084838f02da03ac35a86e91b251ad60848117003a36e42a086b4871f0e3c00e89bc8e9f04241ed81168ccf199c61a801d1871199e00a80171b290f6e61880151ac10e361c680150032307a1c6cc3500263372172cf3b002e327a084c15502110ae62fb8ca882ab0f5c3fa410982122af46f44109821225840848e1f1c420f5c08b810902aa0ae400a8011138a) (ReplayFast.packedGroup 6 0x13bc01e865508be128424b90ad035a01020a4c07b09de00f41d584931f9e033423b4109818a01ec07f8205034e124c3758ad107ae00f403d84ef20f601d4075842f0212028c03d80ff040a0c647c54109814600f403d84ef07ae03fc03a8477029e03ac40a819b026a0a3442b85410cd903162ab807a816f004426b84fc80f70424276865912121dfc1d4861b126e01ec2aa80b680f7042401e890909da196430d893712f60ea43bf9043040a176455f81e90d82181403d8df50012031470b812105aa1f9a090cf231f6e06f46a540b78c0a02da03dc10909da0ea43bf89090cb2186c49b85550d8218144f3803d021213b41d489090cb2186c49b86050efe410c2178abf01d601ec0f8823906ee1fda03dc1f9007a04242768abf0efe410c075835300f60ea448486590c3624dc30285550b820524217805b12f61b4c0f881b70472080434a81211e790806143805b05120804168810a84031084017891e83f300f408484ed0efe410c10283a91212196430d89370c0a1b044bd83c50012031621586d3038207c406e80c50b8907a632c86bd09721c3c24e86810fa22cf42ff8632831f063c0bc41e38186027a0e0c24504b207c2082c20d1376065c0824119803604620d3c1a7007906a649285bb0755067632d904f0ac6428c308869d0e160cb20b3c101209e158c85181790b261a72084c03d034e042470d81091bca00f42e08109033a19cc12a81672086186c00881a9007a410c00881c1005e20920e0ccd105a641942bc8269191906a665488351f09059e2e0867304aa070421881671dd63f1466782d1005e41941a18f2c82cf1704339825502ce186c0f1419d82ce042401e819d038206a421881e9199e00bc510861b1f9107a60ce846b03c7078c101906506ee1e820f1c0eb05a22d7c3e381a318ad06a612a89bb0c921b140d441c19f063b34168837720ca2d7c1068f090f8e2a2c65441a9848e0a8a084c03d0212069e22383bd14ea0a3c259841082b718ac2ca862c8213056c0b381091371059e2e0803d08960bac55f804f116e17bc27481f88213056c30d810902ce06740d3820320de0a341a581e5044217dc85e8ea6834f0de42fb85451d4d067e15181af02f5059e733818701d5056e5a9861b02b617040ce867304aa059c101906f1f9e0d2c11c81e50442067c2fb906504360b4c3db81a319ad067e717818785a641920b3c03d208600440c385f702ce067c13483b904f2334a0cfc16719ae2a2c4054187807a410c00885f7030d0676080861d0079061e7c588351959056e08489df021200f426880eb0c3613e4832410982b6186c08489b90bee3a5c75383190a8218fc321836682b7054401e844b05d62afc2f784df09d2243c2ee88b703f104260a881090c3600f41de8a75152e061c1478495084a1b92084c61b021217dc1798f6300420b9464f8fcf005e08e40e1413991de1fe43fe878b1fea0802084c61b007a04e400485f70212056c77f8f4f1e763d8c2a082d7078e34ac0ce8c9f005e2ed40e18ff10f1208e421786fe833b054407685b914de10bc46182390d29056e0848151007a0b440ad8f311e42059c18c87e7085e25642dc415b85a239643f7818c8273186c2fb8e1f0272056c21881671cb206361dc8c5a82cf3cc441a8c9082b700f401d81091c1e39640c9875a82733e2c78583b906ee08346564121994234b401788f68233100c7f488ee820b031403040b5923e1f1c3a940ab8bee38b201ec105016a00f43d880ab00a504163bf80530079037e82785630c0502de0f48a110d820a1205ac7f50079024658882bd012100f601e80b5038200f205ac3a302720ea41d58449033d01561c78a130ccd013e2218b62807b01543bf804f1386013c02a803d016a02dc7a680ab1cf102de05b80b5009e01543bf80ab137102d6027805501be3bf40028003007a3d341148f5f0066041400880b51d820b5c17c89550e2e34a206fc055016e013c0028003020a00f405a8005000608a43bf80df0066004412081e281bf000c0088ec5130210bc33b82a6816f015401e804f0efe2f1a027c055007a013c05b8dc101be02ac6be40df80aa1dfc02780b7020a0014001803d1b8208a46d981191b9a04146e78d8d05aa2d7c3e381a310a502de02780550efe00140018011007a02dc78e8f2d01be02ac73640df807a3c741148a7f1e5d02de02a804f016e001409080ab1bc902d62b083eb01be17bc1538a27089202d2090c03d0a923a5205bc04f016e01540908005000608a4019877f00223f247c182b31dd6037c32a8fc50ea221aa090c055002229fc02a8005000602dc1148105009e004409081191dd904861498a6514e2133413c87bb0caa3f1a05bc04f007a38fa027c04f00aa17dc3bf8d6e809f01540278121016e17dc3bf80ab1cdd04860028003016e1dfc008803308e608a43c040b78efe00f443c404f80aa000c0b3804e8157001400184ef049a2d6c370907b0bde11242f08561111a20b2027c04f00aa1dfc002803d072a17dc74b8641049a2d6c83d80ab02b502d619585970646038426f849e809f015402780b5016e00445c04119831a037e1f585610f760c6c25184e907ca188205bc5f700661dfc008824102c21d442bb8ef3101635742b08613034e0bb205ac055009e00cc00884730efe00f42fb8fb8815712541d58b5b0df5)) (q (ReplayFast.packedGroup 6 0x21640fd420181d60b540d281a915061c6441f8f2083f72fb407541e98a760b020cfc02b118236540c8cc851a2e036601680a881731c1c15c80d9017200440aa805b1c22045c70281330a7621146ec82d30bbe205c2538e0f032207ec1ed4191a0b6245c494897b112d03661eb809f1c0902e638a82b90322036409980b9033e14ec16981fb1ac1067e6d08f0d192600b421d824114a601143aa874701521edc3fe876b05ca348206ccefb1e02320c12c8d92817304cc2f68da1192600b421d824114a61d1c0548ab50f6e1dac69083fd152a02e401380d8832338040c88715057204cc70882010bbe129c2b483891c1d064638a82b903223bec2f68f0083230ae438a813307ae06442f68133192639c401782808323111c03480fd12d606b40c88a170b9e08e42278999051a0a8447a82c703d2067a15cc7070572381c1d1833b05c238121d1c33b0746381435c844b01da0eac1d380b70b4a14741e182ae8747017419dc05b022e072470242b98e0e0e8c15c8f0f1df23664791809f08e600b464442b98e0e0cec15c82e1916e095422c82e085733804383833b1c220ae421183c71116266c6ba43c788e6358215cca6308e600b415c433b9dee3c646cb82d3048211cc47a802d051a192464340c78676094c1e780c687770cec53a43a980da0dbc07e800f113a0eac1d384e509ea0e144fd80e08747381c268871482470dbc03481ad024611c42a786a0828b051403043a186e203fc864438f8ba616d42de80728713219c4a0419d81be06721bcc7ed0ffa1fac1d0404b89e20a843dc804b06550cb60088fd509f9048e091832d00550bae38c854105d50d861b8871a861313c40728309103e11f209ac5fd0175012e0258134865b06b403188050c7a0c0404382df0652033a195c65909e2228a191c64905760834306431b8d0e033418c41ef847207ba098c2a101ca1ee40988c6900961c940d6824882630a843dc804b02610c6603681290aca1e62184c4f1118d0bce32c82a109e22182175c2d70fad0b9603281b08153004c054416381fa0dac36d81ad00d21e64439838b0bba1dec0b1423d8f6e0b4c10f823d0e990b0e0d6814f00e60b0c22684fa858706b403a80850abe04c215ec1010ac22282159c71910750ac6309806b061a103c1fb4293986200cc623428f987200cc46642818eaa204c3fe83bd14ea2a5c266842f0501093660683de825704ac1478133049a17b472c424d826604ac14783d709d603ac14982b107da009c1de83a7085e29d4266813b129200f44d8852f040e0b0c159862f06c221f428f851b112a0e2c10587990c4605dc12642b399d204146e842b187da009c00888fb117a17b42978e55040e3962149c28f07ae027c62d428f82560a3c1498a86852b173416f42938bda04ca148c22716ad0a3e2fb812b02660f5c41f80eb129229d454b891b099a10bc4d8852f040e393c0828cfa8503121c1ee84a707fa0e2a103c13b12921a6c105820702ee05e40bd8269861e09362df808c83f30b54351418d96ce394a095c1f901560934099812b0bee1a44729412b826600f402283d7013e20fc0758e59031a12ac6f48d6f09262b440d6812b00e9096629d88fa849b0f5c04f8995049907e605586c9026627bc12c85f703f1096609989ef06da27c4727424d87ae027c62b421d99be04161138104815702ac714412b82562662100c2d30401067e0348805033d081612087da840314ec38c85a714361f5a0fcce5908d639520f4c5670b1a05c20c8c74503e104ce01e8e09032204ca0d9c64f16f906c64da843b0482198c4bf4191807a0db472385f71c960bec2118e4d0772378a05ac02d0baa150c7f8407b80f602d41eb80eb007a027c64588f109521d440178e6b1e4a06944fa40b580f60f5c0758191002a02d41bb81f705a200f415888f10442089c7f28a8b077a2a5c2868893085e35446718d0307ba18444df83fd034f1c2c318419186ee07dc16883d7013e00f425482b1044e13cc615407b87ae03ac04f803d00f6322c7838f25029300f447885f703463c9c0d28e6a816b0b440168751016901ee1eb80eb00f623c409981a3029200f472341498dde00f41b685f70292069417d8e9d1d3624cc13482710a6d052601e8e4a82670f5c04f803d18a901be4998867007a194434486bb0a6e1aac40e8281060e01bc27183090b0e05e2090c5f71b91042601e8bc2820b006406ac9fd0eed03267f284d8818b089c10e40c388d6356204fc6cf013d02de034803d0e760eac06881b11499027e04f80a386a60f2445b81050c9101067e280411aa9027e01e8353079222dc28c8649041a26ec09383e9191d01ee01e8e268083006c06a403d80f613bc01e8abf013e030c0208df4813f031403d84ef007a114c1d4852b00e901060d3807b09de29d403d80ff040a03140618bcb00f613bc07f8493007a2d6c332858920f602dc02081510186028c1028ad1021203240d9809e8213048408485f71e42064c6a441099a8a3c740de8fae816f01ec07f80b70079032603d80ff09de0db4099847714b2417449340c382120dcc0628149007a01ec27784930756113c1e280ff0b122b44064802b029e11dc392809f819a030c0f8820701ba064411a809e8193031403d84ef007a124c1d580ff06da003c0648476821304240d3c0c502910106051807b01fe) (q (ReplayFast.packedGroup 6 0x28e4bd817508960e9c55f851d009e028c157802a818f02a470540c19612118c406828d1fa2201a028cabf08960e9c28e806b076a02dc844804900a2031c15b84ff010e03042ad817280a3112c1d38abf0752048a01fc14b1c6600fc0a581fb0e2a1a1402880eb143e291c7188e3b1c2a2d345a488f113d21e347f2881102ba057c4278a0720ea160c2d4845d0a0e137405081130e521192028c03f029607ec38a80511c7638546ef82d307722e8a16acd4112d63db20fdc75f029700fc0fd814b01d61d8471e8e471c320684133cfe511e107ee01f814b01d623a45558195873623c20b7c2d113b505362fd8c6e82971c1c034814b029a065430781fb006e39340b7801d1c4d07ee2fc8e98832b05340a5806902861dd43b0816f944220ba0a6c14b007e014408d40d193163e9a028c6d300d206b412c82a10f72011c23e820900a213dc06884510ef611bc2b385c50329029e2fc80a682972a3434b86d310ce037401f870700d2053430789bb041a19243ff8239051a052c0fd86b902de1e5429d81111bb505be0b78153006e0b820fdc30d1bc1052e076801f0295053634b803f0e0e01a40a1825905e608e447482e5029a1f2c3ca853b05a9053614681f303ee05340fd849904ce3f720a6c53b02990b9654686d310ce037418182e4861b00dc2bb8cf685e7096454686d310ce03740fa828d05ca0bcc181c53b02220c0c0b7c53b20a6288485a87c7073a05ba179ce17051a414c17987c686071f2c33d8e7885e71d4434c803118cd0b960fd879505c3293c13889570a4d0b567f88111086a39e20a6c14d1442044421a82c3806231aa14ac5f91aad07ee018803718e107b62fd8e4283c717ec17441538bf23a8a0a1c011001e0dac02d403f83c638cc0a186d3151a219c06e81e3007e291c1da8715027e054c1c38e15002214e45ab87ef10c60884113802b0bce34346a186f70a7e1b5a0f1c7730bf200fc1da801103c6386c008839f1bf1078e7af8eed05a223c43f78751006233420a9c613182a431c0e686cb089a1c4c2b541438d2e1d7a09ecf9b0bee3e5a08dc5f90585029e2fd8ea0810b04f430540478262096201fc1531c6a0ed40f188670da6054c008806b0c2604fc01f8047052a07ec129825f082a029c042852f0e5a050c1e686bf0716183415281f70d5e0a340f680cf03360b5473c811b1ea50b56383857f04f2393a0f1c15303c638d2161c5fb1f790a561da804703f600aa0f1c15303c50a062fd8f5c83c717ec7284153833e1b4c0a98867007f01ac1b78613218e107460a813f039a18c4314803f0316078c0b8425587121c0450541b98bee3db20cfc5f90eb9054e30985f901520ed4008806b008e07ec015808514be0f340a98253082a14bc1c584a7097a149415283870cba22543698a0303ee1abc146868d1e82023e69d87771c91011e03583b5035a067c0478be5008d023e56883b5005609640dc808514be0f8c1e6808f0cb9081e3ff875c83f701ac0a281fb089a0c342a785ac83f701ac4d283fb0ab60ac20a2c9bb048e192410683d30646183435f82a281df178c1e880ef0b8e0182042c06b010a1134186840d103502160358085081a0fda023c54f00d626ec10681450e760fdc436804708a611ec3064145861a28cc1e981448373096450b85e30585046e01b84d50235069e1818340833f05ec0b98301052906560d68069100a21940b94023889601ac01181c908250136295804d029d05d644e838513f6138a063c3ab010a293205cc0ff05e502a60a48715015202e404f80bb84aa0d4c17881570c9102a67008075818e1c54054807500b63584625824108760f5c099883f01d600b449784990eaa1d1c29782c70ed602ec0cd81750bee383c4998c09071215a44a78e02818f1c540548075017204cc1eb83bd14ea2a5c27584cd0b6a065421780eb0eb2115c4d88607098a14bc35d820681531c54054805b00ea02e470382f1018e15a47048c4b033e00b46c185f70675067e3a88755129e23c475540c780da1a1c21789750056067c46082411b2902a603a871502760ef41d383ed085e009c0638d991912346c0168241015101d6700871501720da403a80eb06d22fb410040759c021c5405c8281189607ec034903d0056016c1b4820106da18440dc904700ea20ac01787551026421c70740758c220db4823846b035a173c24989990d8e01d414e881d09ea073433282e3034d0a066258715129202e438a836904020b54034903d00220a04017862f1bb10b561b48e06822b01b430a87c102290ae62b2806d04a509660d682a108fa173c41c41f985a61fba0a4c03d0e2902e638380b9007a381205cce010572384405c82d50fdd02e670081490e2a02e412c8ab7040238441e1805b01d60b54172880107460b840fc8c88878703ac1728c4b09520e8e4768e0685cb03ac6cc83db0a2607e444582e51b3d0cee6ca8d9f01420b960d28d7485c332440d28c60857302e46f64259829202e46f68c4b0e0e0cec6b0802d02c105260a48e0083f7011470141498e2a05240fd820182663c6a0fdce11017205240fd871501d62adc0738289040220fc35b8f04829307ec38a80b904b2322c78381491d61096638a8e11017237b416a853f089601ac55f84cd161220343c48fd102be087c0cd85e483f71c540fd813310b23c6a0fdc0b90e2a) (ReplayFast.packedGroup 6 0x45c1c389f7044e19ac16a40f782a21b247878bd1179a267432b89cf1eca007407b8f9104f212b429c824f102621243e3833e81ef195c4e78f65003a184415f8709035d038613c89f681a30e1c4fb40758ebe00ae02481b900560654075402b804600ac0dc80750e0d032e5f280cb00d204c40d681a7001e05c4240830f175d032e16c817711ca172203ac657139e1b4c546886701de05dc06e825900e9029e29782bf0d7605ac25382a504e212244ff896480eb195c308870d0de614bc02085f900ea2a9c088825b1d0901d666680f71d3d010632b86110e1a1bcc29782bf02d6129c1828489205e1002015c1b90e0e0124011820100d2048c06585f3001e00ac3f788fd058e01d429785fb0bf201047c1402b814e2a3403481ad15a221440bb80dd02e2062c01540cb81a2029c0a28649041a1fbc5b482c70c1a18240a183d10c4a188c38580e10d160c3c2ba40a78bf217ec0538fc51f06032c66741438c222ddc2b986ed03ea091c39740d1951a1844568885101a205dc06e877911fd048e034896b0de2273c02881430472058c082812282c71bc410482c70dce12640b188548413184403a852f0aba1b7408887ad0de201a40d68adf02e20c2c318841f08a2285a100c02303d31c243298611151a07a40fa81f3048e082c0bb8671134507a63848653113e05dc5bb41c1896e0b7438684b705fa05aa0dcc04911d103be5f286d30cae1844433820d0c921ffc0bb80dd028a1c3407786f30ae627720d7c4a7151a219c0b5817704e219e429c852f0f21062625382bf031238920d3cbe500d206b44d588510fb903460d680d11009060600e8015194905ce0188c4681271fcc075407580d205e4134908080930124011861506de01d47cb85f7208e3e6a03ac04900460dbc17d811a80931c54024802300ea38541da801100d6185471182f1070e1d0c29c82ce80eb01d402483b50046004470982f104c60e6470e407580ea01241da80110126284c47887510bf200c462b4093805617e42fd8e29014237943ff8e5080eb0ed4035802300ea17e46fc85650d0e04a4049817902e603345808a8d02ed01d60248075004503462e7817680eb0ed4015883d17ca01ac30a856506320c6c03a81af16020fbc32b8177034e1bca03ac319063606b4521405781523c4a024c3b500d6183c0248011004601ac4e78253082a097c36e852f0a9a179c1588221079a0e2c253852509121fec44a40498e0e3c4c03a8ef68047008c02b80d10092134470c8133008a3dc2081c4a713ad03460118949009102ae0548f248093012402bc0d100ae008c0c08103024a2aec0558bd30372027c07581c11ce63cd41df82c119290706478883f194a2a2c74141b9824a3c1477a82a91e19063622d8f3a8303034402b8023024a0544081809f00b638bc0c0892b1e6a07a464a4181824a38bc09282a91c4902ae09280aa8207134402b40e981523c22068c0571292008a02bc02300ae0344073c1251c45035e41883de81a324fc011405780ae063407481510512008c0688a8f02a2039c0dc8f431e7e002408180d701ca08e434a863f06cd035e16b8f470e3221fc1758a83047210bc0c080d6837300144f988f1094e3f941c983fd140e38c2074c057031a034438a80231c2a0b4c718853b139a205c0748271070e38e471a86510da6177c1dc87e7094e314410487110d0103a6002826d20161f1c2538fe50499015e0c680d103722aac01189f3094e03a447888111612134c266853f00460b5c3c6815f033606540a881031c862efc02b87b88373063401180d10372135447485f9012e24b402e8c568373034401188a501fa03aa0dbc03705f20a520b4c00500120b5c0b482cb02b906d600c8cfa81a3008c0688125127e388a0d2c19f1f9106364a18e3a81a3008c002870480df01bc06841759f5a04cc7ac415591e200c43a840c585a603120a5ccb50bee32e2091c5fb0bf2355207dc1b91ed1034e4388d26819f080477d40a3905e3d02045c7071e2102267808d2d10e23d42043cef51ce6325401781b4808f011c2fc8ac480f700640c9405180f606b4028407b83ea0adc198805080ef3e940c98d3e80a301a443b80cf0bd607c2024ce470bf238ca023c2811e8500fe2fb8fc2804700fc02380510512391c70c807b1c7a261436981a512f606dc39683b500d6112c55f825103820e9c487804908fe022c07d802307ea021c04482550b16219c143831101b9014601f804700d240f470c813300a238f2037c133176501462258abf00a2028c1d34047818e00fc03b809f008e03ac06981a500de385c626815514120b046ed406f91e220fc6298a8b1bc1011e01f8077013e01a481e814301a6011c0378e171c4231340f48dda80df00fc034903d01a6011c369897b0e5a01dc04f80c70246052c0378175031a0ee462781fb93de31620c6c23f1c5d05d66f58de50f9e177a0a5ce2513de01bc720412392d6048c0e585ed1cae041467f41239c8a314c6f08cf705a6089c49040d396e200fc03b80c70256030653e8e4280ef00fc1da806b08962afc1d3851d02460a2439580c1034a25ec36984e30382034c0db8023011621b42eb83f5010e022403b858b10ce0e2451d88b4818300fc0918abf099a030470d8e1f1c420acc6f740c1957e13340c680c11311048e01f844b074e2afc03583b500a2))))) (q (q (q (ReplayFast.packedGroup 6 0x15401e8dc70a62048202ac01700b60eec02a82f11b2a366c6ce84ad119623c42fb8d831b3e02ec2118129186a35d41fe802f14b5016e05d801707760154178861500b601fc13d80670a6614e405582ef059d02ae499838280ff02ac03f89ef19ce0be401785f71afe108c6e840ab843a36d203fcc3913de310202dcdb313de372a00bc19f002e016c235803d0266027c65e81a7019d016e0cf807f08d6005c04f803d06da02ac01680d9028e20fc0758065001e016c2b480f10ea21d5429781a110260b1c243817b099a25741d541479e0a10c43aa814681b300b427e8755028e03640168755028e3c243aa8b87129e100c3c240d9805a13f43aa8241087603640c88785129d051e782837b1e3d02ae04f8c4a80ff067c00b809f00fe11ac04f8147117a393a03fc46b00fe27bc45e8c4e80ff02ac075807f00ca0d940a3802d0fbe1d543a487b70ffa40ac0d88e408157090441f82d1031e06043b1407f86da13f40d782051a8e010617d812a802f005c020803d0155010600b80bb007a0bc403f82f1008200f445e8c54808300f40208cc9005a0584771803d040a25d46a7407f998e22f47dd401780fe02ec17880a91e12005c7958c8d036712b4016895080ff02ec0db8015005a22f403f827b0bb6174c1e284cd0e2e41fa03fc2f10fbe1ea430a80c31aa6089c0eb807f03ee0ff40f981f1036618aa061c2050a6217dc06141b785e2051a0dac4fd05e206bc4f78105184d06be6668c2f044e257c2fb8c6d0846334a0d3c8bd1f51067e1dd819e83431f1c3db8828833f11ac0cdc03d14ea2a5c2628836831f20fc1688cc10f8a25fa08fc00906b6105c08f83f8800300140048615113a0a9c22480010a4622ba0c5c1251ed505de00e8015194505ce5298cb682c732b46558c6518ea10e43b78aa2826b00b43a4902b125e10ec297813482a700f46e18db113de36fa0a3c03d189e07ec62a410d917a32c2085c455110e02764bc8dba80d72aac011861b00a2008c03581010e0e120c144817301d602744a188f11fca042c34c801d0dc60684714410b91e23f94085409d80460404075809d11e23f940868a8b0d32051c51186d518a6068462b414782c606840da410d91e23f94241810b921a06844cb409d8046040407582d10cb203fc00280090da6054c01b889b052a288c44984290daa2d041c98147050e149c2478915021629240868339148a1aa414d8605174202720b9c05100461964035861312dd01ae03581730e0e05dc01b805d00460dc447e82d3113617e4699801d13b505de0118051114a012c1d0817680d71c1c011837102e623f4028805d031601ac0bb81b702a5062e00e80191a6d05de2d8804b208505ce028817700460f5c0c583711286063c1968172831f008c1eb818b12d6045c0b9ca21006e05ca0bbc8e900d7014401186d300d619640bb418b8b620cac82141778c260d642a3855305621cb42f184e10b420fca0b1c01919ed05460d6817080ef184c01e83710bea126c32a8c150da223e403b41459f7217ec7ca40c183da2672028c051004501be2fd831c80a300f44f0803d13c900ae0cf8e28804700ac011836d05f6008c015836900de008c015836d05f600ac02880c7004603040958b6f0056031c0118051018204ac70f40c186d211ac5e589ef04750146011802b06da0bec060802b018e04ac375802b129203044b5802300560da404f83bd14ea2a5c09d84eb099a03ac317805110fa0334552838b07fa1cf43cc40c1804600ac1b682fb0181050e7b881331e6d04f609280e88183008c0158369018104c62a88177031d044e0548efc8083007402041118032005461440e5802a3152051c2bf1e8900ae015802301460392065cfe51022032a072c00d05f61d7a065c0050a0614f428040a38056008c00682fb0d2d02862fc85fb1f05010600a8ca6805700ac02080a281170afc54084a70b1d012615087b90c021ab42db84e705c501060158e33014200ac0458049019601040dc4075844208bc11a88e50ecd01060208771003a01d42fc872101ca2a7474c40e581ca1ee411c81f710b61e947e8821f058e0b4443387ab01d501d62fc8d4d020a3eea020c023057e01042538771003a03bc45c85f91d3200dc155807481df00743ab857c80831b4c01180410381032e050828300450286015813d0056046a03ac6d30c222a3443380dd039a1c34318402b805638540158aaa8083032c12c402b8046012402080eb005603bc03a8657139e14f416889e911e203dc266878d1fca20440af84410912066c23e81110142044c7b4864317fd04462578e8081ef14f415f84a7120212241fe880d14962a02077c02300920104075861100563c3c7c782d111e21fa42fb8f930cae1b4c546886714be1fbc06e81c11eca06043868f91123a12b44a240418056012401180f70222015c02080ef003a195c3698611151a219c0bb80dd0e1a1bcc297838713ee14e411087fd113103be32b89cf1ed609e40828d2f0cae273c3698611151a219c077817701ba0734651870d0c62005437983fd0a7214bc1a340418da62a34433817700820372088c0230056012407b80570d9207a408880fb003a04c42fb8f9f04f212b429c88131092102c4344131803a2f7c7d18279095a14e440987eb109221a42448639070214d4091c509055904461b9896b0de2) (ReplayFast.packedGroup 6 0x349402c8da51e66015c2418f3f1472115403a804705f60d144474075803a022c03a804680f3016479f805701dd017e30d8f4080b30dbc17d804680af129c25680a280830004005836b05f62e6a005c46b06da00040058611208e270a005c03d06da00040058611208e04247ab400b86da0bec005800100820f5c04f83bf00ae3d8479d81b3193d015e1eb809f077e00f402b802d0eaa1fac709826315423f4c4b3405787ae027c4e2404987ae027c64a88711849010600583d70335002e01e800100163d2c298803d1765002e000800b1b4e36ac2fb80411b59002e1b6800100163d342fb82fb1e9d002e000800b0083195c0b6400b8776184405d83bf0dd6002c3db8041152a17dc1138f61193e34ac256802d00ce21ea020cc9b03663d6a00bcf390482021a005c8cb0fbe3272000c00b0002015a005c0011aca005c000800b140a0104024898301250126020805d01cd0106020805901d604047cc88bd196501060688483009203ac07380df008204140414041808234fa024c12505a223c406580d88017005c000805f009201e4329800b014e017432489bb0e823d9c1978f8d003a1c2444f81cd013a022a053c065011e186c7c68cb3005a1f7c3a487b720561ecc0d88f968017005c07582d10fde01e4329805f002e184430d89f1096e15b400585cd05ba0bfc1ab83010d4d01e6024805f002e0004056807901d60194053801f0e82030400740a780be005c0008049015a01e40758065011e186c38f8f99014e32ca060c4551f2e027406182410e062212053c02d1fb204dc10a82c7026a3e5a047c01518a101e616887ef00b30b4430d8f9914ee32ca024c05f002e016432980490c96083432489bb051a08e45ff87ef01d60b1c03c85f1057e1c244d186ed12fa0d24361860c8093016402f80170002012407b80eb123605dc032865f0d9211544f882bf0e12129c047802d0fbe1d343a487550f6e401c81587b30fd612240d8853517ae3da452d896707b20ecc1b18890811f05dc6518cb5048210ec04580cf110901266588015005a1f7c3db86531f1e2ae454a80c1058e08844d18a81091a1c2402480a680b3017c047864913760cbc12489bb1562016416287ff0281023e02f801700020344047891b02ee019436480e104f205dc45e8539196a2b8465188130ffa1fac42485f7095a21a429089b50c72167409140e19f3e32dc1208135005a041a06fc02700ca224c21483cb079a2e2c1c9408f8002005c068805f01d60b4429e808f02ee03644e9817311e103666518a771ed5023e01384290726129c04740d1821a3e42067c5cb045e0922061c71f0516042a058c2fb01bd02a60af80b107c1023e29e89ed0911017e000808f00be186c69d405f80be023c00b8001015a186c08280a8815b186c7c640a99ece3e6415f84a701dd023e00b800100be01fc0478653015234e46978611057e1c2407b89f1094e03ac00580ad185219243f7828d058e0cf4138816b16ed02b601687df0eaa1d243db87fd205606c469e40a9811e089c329807f13ee09c4384816b0ece0a3448182c716ed023e03f808f1a7e34bc13c84ad0c2222f461486490a720a3442486690679023e03f822701a1017e264800100be34fc02e8083917a30a202fc019044e01740708041996e08147cf401780023594000805706de1854833836f0c2a01048238001002e047c02f822b1ece1c7c7cd801d14e2272202fc12501f5005e1b786150082411c000801700be02a411586491f3234ec146877680bf01fc0928f6b1a5e3db413c822714e2074474082d11381005e000804103aa005c7cc81051a75005e000805d002d0106000804105e2185478a805f0106019c5098f11190e00b40478f03086202ae3aa87c0811f222402fc05f04563c4202fcd1900be3c0c00d8f15011e321c324828d0fe63ab408a87c9114e09aa047c4ad00362e445c9861506de1b2401687510eaa296c3e3884710261fac08a8407080a21a424486391d5a411c2ce83b305a23c5c401826f0d1e21bc17a405f80ba321c02f82b91d59017e68c8013005a0584789404185e2010400080ab015a284c106864913760a34047822913b2065c02f408f9426023a056c1770152020c7cc8cb3005a0d0c4ba8ed48153186c05440ab80ba01040008615043208ac054c71f196634ec01688be80830bc4000804080ff007400c8d2e80ab089c3d487b70f8e075c10b826f03ee07ba020c01713761c0c50987ef058e0b440208565025201b44108179083222ea020cd0d020a3b6200bc615008205dc02a802d002e1d5403f8f691f3e3b5c03687c080ff17dc45e85311f4501561b78cb50bee0bec65c40418c2a0864298814b005a005c02a8f9f008234f202ac20505723432020c279117d005e016801502c20d0c7cf4001802e015400080a91b35000623580011292010202ac017000200f402a80cf027a252400b405580022524235803d008a027c02a8a730255015665288bd1ee9000601e8045000214c41c1803d0a62000402280e9136e00f430a8009054e11242178001008a015405d874b00fe090413d85db0e9614c425a83c512ea13340b18c15002a00b4056407f995222f47c04055807a1d2c000804500aa02ec0da4055917a030c7c04017802e01546b0807f08d601061b6804102a501fe0cd81cb00b704ac35a4055802e)) (q (ReplayFast.packedGroup 6 0x65461d4039806e00c461985b10071005e024800100b60164024800105e20edc0188017187a23c440882f680b30124000805900b70edc01b8031186603fc184803880b30b4402c805b0062310461e81db13a6089c2978c15183d016e02c83430eaa31043f5863713ad01660aa82d1187231040ed8227074a307a02bccbf02060afa024c001009220f40004049903223c2020cc571c7e38a421b8378807317ec6214033998a0ebc7bc4027886e213a00bc03500623112000c001018d002e1698aaf20a500060058e15001635940058027000200cc01c8057002e01043a0807b19e9010607580490a82010202bc1f91f29013e27083d480830b4c0b788f10f1a3f940544033802e002c01380331c6638c40208049803a017471140418a7638d437a82071bbd00ce005808f0002002c71d80411c66002c0198be31c6900ce29d8cb5029600cc21d827104f228b43588cb68083002c0138e30806732d406489b4804f00cc01380010082011401c8a130cbe0dbc309850f00ed011625d90128083009c00580010072284c02e81f91f3a04947b740398016000471d84ab18a100ce000800b004e00cc02280390c26107460a859f0a5e291c76c827916ae010411086f70d9500e602280010016009c033878f0092284c00f8039083a431c60a85af0a5e013c0b280f30135013e5238ec713a63b52024c00b0002009c3c7803302ee184c60a852f0092013c16989d31c45013e3598cb28093019c7cc8f6b196e1d0c016887a808b0004005802700660b441d280491426229c0c287c70f861e347e88044809305dc60a852f00923fdc3e387c30f1a1d447e8815f015e1cfa024c4ab196d011620e8c150a5e05a2020c4cf1fed00e60c58f9880673e940198edd00723e742b08c1480731e3c7b78125142622f465d403385a23fdc3e18fd112fe3e82013c00b19ea009c005805d00fe064c00b4027802e002c0888193095630a200bc00b000238ea005c00b1ac6002c00b803d1c31005e0058017006613cc04f83bf0072009c0168040807300040058017006613cc04f83bf1942325c3f087650846271a019c017001600f400080330072034c7a5403986e600e40168045011100e604f8049192d00ce0058017013e23cc000803d00663d2c7ac8c991a4e050c4a4813b152e10bc016889b058e0b5c05a8390806700cc01c8033005a011604f88f300831f8470b4039805a027c4798f511a5a3cf44a4813b152e10bc7f8878311361754297864701d500ce04f8ca10066325200bc00b007a00040208017193200f401c802d002a3d4c7ac8ab90bee0b5c1c88f57083a24cc50a4039807a3d4c1028d26802f00040058041002e3134016801d007a1d5401c84a71c36098c2fb83891c3d005e0208e21002e13cc1df8c9509e63ce40168ab91046184c17689330ae1005e020804f01ea01141dd8d231e72005c11380db0482108c0d4818d119e23243818ac0808b0eec64a403990261fac05e4033813e17b464b402780160004710400b8016009c019809f008a13cc3338c310072016c2118d5e808b0e340c98ce1183e04ac1dc842319b500ce0058027008200cc0e486671ad630c401c8d5f007f17dc2118d6e807300bc545823c80670104027838d01ea336416982270e52031444d8291051a1edc3da827304ee07d463490a90ed2217c38182370626173419b833500fa0e5c4d68a0d118a043c0d5879d218200e407187d4804f002c0008d70801700f4000803f013e002c0138033026612ac65e4033800200fc00580270956000401f800b004e027c022801d006604ac5108423052501161548045194900ce04f8cbe804f027c01e8175004e007462e802d0fbe1d543d487c7129e131c25382711f6601840954027807a05d402b8015005a1d544098f85077a29d454b84cd085e121c253838b07fa2ad4722400b807e027c01e8001004e002c0998e3c80170b4c4bf87b510be0e5c7fa87af0f461edc408824104da23d43ef827304ee0a340fa81f3215207dc1898045001600747f585f700662e04111829716b621d426687d5012e2b92022c5ed18a5009e000803f013e00f40ba8027003a01144f78c5d005a08143ef81610e921d543d487b70f8e03ac81587b3129e17dc26384a704e2016403281b11c8901666ae8a311ab5009e000803f013e38bc0cd83ed0396009c0958d4b040a331201fc001007e010402c801d1ca60b4c03a828d03ea08e424c802d18ad016603c82d30082016414681f50472087c02f87b680f30eec7c2407585a609bc3e3805f8fbe315a02cc2d304de1ca43e387df19520e94616403f809e010402c801d007e00ce169897f0f6a217c1cb8ff50bee09b4137847304e609dc146803303ea07cc8548767126a0c4c2e6833504460a5c43a87d5037e0714458403f807a017c665803f117a04fc7e0403f807a00fa02fc01d13de17dc72c805f005a1f7c3aa87a90f8e253c26384a704e20186518852680bf04fc66a405980b20b4c4bf87b51fea1edc020826d04de1f7c7fb828d03ea07cc63487030416017c0308cab0d76194410940618396108202fc3bb030501661dd8e2e80af027c62e400b994a32bc095853b0d0a002c1b28512808300f43678353041a19241e48519025a049c030860b14260992005c28f084632b2000c00102260004005805f001600040208f3300f2) (ReplayFast.packedGroup 6 0xf400a879308d6184402b807b0c621c340144057807a00541b6904108d602443c98221045a08c402b893d20de023c7e78053051a1a4c034823912ee21b405b80cd0e6e0b1c13786350f85015e07e803d002a08c403b807903e607fc0444017802e015c0948e3080af015c31380a702fe028402dc20311a222cc3044057814e01c404d865700b6015c09485650d0e01b4055801b01fa24f200dc79902f216f4187801b131a023204dc881014d016e02d8071814e028c00b861701663e3200dc2db011a0ccc19b81f4802f184405380170ca6025200bc017014e08cc11080a10036028c7e7823920de0cbc0e382bb12ee0eb47118a550fd238cc3a1837e802f0f5c00b807100b7028430880a3002a016c055809f0cae15b40f58a25050a1c3404d86f2813f028c00a80a100b602ac0518015120e028c00a80a10c22000c00280a90136023404f863081570b6416d820f03ca01ec14240a381420dc417d819c80b7016c15f4017814202ac69780a3085602c405090a3209e005c34e40ab814202ac056842b016602d405780150046428c82784e1099502d600b8e328167120c058c015015f009448340ad81560f5c05086110c36005469d8125120e0254101906f0152000c32981e506ba0c9c04d84848157184405186310c36005469d81250153241c04a80030dbe1b741a040a38146029e30d801481472a043088025162218c4512870d050902861b588a905f6008a04fc5bf0f31026e318862d08f2267a04bca350c11024e01e808480eb22a425d8074810b009c70a40758712008a035c03d1c75012602488fc801705e4005817080930dc403a4029840641bc0248fce800f0004029809b012e35b40008003000a001c0148025013e0284101906f1f9e0274049832f0e06079403582a305be0d7c24988d10c1219bc0a783c10cea05b431983fd085a28a44cf85d102f215bc04284cd1ae202cc6b340a1800e027c2608da51b7a061c000409f812e27c46b6409d90ce080c352829f03e5026e0bf8000813300941198906812f197c0474093800208b40ef81f116fa07ca047c0010117080c043c08703e5022618f8998810f00040f8832f049208b41ae4085807a36a41bb8d8a81070014029407d82fe02e203dc1ff16560792032c06514cd01e614c829d038d01de01e807582fe005200fc0ed003e018c2a082d700e9013e3938d648087013c0214075813205f40ae85590f1608843fc80d680d709f410881e480cf12b43f140618862389202fc36f0239006e67a801b1c45016e540858109850166201905880a30d54098404b8006059a022c0fd02a100e607f804a806700f4460402780d60002011c051000100760e78000802b008c000400b8b6606ea000c0010e0e00040058015003a1ce2005c001098200040058015006600e4013861b0e8204041ca820d0c9226ec19787030492097412b86090c1601145f48046804f00e40198001006a016407587550ffa186c2fc8f5f004e3d3202cc371072a184c2fa80558cb2011a01cc03300020e5401c8a37002a00d4441882f0eaa17e47a68375156900e60198001002a0e542fc8047027e00e47a9404986be0212022c52902b6055c2f785c2806700cc000800b0bf20114106864913760cbc12485fb04ba2fa47284045806a1d443e387a90c92186c28b828d0c8a3f1a020c1891c8900ce0208033000223a421b85f91c8e00d43aa83751585010600a800b000201041388035008a02842fc816b14421c247c2404590321ea43e385170e61010601a879f149d00ce0208001103217e43e387a90c26145c01940418002002c020861306de00d4022806d0bf2391c055869e808b20642fc8e471bf204941688a1300aa33ea020c001002a1ce2019c9311c9d005602e800b8016005418b8000801700040058aaa802f0dc4058400b8092011400b8001001600cc02c80350eaa0f5c08085f90081016621b8101006a1b344504033808a002c00b8001006a00cc47480350eaa17e43f58e2900b2315a019c65502020af425d88a1214614bc72282d311d5002e000804500161dcc0198035086e3fc429d8942806700d421b8ab507fa3fc429789a315020b1c112400b8002011400b805b001600d43aa881900661f1c3f5805f1ee232f47d689d705a617ec253826d017e3eaa02fc36f0c26143c08d405786de159434382fb064900ce1788e3c801720643e380350eaa1fac02b805f00160e540198f79028a259c32885051081017e02b88190f8e00d41b786130a1e002c0f140578bf220643e380350eaa1fac40986530e120afc30884a7091214bc4d18469058e09b4138867d0a4a017c02b8f7280bf01b4236835080b7000402285f90992016c09f8e3e80b70e542fd81ed034a0e9403d8d54808b01240008843008901661d785610202275c1be84a707fa1112024c4c1000101163cb800080733d6c12d8f38802f00045558017008a00e41ed4045802e00546244039802e005400880010072011402483651682314c1fe843704ce0f72024c01518a60654072404585a2005462c8ff70f863f444bf8c568073005400c803900920d940228c20809300e417883650022045c03384172026202439584bf01f218ec130403985a2005400e8c591fee1f0c7e8897f19520e9408b40178002012433080490002005c02c8039076d01661db8031187a))) (q (q (ReplayFast.packedGroup 6 0xa7c0044019803a0064017802d1abe00fc6b54019803e1d444788018803f0004426801480330074003802d003200a4510801f004e0bc400b8dfb12d237c2014c03b002200ac03d8080803f1d5451088130fd639147178e5304ea184c2fb8e57003e396200cc83f055200a4717801900b233fa014c01900510076000836d00760054037801d005e3f3c8378239051a23d4168818700620da401480268063394c6f585f708463962014c01708d637c467680671bf5009e6fa80291c8900760008015030e00041b6801500de209c3a888f1003a33b400b8cfe803b00041b6801500de209c268875111e21d5400e8df1005238ba00ec94f00b2010200cc00101320052007c001002a1a5c0118203003200c401d85f9003a41bc7e7834d051a08e43a887b7043608840f28271149e003c79c40238002027400a401d800201c200cc0010bf200540bf8c56801f00047a9825b1eb50026101890700a2079412481e0800b168c2d586d8800300f40028023000200240424005800a00f40078e14800b003c30d803d006e05fc029800f007a186c0088019006a00140034019801e002401e861b05a632ec101906f051a01e40f28271149e00b401a8006800b02340168187197500060028000801f003c0138099007a015401380330bf205fc00e861b007a326c69483af008e017c1018f4d00860464297906f00320182019c883003b00cc0e7803d003a008c01380050012385201bca4720c900161b88039000a0242007c027001e001c01a800920de0a347e7823900a605fc1958203007a01e40f2827104d61f0c7e8859914d100d6004906f053a014c012800302fe22a456881ad06c2020c2a5803508a601cc026852d12ed00d601e815900ae248a007c009004e41bc14e828d00a600441018fcf014a00d41248257001d00260048027013200dc004802702fe22a441340378c360024013820300ee00dc8378a21051a17ec17485e9053e071c007c79b03c9002600488a9007a388c0078077007a0dc4024804b086230a401781a30f8e013c68682d116be350451082fb1a85013e03b802f001e00f451080171a85012e0bf800880930264004c009029100660ab81588027091412380dc801f186c0048077007a01ac16981870fde321c006c02f00262882004c00d039e002401e837113e2229a004c01d0012003c01e8019032638ea00cc06b007a33d400e8009001e01dc01e8049106a3142006c00900ee00f40068019052201ac13687c70f7e1f0c3d18fd1003a2444545823903e207dc42d8d2f0092328a00cc00d05a601aa007c03d06e2004403f8063001d0036006837113e10036004801d007a0dc40068019044e0a4412581930ece0b1c14689a71db23e940258004801b00f471b8009039e00741b8800d051a07cc0fa81f70472013c0318049001e01f40ec87a50f4e3f447fa85991fee0b1c169806b0456012c075404f807a00741b8807f03b21e943d38fd11fea16647fb8d0d058e0b4c002804b1a85003600481cf003a00f4006804900fe15fc0fb81f1014e08e43918d42801b003403b803d06e201740278c2880bb186452e4009803a01dc01e80750012024c0fb81f103e608e4146809500ba044404b8a2f1851025e2bb8777005e32da04ac1cf00ea00f41c3409380ea073c01e8387003a002403a8077007a017408884911852089c0e987a91516035465b4077812605fc04d809500ee025c0188a210c363a8a04bc097029a01da04bc09b012e025403b82c31441026e2fc8076812f0dc417d8ea2812b024c04a817f0861025604a880f00ed02564548093804e01da048c5b107420002047c4311c4502363a68ff50ea61262044c3ab16b6022422b4005800a41da044c005071d0196002806480170014005404f800a013a021c0050085021e00287368107001421e407d800a0cb2039c00500e501ee002882080df00147fc4049800a0122030c0050949003e002800e80b700140bc404583fe025a015c03b00c1000603e8000803f0db4287401b80d20112006c0a5003900264b58005800a00ac004805b007a00145d84009839e029c01581cf004e01ac0e7802b0202006c00683d701d601bc2a08009039e009c080803d0d92291c09c800119ea23c400f81a318a101be00d81cf0002009c015803d0012388c4788075151638dc62881bd003e33d2006c00d0056073c01186590bea009c01e86131c61006e01581cf01250026002800901fe006a004c083004e01bc03d8027001101ee740803d002901de01e8dde80df01bc4a48dde80e322a400a4033807a22a438a4009824a0024002807100662722038ce77007a39d2037c00500b7014c013402b8106005200dc0530029005e02d80170142184405382e720ce411c47c817f072a00ac218825a802f005c02d80a10c22029c04c820305ce411c833806f0d0e006c225808680df384c4b98bcb00de011c0338f6080df17dc03780671eb5016e30880a700b6005c173861b208e2eca02dc0a70c220b9c30d90470235015e326847111a1006e30880950ca6015c04c820302fe02842b2868702520f9c02d862703ce07940028b2b03c2187c00d406d837617440cc4057845a01460fe835c802f005c014c03d002a015c041803d002a1e4c235836d01420194101906f011e1a4c03487871456182440e842d0c4e014403d802880af) (ReplayFast.packedGroup 4 0x8c00e8fcf002609fc173817f051a014c0018239151a187c183802700360d2c17d8431000a016c29780090002098c6ed802f05923862002c00100322ffc0148e771cf6001473f4029805e070c71040199bde080c0c38019005e399a00dcfcf04720a34150801b13122ffc5b8402780123132011c20303ca00747e78247038d00760bf8d7b00020aec4bb81ff056a07940228fcf075a189411c82210862086c3db87e900120dfc253868304c5004602980110406007483740218012384a006c34f04063f3c8378329064e003416f400b810e01b4005401f80be134412487030c9e08b433781e4801f003c00f4005895a14fc28a82d715520b241d983b111c24134406802d005e1cd437c8fd110ba1cfc00283210a15007e0048e14803b07c414682390033293c3a882710f6e0c540f2400d84620792004c0010012003400a82430042014c6278c5718aa00942fb8c2118b6008c0c38c5918ba019c2988c52801b000400a800f02fe3142004c001002a22a40008015001e00247198e271c8e17dc725842300a6378c012802f19f201640068e3d0a623932004c0010076005400780191c6a388c04782e7040617dc71c80230f721d0c6ef82cd005e0024037806919ea07743aa8b9d1c610026000800f1c6a17dc71c8023002a35944ad822120de)) (q (ReplayFast.packedGroup 2 0x3afa006c00118a9002e01680111a4d0026004800680070db4032801700050026004836d00ca005c0bf801b0007014c7e7800d00060cbc381800b010e04bc044400982fe00242188c4d1bde00b44b487511c3a1edc2358e210dfa386a00dc2031f9e0cbc00f4019805a0042009d06f018d0016063802120de) (q (ReplayFast.packedGroup 1 0x14063802102fe00240018053004a30ac0058ce28007000c32f808a800700040bf8431001200340038019005a3d542358f5900363d2c00184030fb2) (ReplayFast.packedGroup 0 0x6000400a4003839e003c0018243018d000e00780010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30818 : (runProg 6 (evenMask 217) (s30818,get4 s30818 0) p30818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h116 h118 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s30818 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3675,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u83 Z1018 83),Z5422,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1929,(R Z6638 u119 119),Z1929,Z1929⟩,⟨(R u116 Z2672 116),(R (R (R Z7204 u10 10) u74 74) u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z276,Z4212,Z276,Z276⟩,⟨(R (R Z1354 u74 74) u89 89),Z5745,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),Z6792,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2997 u114 114),Z7353,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z4916,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1548 96),Z6044,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2239,Z6917,Z2239,Z2239⟩,⟨(R Z3180 u54 54),(R Z7521 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z680,Z5143,Z680,Z680⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6336 u119 119),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z7066,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,(R Z7763 u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5536,Z1095,Z1095⟩,⟨Z1963,(R (R Z6714 u10 10) u74 74),Z1963,Z1963⟩,⟨(R u118 Z2770 118),(R (R (R Z7247 u10 10) u74 74) u89 89),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z298,Z4751,Z298,Z298⟩,⟨(R u83 Z1406 83),Z5836,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2133,(R Z6838 u89 89),Z2133,Z2133⟩,⟨Z3032,(R Z7393 u119 119),Z3032,Z3032⟩⟩,⟨⟨Z542,Z5005,Z542,Z542⟩,⟨(R u32 Z1580 32),Z6112,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),Z6958,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,Z7544,Z3235,Z3235⟩⟩,⟨⟨Z737,Z5186,Z737,Z737⟩,⟨(R Z1787 u33 33),Z6396,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2404 48),Z7094,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3467,(R Z7793 u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3831,Z158,Z158⟩,⟨(R u21 Z1164 21),Z5585,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1999,Z6745,Z1999,Z1999⟩,⟨(R u51 Z2805 51),(R (R Z7269 u10 10) u74 74),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z334,Z4783,Z334,Z334⟩,⟨(R u96 Z1456 96),(R (R Z5887 u10 10) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,Z6860,Z2183,Z2183⟩,⟨(R u116 Z3087 116),(R (R Z7440 u89 89) u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z590,Z5059,Z590,Z590⟩,⟨(R u32 Z1632 32),(R (R Z6180 u10 10) u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2315,Z7007,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7698 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5240,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1850 116),Z6558,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2456 48),(R Z7148 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3555,Z7831,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3871,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),Z5692,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z6765,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,(R Z7303 u119 119),Z2958,Z2958⟩⟩,⟨⟨Z360,Z4867,Z360,Z360⟩,⟨(R Z1515 u89 89),Z5993,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2218,Z6893,Z2218,Z2218⟩,⟨Z3141,(R Z7470 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z645,Z5100,Z645,Z645⟩,⟨(R u96 Z1654 96),(R (R Z6226 u10 10) u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2339,(R (R Z7039 u10 10) u74 74),Z2339,Z2339⟩,⟨Z3339,(R Z7730 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z923,Z5287,Z923,Z923⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6594,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2480 112),(R (R Z7180 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3697,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u83 Z1023 83),Z5455,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R Z1948 u54 54),Z6648,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7208 u10 10) u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z285,Z4512,Z285,Z285⟩,⟨(R (R Z1358 u74 74) u89 89),Z5785,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6798,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z7362,Z3005,Z3005⟩⟩,⟨⟨Z518,Z4927,Z518,Z518⟩,⟨(R u96 Z1558 96),Z6068,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6932,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u118 Z3189 118),(R Z7527 u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z697 u10 10),Z5147,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1756,Z6346,Z1756,Z1756⟩,⟨(R u112 Z2376 112),Z7073,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3445,Z7767,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1103 21),Z5558,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u118 Z1969 118),Z6722,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2780 118),(R (R (R Z7253 u10 10) u74 74) u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z308,Z4760,Z308,Z308⟩,⟨(R u32 Z1420 32),Z5855,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2138,(R Z6844 u119 119),Z2138,Z2138⟩,⟨(R Z3046 u115 115),(R Z7400 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z550,Z5014,Z550,Z550⟩,⟨(R u96 Z1600 96),Z6134,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),(R (R Z6988 u89 89) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3258 u119 119),Z7551,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z748,Z5197,Z748,Z748⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6502 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2410 48),(R Z7121 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3495,Z7800,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z180,Z3849,Z180,Z180⟩,⟨(R (R Z1198 u85 85) u119 119),Z5602,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2014,(R (R Z6749 u10 10) u74 74),Z2014,Z2014⟩,⟨(R Z2865 u52 52),(R (R Z7275 u10 10) u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z341,Z4812,Z341,Z341⟩,⟨(R u21 Z1474 21),Z5954,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2187 u74 74),Z6866,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3105,Z7445,Z3105,Z3105⟩⟩,⟨⟨(R Z613 u74 74),Z5065,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1642 32),(R (R Z6197 u10 10) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2327,Z7014,Z2327,Z2327⟩,⟨Z3321,(R Z7704 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5258,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1854 116),Z6566,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2465 48),Z7156,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3561,(R Z7851 u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3875,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5707,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2047 48),Z6772,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7312,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4882,Z378,Z378⟩,⟨(R u32 Z1520 32),Z6002,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2226,Z6899,Z2226,Z2226⟩,⟨Z3151,(R Z7483 u119 119),Z3151,Z3151⟩⟩,⟨⟨Z657,Z5110,Z657,Z657⟩,⟨(R u96 Z1658 96),Z6236,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2343,(R (R Z7046 u10 10) u74 74),Z2343,Z2343⟩,⟨Z3378,(R Z7737 u119 119),Z3378,Z3378⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5291,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1905,Z6600,Z1905,Z1905⟩,⟨(R u112 Z2484 112),(R (R Z7186 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨Z35,Z3704,Z35,Z35⟩,⟨(R u116 Z1030 116),Z5484,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1954,(R Z6691 u119 119),Z1954,Z1954⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7214 u10 10) u74 74),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z290,Z4644,Z290,Z290⟩,⟨Z1372,Z5813,Z1372,Z1372⟩,⟨Z2116,Z6804,Z2116,Z2116⟩,⟨(R u51 Z3016 51),Z7368,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z530,Z4965,Z530,Z530⟩,⟨Z1570,Z6076,Z1570,Z1570⟩,⟨(R u48 Z2255 48),Z6943,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3202 118),Z7532,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z717,Z5164,Z717,Z717⟩,⟨(R Z1762 u114 114),Z6365,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2386 112),Z7081,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7773,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u118 Z1139 118),Z5564,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1981,(R (R Z6731 u10 10) u74 74),Z1981,Z1981⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7257 u10 10) u74 74),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z318,Z4773,Z318,Z318⟩,⟨(R u32 Z1431 32),Z5864,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),Z6848,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3051 u115 115),Z7404,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z559 u67 67),Z5020,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1604 96),(R Z6156 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2302,Z6993,Z2302,Z2302⟩,⟨Z3264,Z7566,Z3264,Z3264⟩⟩,⟨⟨Z765,Z5217,Z765,Z765⟩,⟨Z1831,(R (R Z6520 u89 89) u119 119),Z1831,Z1831⟩,⟨(R u112 Z2430 112),Z7129,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3519,(R Z7813 u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨(R u32 Z1215 32),Z5631,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),(R (R Z6755 u10 10) u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 Z2921 113),(R (R (R Z7288 u10 10) u74 74) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4849,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1483 21),(R (R Z5964 u10 10) u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2202,(R Z6880 u119 119),Z2202,Z2202⟩,⟨Z3121,Z7452,Z3121,Z3121⟩⟩,⟨⟨Z618,Z5070,Z618,Z618⟩,⟨(R u96 Z1646 96),(R (R Z6202 u10 10) u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2331,Z7021,Z2331,Z2331⟩,⟨Z3325,(R Z7711 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z894,Z5263,Z894,Z894⟩,⟨(R u116 Z1863 116),Z6571,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2472 112),Z7170,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3579⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1307,Z5727,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6778,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2979,Z7319,Z2979,Z2979⟩⟩,⟨⟨Z391,Z4900,Z391,Z391⟩,⟨(R u32 Z1530 32),Z6022,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2231,(R (R (R Z6906 u10 10) u74 74) u89 89),Z2231,Z2231⟩,⟨Z3155,Z7487,Z3155,Z3155⟩⟩,⟨⟨Z665,Z5122,Z665,Z665⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6290,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2347,(R (R Z7052 u10 10) u74 74),Z2347,Z2347⟩,⟨Z3392,Z7741,Z3392,Z3392⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5304,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1912,(R Z6616 u119 119),Z1912,Z1912⟩,⟨(R u113 Z2516 113),(R (R Z7192 u10 10) u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5507,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u118 Z1958 118),Z6704,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2763 118),(R (R (R Z7241 u10 10) u74 74) u89 89),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z294,Z4736,Z294,Z294⟩,⟨(R u83 Z1394 83),Z5827,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2125,(R Z6832 u89 89),Z2125,Z2125⟩,⟨Z3026,(R Z7379 u119 119),Z3026,Z3026⟩⟩,⟨⟨(R Z534 u9 9),Z4984,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1576 32),(R (R Z6102 u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2266,Z6950,Z2266,Z2266⟩,⟨Z3222,Z7538,Z3222,Z3222⟩⟩,⟨⟨(R Z723 u74 74),Z5182,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u51 Z1775 51),(R Z6386 u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2390 112),Z7087,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,Z7779,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3827,(R Z113 u19 19),(R Z113 u19 19)⟩,⟨Z1148,Z5579,Z1148,Z1148⟩,⟨Z1992,Z6738,Z1992,Z1992⟩,⟨Z2795,(R (R Z7263 u10 10) u74 74),Z2795,Z2795⟩⟩,⟨⟨(R Z323 u5 5),Z4779,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1445 96),Z5871,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,Z6854,Z2168,Z2168⟩,⟨(R Z3078 u52 52),Z7410,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z564 u67 67),Z5055,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1608 96),(R (R Z6172 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2311,Z7001,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7693 u89 89) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z774,Z5232,Z774,Z774⟩,⟨Z1845,Z6538,Z1845,Z1845⟩,⟨(R u112 Z2434 112),Z7136,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3525,Z7817,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3866,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1232 96),Z5662,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2028 u119 119),(R (R Z6761 u10 10) u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2933 113),(R (R Z7292 u10 10) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z353,Z4858,Z353,Z353⟩,⟨Z1502,Z5976,Z1502,Z1502⟩,⟨Z2208,(R (R Z6884 u10 10) u74 74),Z2208,Z2208⟩,⟨(R (R Z3131 u53 53) u57 57),Z7458,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z634,Z5083,Z634,Z634⟩,⟨(R u96 Z1650 96),(R (R (R Z6218 u10 10) u74 74) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2335,Z7034,Z2335,Z2335⟩,⟨Z3331,(R Z7717 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5267,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1873,(R Z6586 u119 119),Z1873,Z1873⟩,⟨(R u112 Z2476 112),(R (R Z7174 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩⟩,⟨⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1316,Z5738,Z1316,Z1316⟩,⟨(R u112 Z2070 112),Z6786,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,(R (R Z7349 u89 89) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z404,Z4906,Z404,Z404⟩,⟨(R u32 Z1534 32),(R (R Z6036 u10 10) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2235,(R (R Z6910 u10 10) u74 74),Z2235,Z2235⟩,⟨Z3164,(R Z7514 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z669,Z5138,Z669,Z669⟩,⟨Z1730,Z6310,Z1730,Z1730⟩,⟨(R u48 Z2352 48),Z7058,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,Z7747,Z3397,Z3397⟩⟩,⟨⟨Z1001,Z5362,Z1001,Z1001⟩,⟨Z1922,Z6623,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R (R Z7198 u10 10) u74 74) u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u83 Z1019 83) 116),Z5423,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1931,(R Z6640 u119 119),Z1931,Z1931⟩,⟨(R u116 Z2673 116),(R (R Z7205 u10 10) u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z277,Z4236,Z277,Z277⟩,⟨(R Z1355 u89 89),Z5746,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2083,(R Z6795 u89 89),Z2083,Z2083⟩,⟨(R Z2998 u114 114),Z7354,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4920,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1549 96),Z6046,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2240,Z6925,Z2240,Z2240⟩,⟨Z3181,Z7522,Z3181,Z3181⟩⟩,⟨⟨(R Z693 u10 10),Z5144,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1749,Z6338,Z1749,Z1749⟩,⟨(R u48 Z2363 48),Z7068,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,(R Z7764 u119 119),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1096 21),Z5537,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u118 Z1966 118),Z6717,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2774 118),(R (R Z7248 u10 10) u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z299,Z4754,Z299,Z299⟩,⟨(R Z1409 u89 89),Z5837,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2134,Z6839,Z2134,Z2134⟩,⟨Z3035,(R Z7394 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z544,Z5006,Z544,Z544⟩,⟨(R u32 Z1581 32),Z6114,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R Z6982 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3236,Z7545,Z3236,Z3236⟩⟩,⟨⟨Z739,Z5189,Z739,Z739⟩,⟨Z1796,Z6400,Z1796,Z1796⟩,⟨(R u48 Z2405 48),(R Z7118 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3488,Z7794,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3832,Z159,Z159⟩,⟨(R Z1173 u19 19),Z5586,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2004,Z6746,Z2004,Z2004⟩,⟨(R u51 Z2806 51),(R (R Z7270 u10 10) u74 74),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z335,Z4799,Z335,Z335⟩,⟨(R u96 Z1457 96),(R Z5938 u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2184 u74 74),Z6861,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u116 Z3092 116),(R Z7442 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z591 u10 10),Z5062,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1633 32),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2319,Z7008,Z2319,Z2319⟩,⟨Z3317,(R (R Z7701 u89 89) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5242,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1851,Z6560,Z1851,Z1851⟩,⟨(R u48 Z2457 48),Z7149,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3557,Z7832,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3872,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),Z5700,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R Z6768 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z7304,Z2959,Z2959⟩⟩,⟨⟨Z365,Z4868,Z365,Z365⟩,⟨(R Z1516 u85 85),Z5994,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2223,Z6894,Z2223,Z2223⟩,⟨Z3145,Z7471,Z3145,Z3145⟩⟩,⟨⟨Z650,Z5104,Z650,Z650⟩,⟨(R u96 Z1655 96),(R (R Z6228 u10 10) u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2340,(R (R (R Z7042 u10 10) u74 74) u89 89),Z2340,Z2340⟩,⟨Z3341,(R Z7732 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z926,Z5288,Z926,Z926⟩,⟨Z1899,Z6596,Z1899,Z1899⟩,⟨(R u112 Z2481 112),(R (R Z7181 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3699,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u83 Z1024 83) 116),Z5459,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨(R Z1950 u54 54),Z6650,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R (R Z7211 u10 10) u74 74) u119 119),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z286,Z4524,Z286,Z286⟩,⟨(R Z1359 u74 74),Z5788,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6799,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z7363,Z3006,Z3006⟩⟩,⟨⟨Z519,Z4929,Z519,Z519⟩,⟨(R u96 Z1559 96),Z6070,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),(R Z6935 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3192 118),Z7529,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z705,Z5152,Z705,Z705⟩,⟨(R Z1759 u114 114),Z6348,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2377 112),Z7075,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3446,Z7768,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3761,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1121 u54 54),Z5561,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1970 118),Z6724,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7254 u10 10) u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z309,Z4763,Z309,Z309⟩,⟨(R u32 Z1425 32),Z5859,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2141,Z6845,Z2141,Z2141⟩,⟨(R Z3047 u115 115),Z7401,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z551,Z5015,Z551,Z551⟩,⟨(R u96 Z1601 96),Z6136,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),(R Z6990 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3260,(R Z7561 u119 119),Z3260,Z3260⟩⟩,⟨⟨Z749,Z5203,Z749,Z749⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6504 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2411 48),(R (R Z7124 u89 89) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3496,Z7801,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,⟨(R u32 Z1203 32),Z5603,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2016,(R (R Z6750 u10 10) u74 74),Z2016,Z2016⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7276 u10 10) u74 74),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z342,Z4817,Z342,Z342⟩,⟨Z1476,Z5956,Z1476,Z1476⟩,⟨(R Z2188 u74 74),Z6868,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3108,Z7446,Z3108,Z3108⟩⟩,⟨⟨(R Z614 u74 74),Z5067,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1643 96),(R (R Z6198 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2328,Z7015,Z2328,Z2328⟩,⟨Z3322,(R Z7705 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5259,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1856 116),Z6568,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2466 48),(R Z7167 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3564,Z7852,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3876,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5712,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),(R Z6775 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7313,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z4895,Z379,Z379⟩,⟨(R u32 Z1521 32),Z6004,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2227,Z6900,Z2227,Z2227⟩,⟨Z3152,(R Z7484 u119 119),Z3152,Z3152⟩⟩,⟨⟨Z658,Z5114,Z658,Z658⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2344,(R (R (R Z7049 u10 10) u74 74) u119 119),Z2344,Z2344⟩,⟨Z3384,Z7738,Z3384,Z3384⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5293,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1906,Z6602,Z1906,Z1906⟩,⟨(R u112 Z2485 112),(R (R Z7187 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3706,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1031 116),Z5487,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1955,(R Z6692 u119 119),Z1955,Z1955⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R (R Z7238 u10 10) u74 74) u89 89),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z291,Z4720,Z291,Z291⟩,⟨Z1376,Z5815,Z1376,Z1376⟩,⟨Z2119,Z6805,Z2119,Z2119⟩,⟨(R u51 Z3017 51),Z7370,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z531,Z4971,Z531,Z531⟩,⟨Z1572,(R Z6086 u119 119),Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z6944,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u118 Z3204 118),(R Z7535 u119 119),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z719 u74 74),Z5167,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1763 u114 114),Z6367,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2387 112),(R Z7084 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,Z7774,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3787,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u118 Z1140 118),Z5565,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1987,Z6732,Z1987,Z1987⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7258 u10 10) u74 74),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z320,Z4774,Z320,Z320⟩,⟨(R u32 Z1432 32),Z5865,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z6849,Z2164,Z2164⟩,⟨Z3052,(R Z7407 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R Z560 u67 67),Z5028,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1605 96),Z6166,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2305,(R Z6997 u119 119),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7688 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z767,Z5221,Z767,Z767⟩,⟨Z1833,(R Z6528 u89 89),Z1833,Z1833⟩,⟨(R u112 Z2431 112),(R Z7133 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3521,(R Z7814 u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R u32 Z1218 32),Z5649,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R (R Z6756 u10 10) u74 74),Z2025,Z2025⟩,⟨(R u113 Z2924 113),(R (R (R Z7289 u10 10) u74 74) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4850,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u21 Z1484 21),Z5966,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2203,Z6881,Z2203,Z2203⟩,⟨(R (R Z3127 u53 53) u57 57),Z7453,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z621,Z5071,Z621,Z621⟩,⟨(R u96 Z1647 96),(R (R Z6204 u10 10) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2332,(R Z7031 u119 119),Z2332,Z2332⟩,⟨Z3326,(R (R Z7714 u89 89) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R Z904 u17 17),Z5264,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u116 Z1864 116),Z6572,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2473 112),Z7171,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3613⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,⟨Z1309,Z5730,Z1309,Z1309⟩,⟨(R u112 Z2064 112),(R Z6782 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R Z7343 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z392,Z4902,Z392,Z392⟩,⟨(R u32 Z1531 32),Z6026,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,(R (R Z6907 u10 10) u74 74),Z2232,Z2232⟩,⟨Z3156,Z7488,Z3156,Z3156⟩⟩,⟨⟨Z666,Z5127,Z666,Z666⟩,⟨Z1712,Z6293,Z1712,Z1712⟩,⟨(R u48 Z2349 48),Z7053,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3393,(R Z7744 u119 119),Z3393,Z3393⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5305,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1918,Z6618,Z1918,Z1918⟩,⟨(R u113 Z2518 113),(R (R Z7193 u10 10) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5508,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1959,Z6710,Z1959,Z1959⟩,⟨(R u118 Z2764 118),(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z295,Z4741,Z295,Z295⟩,⟨(R u83 Z1395 83),Z5830,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2128,(R (R Z6835 u89 89) u119 119),Z2128,Z2128⟩,⟨Z3028,Z7380,Z3028,Z3028⟩⟩,⟨⟨(R Z538 u9 9),Z5001,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z6104 u10 10) u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),Z6951,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3225,Z7539,Z3225,Z3225⟩⟩,⟨⟨Z724,Z5183,Z724,Z724⟩,⟨(R u51 Z1782 51),(R Z6388 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2401,(R Z7091 u119 119),Z2401,Z2401⟩,⟨Z3462,Z7780,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u21 Z1151 21),Z5580,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1993,Z6740,Z1993,Z1993⟩,⟨Z2796,(R (R Z7264 u10 10) u74 74),Z2796,Z2796⟩⟩,⟨⟨(R Z326 u5 5),Z4780,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1446 96),Z5872,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2170,Z6855,Z2170,Z2170⟩,⟨(R u116 Z3080 116),(R Z7434 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z573,Z5056,Z573,Z573⟩,⟨(R u32 Z1627 32),(R (R Z6174 u10 10) u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2312,Z7002,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7695 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z775,Z5233,Z775,Z775⟩,⟨Z1846,Z6542,Z1846,Z1846⟩,⟨(R u112 Z2435 112),Z7138,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3533,(R Z7827 u119 119),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3868,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1235 96),Z5671,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2029 u119 119),(R (R Z6762 u10 10) u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2936 113),(R Z7296 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z354,Z4861,Z354,Z354⟩,⟨Z1508,(R Z5986 u89 89),Z1508,Z1508⟩,⟨Z2209,Z6885,Z2209,Z2209⟩,⟨Z3132,Z7459,Z3132,Z3132⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5091,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),(R (R (R Z6220 u10 10) u74 74) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2336,Z7035,Z2336,Z2336⟩,⟨Z3333,(R (R Z7727 u89 89) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5272,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6588 u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R (R (R Z7177 u10 10) u74 74) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩⟩,⟨⟨⟨Z267,Z4124,Z267,Z267⟩,⟨(R Z1330 u10 10),Z5742,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2071 112),(R Z6789 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2993 u114 114),(R Z7350 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z405,Z4910,Z405,Z405⟩,⟨(R u32 Z1535 32),Z6038,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,(R (R (R Z6913 u10 10) u74 74) u119 119),Z2236,Z2236⟩,⟨Z3165,(R Z7515 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z670,Z5139,Z670,Z670⟩,⟨(R (R Z1733 u33 33) u50 50),Z6314,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2359 48),Z7061,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,(R Z7750 u119 119),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5368,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1923,Z6624,Z1923,Z1923⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7199 u10 10) u74 74),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1021 83),Z5427,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1937,Z6642,Z1937,Z1937⟩,⟨(R u116 Z2674 116),(R (R Z7206 u10 10) u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z283,Z4392,Z283,Z283⟩,⟨(R (R Z1356 u74 74) u89 89),Z5749,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2084,Z6796,Z2084,Z2084⟩,⟨Z2999,(R Z7358 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z512,Z4923,Z512,Z512⟩,⟨(R u96 Z1556 96),(R Z6058 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2241,(R Z6928 u119 119),Z2241,Z2241⟩,⟨(R Z3182 u54 54),Z7523,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z694 u10 10),Z5145,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1751,Z6342,Z1751,Z1751⟩,⟨(R u48 Z2364 48),(R Z7071 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R Z7765 u119 119),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1098 21),Z5538,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u118 Z1967 118),(R Z6720 u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2775 118),(R (R Z7249 u10 10) u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z300,Z4757,Z300,Z300⟩,⟨(R u32 Z1414 32),Z5849,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2135,Z6840,Z2135,Z2135⟩,⟨Z3041,Z7395,Z3041,Z3041⟩⟩,⟨⟨Z545,Z5007,Z545,Z545⟩,⟨(R u32 Z1582 32),(R Z6126 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R Z6983 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3249,(R Z7548 u119 119),Z3249,Z3249⟩⟩,⟨⟨Z740,Z5191,Z740,Z740⟩,⟨(R Z1812 u115 115),(R Z6494 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2407 48),(R Z7119 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,Z7795,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z161,Z3842,Z161,Z161⟩,⟨(R u83 Z1180 83),Z5587,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2007,Z6747,Z2007,Z2007⟩,⟨Z2807,(R (R Z7271 u10 10) u74 74),Z2807,Z2807⟩⟩,⟨⟨Z336,Z4802,Z336,Z336⟩,⟨(R u96 Z1458 96),Z5943,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2185 u74 74),Z6862,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u116 Z3093 116),(R Z7443 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z600,Z5063,Z600,Z600⟩,⟨(R u32 Z1636 32),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2320,(R Z7012 u119 119),Z2320,Z2320⟩,⟨Z3318,(R Z7702 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5247,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1852 116),Z6562,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2461 48),Z7150,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3559,(R Z7849 u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1247 96),Z5704,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z6769,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z7305,Z2962,Z2962⟩⟩,⟨⟨Z366,Z4875,Z366,Z366⟩,⟨(R (R Z1517 u85 85) u89 89),Z5997,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2224,(R Z6897 u119 119),Z2224,Z2224⟩,⟨Z3147,Z7472,Z3147,Z3147⟩⟩,⟨⟨Z651,Z5106,Z651,Z651⟩,⟨(R u96 Z1656 96),(R (R Z6230 u10 10) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2341,(R (R Z7044 u10 10) u74 74),Z2341,Z2341⟩,⟨Z3343,Z7733,Z3343,Z3343⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5289,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1900,Z6597,Z1900,Z1900⟩,⟨(R u112 Z2482 112),(R (R (R Z7184 u10 10) u74 74) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u83 Z1025 83) 116),Z5463,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z1951,Z6652,Z1951,Z1951⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7212 u10 10) u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z287,Z4536,Z287,Z287⟩,⟨Z1360,Z5795,Z1360,Z1360⟩,⟨Z2110,(R Z6802 u119 119),Z2110,Z2110⟩,⟨(R u51 Z3007 51),(R Z7366 u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z522,Z4932,Z522,Z522⟩,⟨(R u96 Z1560 96),Z6072,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z6937,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3193 118),Z7530,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z706,Z5157,Z706,Z706⟩,⟨Z1760,Z6362,Z1760,Z1760⟩,⟨(R u112 Z2378 112),(R Z7078 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3447,Z7769,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 Z1134 118),Z5562,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1972,(R Z6727 u119 119),Z1972,Z1972⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7255 u10 10) u74 74),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z310,Z4767,Z310,Z310⟩,⟨(R u32 Z1426 32),Z5862,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,Z6846,Z2144,Z2144⟩,⟨(R Z3049 u115 115),Z7402,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z554,Z5016,Z554,Z554⟩,⟨(R u96 Z1602 96),Z6138,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),(R Z6991 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3261 u119 119),(R Z7562 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z761,Z5211,Z761,Z761⟩,⟨Z1818,(R Z6506 u89 89),Z1818,Z1818⟩,⟨(R u112 Z2428 112),(R Z7126 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3514,Z7802,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z182,Z3858,Z182,Z182⟩,⟨(R u32 Z1209 32),Z5607,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,(R (R (R Z6753 u10 10) u74 74) u89 89),Z2018,Z2018⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z7277 u10 10) u74 74),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z346,Z4823,Z346,Z346⟩,⟨(R u21 Z1477 21),Z5958,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2189,(R Z6878 u119 119),Z2189,Z2189⟩,⟨Z3109,(R Z7449 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z616,Z5068,Z616,Z616⟩,⟨(R u96 Z1644 96),(R (R Z6199 u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2329,(R Z7018 u119 119),Z2329,Z2329⟩,⟨Z3323,(R (R Z7708 u89 89) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5261,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1858 116),Z6569,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2468 48),(R Z7168 u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3877,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5720,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z6776,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7316 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z380,Z4896,Z380,Z380⟩,⟨(R u32 Z1522 32),(R Z6014 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,(R (R Z6902 u10 10) u74 74),Z2229,Z2229⟩,⟨Z3153,(R Z7485 u119 119),Z3153,Z3153⟩⟩,⟨⟨Z659,Z5116,Z659,Z659⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6266,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2345,(R (R Z7050 u10 10) u74 74),Z2345,Z2345⟩,⟨Z3385,Z7739,Z3385,Z3385⟩⟩,⟨⟨(R u83 Z967 83),Z5298,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1907,Z6604,Z1907,Z1907⟩,⟨(R u112 Z2487 112),(R (R Z7188 u10 10) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1044 21),Z5502,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u118 Z1956 118),(R Z6696 u119 119),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2724 113),(R (R (R Z7239 u10 10) u74 74) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z292,Z4732,Z292,Z292⟩,⟨(R Z1382 u19 19),Z5816,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2121,(R Z6829 u89 89),Z2121,Z2121⟩,⟨Z3018,(R Z7373 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z532,Z4980,Z532,Z532⟩,⟨(R u32 Z1573 32),(R Z6088 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z6945,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,Z7536,Z3207,Z3207⟩⟩,⟨⟨(R Z720 u74 74),Z5173,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1765,Z6368,Z1765,Z1765⟩,⟨(R u112 Z2388 112),Z7085,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,Z7775,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u118 Z1141 118),Z5577,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1989,Z6734,Z1989,Z1989⟩,⟨(R u51 Z2792 51),(R (R (R Z7261 u10 10) u74 74) u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R Z321 u5 5),Z4775,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1440 96),Z5867,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2165,(R Z6852 u119 119),Z2165,Z2165⟩,⟨Z3075,Z7408,Z3075,Z3075⟩⟩,⟨⟨(R Z562 u67 67),Z5046,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1606 96),Z6168,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,Z6999,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7689 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z772,Z5227,Z772,Z772⟩,⟨(R Z1843 u52 52),(R Z6532 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2432 112),Z7134,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3522,Z7815,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,⟨(R u32 Z1221 32),Z5652,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2026 u119 119),(R (R Z6757 u10 10) u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2927 113),(R (R Z7290 u10 10) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4853,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1485,Z5970,Z1485,Z1485⟩,⟨Z2204,Z6882,Z2204,Z2204⟩,⟨(R Z3128 u57 57),Z7454,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z622,Z5072,Z622,Z622⟩,⟨(R u96 Z1648 96),(R (R Z6206 u10 10) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2333,(R Z7032 u119 119),Z2333,Z2333⟩,⟨Z3327,(R Z7715 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5265,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1866,Z6574,Z1866,Z1866⟩,⟨(R u112 Z2474 112),Z7172,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩⟩,⟨⟨⟨Z262,Z3881,Z262,Z262⟩,⟨Z1311,Z5731,Z1311,Z1311⟩,⟨(R u112 Z2065 112),Z6783,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,(R Z7344 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z401,Z4903,Z401,Z401⟩,⟨(R u32 Z1532 32),Z6030,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2233,(R (R Z6908 u10 10) u74 74),Z2233,Z2233⟩,⟨Z3157,(R Z7512 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z667,Z5133,Z667,Z667⟩,⟨Z1723,Z6295,Z1723,Z1723⟩,⟨(R u48 Z2350 48),Z7054,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,Z7745,Z3394,Z3394⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5306,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1919,Z6621,Z1919,Z1919⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R Z7194 u10 10) u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3725,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5520,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u118 Z1960 118),Z6712,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2768 118),(R (R (R Z7245 u10 10) u74 74) u89 89),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z296,Z4745,Z296,Z296⟩,⟨(R u83 Z1403 83),Z5831,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2130,(R Z6836 u89 89),Z2130,Z2130⟩,⟨Z3029,Z7382,Z3029,Z3029⟩⟩,⟨⟨Z539,Z5002,Z539,Z539⟩,⟨(R u32 Z1578 32),Z6106,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),Z6956,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3228,(R Z7542 u119 119),Z3228,Z3228⟩⟩,⟨⟨Z735,Z5184,Z735,Z735⟩,⟨Z1783,Z6390,Z1783,Z1783⟩,⟨(R u48 Z2402 48),Z7092,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3463,Z7781,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3829,Z146,Z146⟩,⟨(R u21 Z1162 21),Z5582,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1996,Z6741,Z1996,Z1996⟩,⟨Z2797,(R (R Z7265 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z329,Z4781,Z329,Z329⟩,⟨(R u96 Z1450 96),Z5875,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,Z6856,Z2176,Z2176⟩,⟨Z3082,(R Z7435 u89 89),Z3082,Z3082⟩⟩,⟨⟨(R Z586 u10 10),Z5057,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1628 32),(R (R Z6176 u10 10) u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2313,(R Z7005 u119 119),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7696 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z5236,Z777,Z777⟩,⟨(R u116 Z1847 116),(R Z6554 u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2436 112),Z7144,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3540,(R Z7828 u119 119),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3869,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1236 96),Z5681,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),(R (R Z6763 u10 10) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2942 u89 89),Z7298,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z356,Z4862,Z356,Z356⟩,⟨(R (R Z1513 u85 85) u89 89),Z5990,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2214,Z6887,Z2214,Z2214⟩,⟨Z3137,Z7460,Z3137,Z3137⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5094,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),(R (R Z6222 u10 10) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2337,Z7036,Z2337,Z2337⟩,⟨Z3335,(R (R Z7728 u89 89) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z920,Z5277,Z920,Z920⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6590,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),(R (R Z7178 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4148,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1348,Z5743,Z1348,Z1348⟩,⟨(R u112 Z2073 112),Z6790,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2994 u114 114),(R Z7351 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u65 Z443 65),Z4911,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1546 96),Z6040,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2237,(R (R Z6915 u10 10) u74 74),Z2237,Z2237⟩,⟨Z3168,(R (R Z7518 u89 89) u119 119),Z3168,Z3168⟩⟩,⟨⟨Z671,Z5140,Z671,Z671⟩,⟨(R (R Z1735 u33 33) u50 50),Z6320,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),(R Z7064 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3424,Z7752,Z3424,Z3424⟩⟩,⟨⟨(R u83 Z1016 83),Z5414,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1924,Z6626,Z1924,Z1924⟩,⟨(R (R u51 (R Z2600 u19 19) 51) u52 52),(R (R Z7200 u10 10) u74 74),(R (R u51 (R Z2600 u19 19) 51) u52 52),(R (R u51 (R Z2600 u19 19) 51) u52 52)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u83 Z1022 83) 116),Z5430,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1942,Z6646,Z1942,Z1942⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7207 u10 10) u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z284,Z4440,Z284,Z284⟩,⟨(R (R Z1357 u74 74) u89 89),Z5752,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6797,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3004 51),Z7360,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z517,Z4926,Z517,Z517⟩,⟨(R u96 Z1557 96),Z6062,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z6930,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3184 u54 54),Z7524,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z695,Z5146,Z695,Z695⟩,⟨Z1753,Z6344,Z1753,Z1753⟩,⟨(R u112 Z2375 112),Z7072,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3439,Z7766,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1101 21),Z5541,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1968,Z6721,Z1968,Z1968⟩,⟨(R u118 Z2776 118),(R (R Z7250 u10 10) u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z305,Z4758,Z305,Z305⟩,⟨(R u32 Z1419 32),Z5852,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6841,Z2136,Z2136⟩,⟨Z3044,Z7397,Z3044,Z3044⟩⟩,⟨⟨Z548,Z5011,Z548,Z548⟩,⟨(R u96 Z1599 96),Z6130,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z6985 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3253,Z7550,Z3253,Z3253⟩⟩,⟨⟨Z747,Z5192,Z747,Z747⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6496 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2408 48),(R Z7120 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3493,(R Z7799 u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z178,Z3848,Z178,Z178⟩,⟨(R u83 Z1191 83),Z5597,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2010,(R (R Z6748 u10 10) u74 74),Z2010,Z2010⟩,⟨(R Z2864 u54 54),(R (R (R Z7274 u10 10) u74 74) u119 119),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z340,Z4805,Z340,Z340⟩,⟨Z1466,Z5951,Z1466,Z1466⟩,⟨(R Z2186 u74 74),(R Z6865 u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3101,Z7444,Z3101,Z3101⟩⟩,⟨⟨(R Z612 u74 74),Z5064,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1638 32),(R (R Z6194 u10 10) u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2326,Z7013,Z2326,Z2326⟩,⟨Z3319,(R Z7703 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5253,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1853,Z6564,Z1853,Z1853⟩,⟨(R u48 Z2462 48),(R Z7154 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3560,(R Z7850 u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1255,Z5706,Z1255,Z1255⟩,⟨(R u48 Z2045 48),Z6771,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,Z7306,Z2965,Z2965⟩⟩,⟨⟨Z377,Z4880,Z377,Z377⟩,⟨(R (R Z1518 u85 85) u89 89),Z5998,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2225,Z6898,Z2225,Z2225⟩,⟨Z3150,Z7473,Z3150,Z3150⟩⟩,⟨⟨Z652,Z5107,Z652,Z652⟩,⟨(R u96 Z1657 96),(R (R Z6232 u10 10) u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2342,(R (R Z7045 u10 10) u74 74),Z2342,Z2342⟩,⟨Z3375,Z7734,Z3375,Z3375⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5290,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1901,Z6599,Z1901,Z1901⟩,⟨(R u112 Z2483 112),(R (R Z7185 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3703,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u116 Z1028 116),Z5473,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u118 Z1953 118),(R Z6689 u119 119),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7213 u10 10) u74 74),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z289,Z4624,Z289,Z289⟩,⟨Z1363,Z5810,Z1363,Z1363⟩,⟨Z2113,Z6803,Z2113,Z2113⟩,⟨Z3009,Z7367,Z3009,Z3009⟩⟩,⟨⟨Z529,Z4957,Z529,Z529⟩,⟨(R u96 Z1561 96),Z6074,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),(R Z6942 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3201 118),Z7531,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z707,Z5160,Z707,Z707⟩,⟨(R Z1761 u114 114),Z6364,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2385 112),Z7079,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R Z7772 u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u118 Z1137 118),Z5563,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1977,Z6728,Z1977,Z1977⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7256 u10 10) u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z317,Z4769,Z317,Z317⟩,⟨(R u32 Z1430 32),Z5863,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2159 u10 10),Z6847,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3050 u115 115),Z7403,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z557,Z5019,Z557,Z557⟩,⟨(R u96 Z1603 96),Z6142,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,Z6992,Z2295,Z2295⟩,⟨(R Z3262 u119 119),(R Z7563 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z764,Z5213,Z764,Z764⟩,⟨Z1822,(R Z6508 u89 89),Z1822,Z1822⟩,⟨(R u112 Z2429 112),(R Z7127 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3517,(R Z7812 u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z183,Z3859,Z183,Z183⟩,⟨(R u32 Z1210 32),Z5624,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,(R (R Z6754 u10 10) u74 74),Z2021,Z2021⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R (R Z7287 u10 10) u74 74) u119 119),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R Z347 u67 67),Z4825,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1480 21),(R (R Z5962 u10 10) u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2193,(R Z6879 u119 119),Z2193,Z2193⟩,⟨Z3115,Z7451,Z3115,Z3115⟩⟩,⟨⟨(R Z617 u74 74),Z5069,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1645 96),(R (R Z6200 u10 10) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2330,Z7019,Z2330,Z2330⟩,⟨Z3324,(R Z7710 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z883,Z5262,Z883,Z883⟩,⟨(R u116 Z1860 116),Z6570,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2471 48),(R Z7169 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3578⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3878,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5724,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6777,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2976,Z7318,Z2976,Z2976⟩⟩,⟨⟨Z386,Z4897,Z386,Z386⟩,⟨(R u32 Z1523 32),Z6018,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,(R (R Z6903 u10 10) u74 74),Z2230,Z2230⟩,⟨Z3154,Z7486,Z3154,Z3154⟩⟩,⟨⟨Z663,Z5120,Z663,Z663⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6288,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2346,(R (R Z7051 u10 10) u74 74),Z2346,Z2346⟩,⟨Z3388,Z7740,Z3388,Z3388⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5303,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1911,(R Z6614 u119 119),Z1911,Z1911⟩,⟨(R u113 Z2515 113),(R (R (R Z7191 u10 10) u74 74) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5505,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1957,(R Z6700 u119 119),Z1957,Z1957⟩,⟨(R u118 Z2762 118),(R (R (R Z7240 u10 10) u74 74) u89 89),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z293,Z4734,Z293,Z293⟩,⟨(R Z1385 u19 19),Z5825,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2122,(R Z6831 u89 89),Z2122,Z2122⟩,⟨(R u51 Z3019 51),Z7375,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z533 u9 9),Z4981,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1575 32),Z6098,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),Z6949,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,Z7537,Z3211,Z3211⟩⟩,⟨⟨Z721,Z5178,Z721,Z721⟩,⟨(R u51 Z1773 51),Z6370,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2389 112),Z7086,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R Z7778 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1142 u85 85),Z5578,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1990,(R Z6737 u89 89),Z1990,Z1990⟩,⟨(R u51 Z2794 51),(R (R Z7262 u10 10) u74 74),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R Z322 u5 5),Z4778,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1444 96),Z5870,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,Z6853,Z2167,Z2167⟩,⟨(R Z3077 u52 52),Z7409,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z563 u67 67),Z5053,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1607 96),(R (R Z6170 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2308,Z7000,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7690 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z773,Z5231,Z773,Z773⟩,⟨(R Z1844 u52 52),Z6534,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2433 112),Z7135,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3524,Z7816,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,⟨(R u96 Z1229 96),Z5658,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u119 119),(R (R (R Z6760 u10 10) u74 74) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2930 113),(R (R Z7291 u10 10) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4854,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1486 21),Z5974,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2205,Z6883,Z2205,Z2205⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7457 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z628,Z5077,Z628,Z628⟩,⟨(R u96 Z1649 96),(R (R Z6208 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2334,(R Z7033 u119 119),Z2334,Z2334⟩,⟨Z3328,(R Z7716 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5266,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1871,(R Z6585 u119 119),Z1871,Z1871⟩,⟨(R u112 Z2475 112),(R (R Z7173 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩⟩,⟨⟨⟨Z263,Z3884,Z263,Z263⟩,⟨Z1312,Z5733,Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z6784,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,(R Z7346 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z403,Z4904,Z403,Z403⟩,⟨(R u32 Z1533 32),(R (R Z6034 u10 10) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2234,(R (R Z6909 u10 10) u74 74),Z2234,Z2234⟩,⟨Z3158,(R Z7513 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z668,Z5137,Z668,Z668⟩,⟨Z1725,(R Z6308 u89 89),Z1725,Z1725⟩,⟨(R u48 Z2351 48),(R Z7057 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,Z7746,Z3395,Z3395⟩⟩,⟨⟨Z989,Z5309,Z989,Z989⟩,⟨Z1920,Z6622,Z1920,Z1920⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z7195 u10 10) u74 74),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5534,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u118 Z1962 118),Z6713,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2769 118),(R (R (R Z7246 u10 10) u74 74) u89 89),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z297,Z4750,Z297,Z297⟩,⟨(R u83 Z1404 83),Z5834,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2131,(R Z6837 u89 89),Z2131,Z2131⟩,⟨Z3031,(R Z7392 u119 119),Z3031,Z3031⟩⟩,⟨⟨Z541,Z5003,Z541,Z541⟩,⟨(R u32 Z1579 32),Z6110,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),Z6957,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,Z7543,Z3234,Z3234⟩⟩,⟨⟨Z736,Z5185,Z736,Z736⟩,⟨(R u51 Z1785 51),Z6394,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2403 48),Z7093,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,(R Z7791 u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,⟨(R u21 Z1163 21),Z5583,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1997,(R Z6744 u119 119),Z1997,Z1997⟩,⟨(R u51 Z2804 51),(R (R (R Z7268 u10 10) u74 74) u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z330,Z4782,Z330,Z330⟩,⟨(R u96 Z1452 96),Z5879,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,(R Z6859 u119 119),Z2179,Z2179⟩,⟨(R u116 Z3086 116),(R Z7437 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z588 u10 10),Z5058,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1629 32),(R (R Z6178 u10 10) u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2314,Z7006,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7697 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5239,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,(R Z6556 u119 119),Z1848,Z1848⟩,⟨(R u112 Z2437 112),Z7145,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3553,(R Z7829 u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3870,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1238 96),Z5684,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z6764,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z7300,Z2946,Z2946⟩⟩,⟨⟨Z359,Z4863,Z359,Z359⟩,⟨(R (R Z1514 u85 85) u89 89),Z5992,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2217,Z6891,Z2217,Z2217⟩,⟨Z3138,Z7465,Z3138,Z3138⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5097,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z6224 u10 10) u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2338,(R (R Z7037 u10 10) u74 74),Z2338,Z2338⟩,⟨Z3337,(R (R Z7729 u89 89) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z921,Z5280,Z921,Z921⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6593,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2479 112),(R (R Z7179 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4172,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1351,Z5744,Z1351,Z1351⟩,⟨(R u112 Z2074 112),Z6791,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2996 u114 114),(R Z7352 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z4915,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1547 96),Z6042,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2238,(R (R Z6916 u10 10) u74 74),Z2238,Z2238⟩,⟨(R Z3179 u54 54),(R Z7520 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z679,Z5141,Z679,Z679⟩,⟨(R (R Z1736 u33 33) u50 50),Z6324,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z7065,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,Z7753,Z3427,Z3427⟩⟩,⟨⟨(R u83 Z1017 83),Z5417,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1925,Z6628,Z1925,Z1925⟩,⟨(R u116 Z2671 116),(R (R Z7201 u10 10) u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30818 ok30818)
