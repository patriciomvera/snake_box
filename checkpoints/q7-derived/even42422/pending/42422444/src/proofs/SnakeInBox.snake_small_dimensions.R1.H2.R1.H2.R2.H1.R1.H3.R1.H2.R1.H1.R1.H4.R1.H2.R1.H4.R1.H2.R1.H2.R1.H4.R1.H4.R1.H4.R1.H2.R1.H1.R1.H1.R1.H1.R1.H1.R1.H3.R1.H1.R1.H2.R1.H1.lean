import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35455 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3293467) (lf 693631315676971020) (lf 548875)) (node (lf 1368103) (lf 5756068777307456864272) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 8855256897381701435422) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 1318932) (lf 778321) (lf 778321))) (node (node (lf 112711552868493) (lf 3260741) (lf 115458251046926) (lf 112711552868493)) (node (lf 846773498580074636) (lf 8043681215233716191248) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 8043681230626878980140) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1071946878649925665) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678521868309) (lf 3309941) (lf 738675008532152346) (lf 1243039678521868309)) (node (lf 9002857885867424759972) (lf 7896026202248525037592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 9371864826031473524794) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 1157559257941311558) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 900805692213452828) (lf 9224263847445717893170) (lf 1286173)) (node (lf 855787295844221082) (lf 7379517370382741323804) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564270233) (lf 725162012774154252) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099197104318) (lf 7231763262812585050120) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1188972293469110281) (lf 3260709) (lf 9224254819355742208012) (lf 1188972293469110281)) (node (lf 101716168335525) (lf 5829873768000938803216) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 9371864810638310735902) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 1157522970835828758) (lf 1810649) (lf 1810649))) (node (node (lf 25840603750411) (lf 3539277) (lf 747687700647411732) (lf 25840603750411)) (node (lf 8781505959783715618958) (lf 6862891440528599253016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 7600878309163263246382) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 141302814785574) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118209782210711) (lf 3219847) (lf 135250265948186) (lf 118209782210711)) (node (lf 101717107859607) (lf 9371846792941266337816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9371900864724097204300) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 16375513121) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990895282853224602) (lf 1134993975838007326) (lf 135253084520516) (lf 990895282853224602)) (node (lf 12685107357) (lf 9371864809538799108124) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 76973061971980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 97865662087176) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294652502148) (lf 3195179) (lf 9003083041655174840332) (lf 900812294652502148)) (node (lf 8560118009301034107016) (lf 7526983229984559317008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893181639) (lf 7379508369780556333096) (lf 13893181639) (lf 13893181639)) (node (lf 2023663) (lf 738675003700289562) (lf 2023663) (lf 2023663))) (node (node (lf 927828394321764490) (lf 3359067) (lf 1071965570347876372) (lf 927828394321764490)) (node (lf 11879686289) (lf 7822131139562495524888) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 9298086850338686091310) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 17248436274) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507017) (lf 3506559) (lf 9002902910864219226148) (lf 119307280507017)) (node (lf 3825655833) (lf 6862900449926877265948) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 9372081032898448162936) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663316666) (lf 1157560358258262098) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86441664369572614550765582) (lf 1144009971319988270) (lf 1071965570348187718) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 8043537107742221467678) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 801729253887852558) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 134149546344456) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42334217707533) (lf 3391797) (lf 7231862345302922264590) (lf 42334217707533)) (node (lf 1417261) (lf 9371720687753653223440) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 7527082324569524437036) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621220008) (lf 1157562553523453978) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059469) (lf 3342691) (lf 90170020102166) (lf 114908697059469)) (node (lf 1482805) (lf 8043555118842196099096) (lf 1482805) (lf 1482805)) (node (lf 1522263958689046594) (lf 8043618185729653817398) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440148023) (lf 1157559257807093828) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10404369013426366930954) (lf 774702703288090648) (lf 115459861659686) (lf 10404369013426366930954)) (node (lf 16711622809) (lf 7379472334386467536924) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 882794046778015752) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975708) (lf 1157559260625666158) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319069) (lf 1135017065582231619) (lf 16375513196) (lf 1319069)) (node (lf 499761) (lf 7527055295275178770462) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 1098966829294845966) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 675616911396077580) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9463472261) (lf 3473693) (lf 90169349013516) (lf 9463472261)) (node (lf 161631833489447) (lf 6420151563962208682000) (lf 161631833489447) (lf 161631833489447)) (node (lf 1450145) (lf 7527109338470707314718) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 17248878612) (lf 761937) (lf 761937))) (node (node (lf 112711552966797) (lf 3211591) (lf 134149948997646) (lf 112711552966797)) (node (lf 7449468967) (lf 7600977371862391160848) (lf 7449468967) (lf 7449468967)) (node (lf 120960239378572) (lf 9371864818334892130348) (lf 120960239378572) (lf 120960239378572)) (node (lf 62129856700463) (lf 1125990074983677985) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 3277175) (lf 97866870046746) (lf 30238650343447)) (node (lf 1098981675520925860) (lf 7379535382582227583000) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311307530437) (lf 8043735281518988918842) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710125068344) (lf 14093533217) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 33537051025421) (lf 981870486714081308) (lf 130853829984306) (lf 33537051025421)) (node (lf 1126004372998078618) (lf 7527109337371195686940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398278171) (lf 1157515273583230988) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056893) (lf 882780298318872584) (lf 1056893) (lf 1056893)))) (node (node (node (lf 84122371432581) (lf 3211559) (lf 115458116829196) (lf 84122371432581)) (node (lf 128104447402121) (lf 6862891436130552741904) (lf 128104447402121) (lf 128104447402121)) (node (lf 116561924391109) (lf 8043744273325080887326) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 10805755926) (lf 1777873) (lf 1777873))) (node (node (lf 9961593105863934074890) (lf 3490127) (lf 90167201529876) (lf 9961593105863934074890)) (node (lf 3288719377) (lf 7895909108658213191704) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 7527109347266800336942) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13577380161132323012656) (lf 1157555957258895398) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 963870386419859607) (lf 3342715) (lf 91270471270436) (lf 963870386419859607)) (node (lf 100617327796375) (lf 8043744270026546003992) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 9372081008709192351820) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243630683) (lf 17248993398) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 17044242358287) (lf 810742495423397932) (lf 1071964470836559940) (lf 17044242358287)) (node (lf 16980091061) (lf 8855419025868775440412) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051418) (lf 1071945231396356108) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3318163) (lf 882780301003620360) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1812045835) (lf 3326251) (lf 891790796242714638) (lf 1812045835)) (node (lf 3959791627) (lf 8855148803294062952464) (lf 3959791627) (lf 3959791627)) (node (lf 1646665) (lf 7822320299542938452008) (lf 1646665) (lf 1646665)) (node (lf 2023591) (lf 801729254693158938) (lf 2023591) (lf 2023591))) (node (node (lf 1187857) (lf 3375457) (lf 1900564) (lf 1187857)) (node (lf 16174686353) (lf 9150296712871999160344) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 9371909855430677545006) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 1157559256599134258) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7969822190145161576584) (lf 711647910458277904) (lf 130852890460196) (lf 7969822190145161576584)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 17248878625) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 141303217979502) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 927840484519862324) (lf 9224480031222948347974) (lf 122606218043535)) (node (lf 12819292335) (lf 7379472335485979164702) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 891790796242821134) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 127552476512264) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9887797121271134789642) (lf 3359035) (lf 97866064740366) (lf 9887797121271134789642)) (node (lf 7315234853) (lf 7600842263873569800208) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769540) (lf 8043591158634331406380) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255299691) (lf 882795697723179044) (lf 8255299691) (lf 8255299691))) (node (node (lf 97316510998665) (lf 3285391) (lf 9224254824853300346902) (lf 97316510998665)) (node (lf 64325255864341) (lf 9371720692151699734552) (lf 64325255864341) (lf 64325255864341)) (node (lf 119861130461395) (lf 8855364996966898057270) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537855774774) (lf 13288611910) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120407194837147) (lf 900803493190197272) (lf 134151559610406) (lf 120407194837147)) (node (lf 3959840795) (lf 8043555121041219354652) (lf 3959840795) (lf 3959840795)) (node (lf 5973385241) (lf 9127862280) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 1157560360539963508) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 29140078370853) (lf 1080977167783411779) (lf 137454926381166) (lf 29140078370853)) (node (lf 1056825) (lf 8043564129339985739806) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 141297310679060) (lf 14967070935) (lf 14967070935)) (node (lf 3227927) (lf 9395404812) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 13221601413) (lf 3408159) (lf 7231925394598193938444) (lf 13221601413)) (node (lf 100067236446375) (lf 7526956208386795044880) (lf 100067236446375) (lf 100067236446375)) (node (lf 565315) (lf 8043618172535514284062) (lf 565315) (lf 565315)) (node (lf 729121) (lf 135250735710228) (lf 729121) (lf 729121))) (node (node (lf 7527046286980976582794) (lf 3342663) (lf 1071984264193359886) (lf 7527046286980976582794)) (node (lf 91277957943850287122137102) (lf 8043744265628499492880) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104501263) (lf 8043744281021662281772) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734831) (lf 882796797234806822) (lf 17114734831) (lf 17114734831))) (node (node (lf 1252030385236410391) (lf 3408249) (lf 108861986488346) (lf 1252030385236410391)) (node (lf 30239992635415) (lf 7896044216647034552344) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 9298140900131284402234) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641238745) (lf 1900705) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663781805736280084) (lf 1144000075715338268) (lf 1098976173398786098) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 8855274910680699322396) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 882794047046451212) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105597) (lf 82472499068936) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110511187370117) (lf 3326247) (lf 134149814779916) (lf 110511187370117)) (node (lf 128104447385737) (lf 8043483056850111528976) (lf 128104447385737) (lf 128104447385737)) (node (lf 116561924366468) (lf 9150566932148176764958) (lf 116561924366468) (lf 116561924366468)) (node (lf 1712289) (lf 141302814654486) (lf 1712289) (lf 1712289))) (node (node (lf 113809185431691) (lf 3293523) (lf 882803388063301652) (lf 113809185431691)) (node (lf 3288670225) (lf 6198817661073102192664) (lf 3288670225) (lf 3288670225)) (node (lf 1071978770998018190) (lf 9297996778346138517550) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731804336) (lf 1125991177113255974) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 31337759301653) (lf 3473789) (lf 97867541135396) (lf 31337759301653)) (node (lf 135801968320663) (lf 9371909843336049639448) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 9372026969911710318676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13946306041455445885018) (lf 17249026170) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 52228882915343) (lf 1080958476085649452) (lf 115462009143366) (lf 52228882915343)) (node (lf 4228341815) (lf 9372026939125384740892) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 141296773791758) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 9224254817156718952456) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 3359023) (lf 1107963581577723918) (lf 221195)) (node (lf 7181131823) (lf 6641602564839673528336) (lf 7181131823) (lf 7181131823)) (node (lf 12101460473106039078920) (lf 6641611587432091074604) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175145161) (lf 10335035418) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361882121) (lf 3490145) (lf 16509747220) (lf 44531361882121)) (node (lf 168228903354419) (lf 7379454317788934766616) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 9372062977818008420398) (lf 14027432137) (lf 14027432137)) (node (lf 138555110105300) (lf 1157533969039278148) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 32437673631771) (lf 819734301515366416) (lf 1099005863434027044) (lf 32437673631771)) (node (lf 12416639145) (lf 9297870667660967264284) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 725157614459142152) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 137454524047482) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104910) (lf 1144013269854871604) (lf 135254024044626) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 7895981169550786134046) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 17248141326) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 1125974681821478920) (lf 3375377) (lf 3375377)))) (node (node (node (lf 95118293049483) (lf 3408193) (lf 107761669537806) (lf 95118293049483)) (node (lf 90673421238059478307602444) (lf 7379517363785671557136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9371756731943835041836) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 11007172644) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 10067214358) (lf 7674638256168252850316)) (node (lf 93091568025198314593222676) (lf 7600842268271616311320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14631485651) (lf 8855401025763917086774) (lf 14631485651) (lf 14631485651)) (node (lf 16712130775) (lf 127556637696070) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407194820747) (lf 1116976278525206552) (lf 1126027461332516902) (lf 120407194820747)) (node (lf 94905178124558541550665754) (lf 7527055294175667142684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 1157555955245629448) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747966) (lf 1157562559697469558) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413531813) (lf 1135023662652096579) (lf 127557442568274) (lf 99517413531813)) (node (lf 1564861) (lf 7379508364282998194206) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 90170758299668) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 1125976880844013580) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 22541666230281) (lf 3522847) (lf 9224173754562449391628) (lf 22541666230281)) (node (lf 26940786647049) (lf 8043465042451602014224) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 9371783745845017919518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 1157515274254319638) (lf 1827033) (lf 1827033))) (node (node (lf 17043571204107) (lf 3539273) (lf 9003083042754686468110) (lf 17043571204107)) (node (lf 855780697969049742) (lf 6198808653873847435288) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322920488879407095822) (lf 9298276000423524368428) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507191861423) (lf 11141390374) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047979033116695) (lf 3506553) (lf 15570518042) (lf 1252047979033116695)) (node (lf 93694038668630720082395158) (lf 7896107267041817853976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990910679573217476) (lf 9371864833728054919240) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445854496202495295672) (lf 2105452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572230797) (lf 918821190502998046) (lf 15570862148) (lf 121506572230797)) (node (lf 8389107757) (lf 7527172387765978988572) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185242) (lf 891801246301208588) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3187075) (lf 90169080578056) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261243017) (lf 3457321) (lf 1071984264059142156) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 6420178585559972954128) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468216364308684866) (lf 9372080983420424912926) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1958121) (lf 1098966829831716886) (lf 1958121) (lf 1958121))) (node (node (lf 96217938911371) (lf 3539285) (lf 97863783038996) (lf 96217938911371)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 7896134300734210031662) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 891810593559330866) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 108862657576996) (lf 84628054252200188107210772)) (node (lf 9076626847213796245654) (lf 6346391615862070296604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 9372026973210245202010) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067032763) (lf 141301337915474) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86440483642843358226989070) (lf 927837185984978990) (lf 134153707094086) (lf 86440483642843358226989070)) (node (lf 4228309023) (lf 6862945487022662680606) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 738678859104550926) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 115457848393736) (lf 3383707) (lf 3383707)))) (node (node (node (lf 84671925944459) (lf 3195187) (lf 84671925010446) (lf 84671925944459)) (node (lf 1342130966965370924) (lf 7895981161854204739600) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 110514274869385) (lf 9297942734051098345516) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 945844442769276954) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072136) (lf 3195235) (lf 134148204101652) (lf 82209907429036952849072136)) (node (lf 102266796671155) (lf 7527046284777389129752) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027399313) (lf 9371864822732938641460) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982617780) (lf 141302815031364) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738724379) (lf 1134986279256612880) (lf 1044942876830105638) (lf 50031738724379)) (node (lf 12416622745) (lf 7379454319987958022172) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 141296371138568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 141303619682412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270365) (lf 1135007169977540662) (lf 16376463476) (lf 270365)) (node (lf 516153) (lf 6641611579735509680158) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 78072573599758) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 78074720927756) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95117487743109) (lf 3522881) (lf 9224254820455253835790) (lf 95117487743109)) (node (lf 103365905588388) (lf 8043618164838932889616) (lf 103365905588388) (lf 103365905588388)) (node (lf 12249052440094493409292) (lf 8855274919476792344620) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727060930605) (lf 127554355994660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 3539313) (lf 137449020801046) (lf 46731190542357)) (node (lf 134702859460787) (lf 7379508360984463310872) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135158293) (lf 9372062982216054931510) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783927) (lf 141300532609094) (lf 17114783927) (lf 17114783927))) (node (node (lf 981871590655615114) (lf 756690503801831452) (lf 108863597101106) (lf 981871590655615114)) (node (lf 105015911276699) (lf 6862999529118679597084) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 639588115115261964) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889967) (lf 8781280757807751200776) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 98967590600869) (lf 1135039055815114819) (lf 1126030764296585326) (lf 98967590600869)) (node (lf 2105535) (lf 6863008537417445982238) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 107756703195156) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 6051225687487578062860) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 17314627594) (lf 3375389) (lf 9224065668171392303116) (lf 17314627594)) (node (lf 30239724216359) (lf 5829855753602429288464) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 9150404802561591132190) (lf 1515697) (lf 1515697)) (node (lf 1056863) (lf 115454224113684) (lf 1056863) (lf 1056863))) (node (node (lf 95118293049477) (lf 3293509) (lf 15570419726) (lf 95118293049477)) (node (lf 1433647) (lf 9150485859658302554128) (lf 1433647) (lf 1433647)) (node (lf 120960239378628) (lf 8855337969871575646252) (lf 120960239378628) (lf 120960239378628)) (node (lf 69826572574827) (lf 1071946882073083940) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1243039680132481045) (lf 3342709) (lf 91269800181786) (lf 1243039680132481045)) (node (lf 1098981675520925874) (lf 8855256894083166552088) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 102762974726248130400632900) (lf 8043708259921224646714) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872528070710259515480) (lf 1157560357452955718) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 15944730714125) (lf 918820090991370268) (lf 115460666966066) (lf 15944730714125)) (node (lf 1126004373065261234) (lf 8043600157037493141532) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711884953) (lf 725164211797442572) (lf 16711884953) (lf 16711884953)) (node (lf 9445881518900173848766) (lf 78074452492296) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1188989885655154697) (lf 3309861) (lf 108861046964236) (lf 1188989885655154697)) (node (lf 92919941079177) (lf 6346382602065745772560) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 7896134291938117009438) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810641) (lf 882794047717539862) (lf 1810641) (lf 1810641))) (node (node (lf 43433863667727) (lf 3359055) (lf 891802890870751252) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 7379400274593406222360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532684431) (lf 7896026214343152943150) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788145326) (lf 91266713174049) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 100066162573463) (lf 3244411) (lf 137449289236506) (lf 100066162573463)) (node (lf 135802102669479) (lf 9371864807339775852568) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 9371927886321861476428) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732002907) (lf 16375881844) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8117414157133615939724) (lf 918826688061136936) (lf 137452107808836) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 8043708243428550230044) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 88520082161676) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260675) (lf 7305793433487435923464) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900812294652559497) (lf 3244331) (lf 9224470992137856385036) (lf 900812294652559497)) (node (lf 3959808045) (lf 7822131135164449013776) (lf 3959808045) (lf 3959808045)) (node (lf 14430052551) (lf 9371765736944066543656) (lf 14430052551) (lf 14430052551)) (node (lf 1958087) (lf 738678859909857306) (lf 1958087) (lf 1958087))) (node (node (lf 927837190414786698) (lf 3391835) (lf 1098987168514752532) (lf 927837190414786698)) (node (lf 16174686381) (lf 7895918115857467949080) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 9371873826633658515502) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 141302814883890) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 828750302635278472) (lf 3539327) (lf 115459727441956) (lf 828750302635278472)) (node (lf 8120639543) (lf 7379409283991684235292) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 141296371245064) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052860663316666) (lf 1126015363751493665) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 87421577519247) (lf 819754092724666420) (lf 1126008766681940038) (lf 87421577519247)) (node (lf 12819325103) (lf 6420241643651337650206) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 882783596853862414) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 135249057988616) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42334217805837) (lf 3424565) (lf 90169483231246) (lf 42334217805837)) (node (lf 3288702989) (lf 6715398548333900709904) (lf 3288702989) (lf 3288702989)) (node (lf 119310502109321) (lf 7600869300864496861228) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 747687708901818404) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015049) (lf 3244397) (lf 91269531746326) (lf 97316511015049)) (node (lf 29140480991253) (lf 8855211858086892765208) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157712302146) (lf 9371846809433940754486) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69826975031351) (lf 1126007669787672644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10404369013426501148682) (lf 783709902542848024) (lf 15570616358) (lf 10404369013426501148682)) (node (lf 1531963) (lf 7527046286976412385308) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 1157533965012746248) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975676) (lf 1108016361022341230) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319065) (lf 1080976068271767619) (lf 16509747308) (lf 1319065)) (node (lf 499745) (lf 7600842271570151194654) (lf 499745) (lf 499745)) (node (lf 8523604047) (lf 1157559254183215118) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 738667307118788620) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 11074084997) (lf 3490077) (lf 738667311950757900) (lf 11074084997)) (node (lf 161631833538599) (lf 6641512492847125954576) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105521) (lf 7600896314765679738910) (lf 2105521) (lf 2105521)) (node (lf 761889) (lf 17247862804) (lf 761889) (lf 761889))) (node (node (lf 6346382602072256233604) (lf 3227975) (lf 135249460641806) (lf 6346382602072256233604)) (node (lf 7449468943) (lf 7896125277042280857616) (lf 7449468943) (lf 7449468943)) (node (lf 120960037978252) (lf 8043708252224643252268) (lf 120960037978252) (lf 120960037978252)) (node (lf 69826438094895) (lf 801732003941990438) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47830836387863) (lf 3309943) (lf 107762474844186) (lf 47830836387863)) (node (lf 1499191) (lf 7527109335172172431384) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 8043744288718243676218) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554793) (lf 14094180434) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237069837) (lf 1080949679992627228) (lf 134152364916786) (lf 51129237069837)) (node (lf 1548349) (lf 7600896313666168111132) (lf 1548349) (lf 1548349)) (node (lf 67626206978075) (lf 747686058225090572) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056889) (lf 9126969352) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92918464454789) (lf 3227943) (lf 15570403340) (lf 92918464454789)) (node (lf 97318121808009) (lf 7379400270195359711248) (lf 97318121808009) (lf 97318121808009)) (node (lf 954875284611965060) (lf 8855401012569777553438) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105561) (lf 945838390623084566) (lf 2105561) (lf 2105561))) (node (node (lf 9961593105864873598986) (lf 3162451) (lf 11140382740) (lf 9961593105864873598986)) (node (lf 7583703087) (lf 8043483061248158040088) (lf 7583703087) (lf 7583703087)) (node (lf 1071971074416623758) (lf 7600896323561772761134) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577380161132188794928) (lf 1098969579348983846) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117659959279767) (lf 3375485) (lf 9002758795676143108132) (lf 117659959279767)) (node (lf 135801968418983) (lf 8855401009271242670104) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 8855401038958056620110) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243630651) (lf 16778215457) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 34636696870935) (lf 819749694678155308) (lf 1126007667170312260) (lf 34636696870935)) (node (lf 12684992669) (lf 9150566931048665137180) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 1098966829160628236) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 8781532959386884407304) (lf 3326211) (lf 3326211)))) (node (node (node (lf 106507) (lf 3375405) (lf 9529622542) (lf 106507)) (node (lf 7181131821) (lf 9297870661063897497616) (lf 7181131821) (lf 7181131821)) (node (lf 40136939708425) (lf 9371864816135868874792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630375) (lf 882794047985975322) (lf 1630375) (lf 1630375))) (node (node (lf 9346855575561) (lf 3408225) (lf 884756) (lf 9346855575561)) (node (lf 8855234388183685070992) (lf 9297870665461944008728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448521) (lf 9371927869829187059758) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 1107983375673507890) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972878685320454280) (lf 774698305241579536) (lf 134151425392676) (lf 972878685320454280)) (node (lf 8120639529) (lf 8043492070646436053020) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 17247862817) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084845) (lf 141303620632692) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7010483411371519295630) (lf 1080962874132160564) (lf 15570976850) (lf 7010483411371519295630)) (node (lf 12819292319) (lf 7527046288075924013086) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9529729038) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 1108013060809736200) (lf 3244303) (lf 3244303)))) (node (node (node (lf 86321394720907) (lf 3522875) (lf 1044932979614695438) (lf 86321394720907)) (node (lf 4094009357) (lf 8855220860888101011472) (lf 4094009357) (lf 4094009357)) (node (lf 7969930299079227113608) (lf 8855247897879028072492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909419) (lf 891802890870751265) (lf 909419) (lf 909419))) (node (node (lf 114908697043081) (lf 3342703) (lf 108861718052886) (lf 114908697043081)) (node (lf 64325524299797) (lf 6862972505321892069400) (lf 64325524299797) (lf 64325524299797)) (node (lf 119861130461395) (lf 9371873831031705026614) (lf 119861130461395) (lf 119861130461395)) (node (lf 17114800375) (lf 17248600134) (lf 17114800375) (lf 17114800375))) (node (node (lf 102814874558603) (lf 927825091357073432) (lf 135251071254566) (lf 102814874558603)) (node (lf 8254873651) (lf 9371720694350722990108) (lf 8254873651) (lf 8254873651)) (node (lf 8120901705) (lf 127554154463240) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 1126034058066739316) (lf 2089087) (lf 2089087))) (node (node (lf 160531650773029) (lf 1135020364117164099) (lf 135256305746036) (lf 160531650773029)) (node (lf 401441) (lf 8855220868584682405918) (lf 401441) (lf 401441)) (node (lf 14967070927) (lf 88521021014036) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 127552744226828) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 13221798021) (lf 3440927) (lf 7305712370893166362636) (lf 13221798021)) (node (lf 1384489) (lf 7600743184681767469072) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 8855274911780210950174) (lf 581699) (lf 581699)) (node (lf 663585) (lf 1157509776696098838) (lf 663585) (lf 663585))) (node (node (lf 7527046286980775231620) (lf 3424585) (lf 1126027459721904142) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 9372026932528314974224) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 8855419034664868462636) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194319) (lf 891803990382395425) (lf 16175194319) (lf 16175194319))) (node (node (lf 1252047977422454807) (lf 3424633) (lf 1044943975536443418) (lf 1252047977422454807)) (node (lf 65424633258023) (lf 8043618169236979400728) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 9371927876426256826426) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812360920) (lf 1900673) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736280076) (lf 774706001822973982) (lf 108864805060676) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 9150422815860589019164) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 882782501436162060) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 84671522357256) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001391241) (lf 3375401) (lf 135249326424076) (lf 92919001391241)) (node (lf 128104984289417) (lf 9371648630159615164432) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 9298140884738121613342) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 88520753250326) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96217938927759) (lf 3342675) (lf 891810587452260372) (lf 96217938927759)) (node (lf 7583703081) (lf 6346391613663047041048) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 9371783754641110941742) (lf 1712209) (lf 1712209)) (node (lf 1153054011731607728) (lf 1157562554328760358) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 48929945346069) (lf 3506557) (lf 7305793448880598712356) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 9372026936926361485336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 9372081013107238862932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13946297033705294348346) (lf 127557442355233) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52231030431771) (lf 1135001672419401772) (lf 15570878534) (lf 52231030431771)) (node (lf 4228341807) (lf 9372080982320913285148) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 675618011645919246) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 108860778528776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597722763) (lf 3457327) (lf 1125977980355641358) (lf 9597722763)) (node (lf 7181033483) (lf 6862963493724590800912) (lf 7181033483) (lf 7181033483)) (node (lf 114912455614661) (lf 7527055302971760164908) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145129) (lf 10805788698) (lf 16175145129) (lf 16175145129))) (node (node (lf 44533509398537) (lf 3514795) (lf 16778215444) (lf 44533509398537)) (node (lf 168229171789875) (lf 6420241640352802766872) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 9372080992216517935150) (lf 16174948557) (lf 16174948557)) (node (lf 138555110105268) (lf 13154656324) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 50029859676187) (lf 900799095143686160) (lf 7305712385186817523750) (lf 50029859676187)) (node (lf 12416639129) (lf 9371657643955939688476) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 1157503178686709768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 141304023285882) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 927841584031490102) (lf 137453047332946) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 8043555122140730982430) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 945844441963970574) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 9003083039456151584776) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112710479093899) (lf 3440961) (lf 1044942875219492878) (lf 112710479093899)) (node (lf 97318390243469) (lf 7896026197850478526480) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 9371765739143089799212) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 17248321572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 130851950936086) (lf 7674638256168252850312)) (node (lf 101716973740197) (lf 7822203197156533583896) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 9371909859828724056118) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 141302815047750) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073901723) (lf 1134990677303123992) (lf 107764085456946) (lf 120409073901723)) (node (lf 103916399648923) (lf 7600842270470639566876) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 1157559253780561928) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 76974940848136) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517145063557) (lf 1144030862041055299) (lf 1108013065775792210) (lf 99517145063557)) (node (lf 1564857) (lf 7600869293167915466782) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 141298250317844) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 7231799293808627335180) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 40133852274697) (lf 3178789) (lf 107761535320076) (lf 40133852274697)) (node (lf 89462576903014139050622984) (lf 8855121781696298680336) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1459208065542299714) (lf 8043681222930297585694) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827025) (lf 747686058896179222) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3391821) (lf 747680004065902612) (lf 25840603766799)) (node (lf 1071961176731410598) (lf 6346382606463792283672) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929432590) (lf 9372080991117006307372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 17248337958) (lf 17114718415) (lf 17114718415))) (node (node (lf 100615985504407) (lf 3539321) (lf 10335649818) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 8043681219631762702360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716114) (lf 9372026963314640552008) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056315) (lf 15972810785) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 927828389891956766) (lf 13154222148) (lf 121508719730843)) (node (lf 8389107741) (lf 8043681221830785957916) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 10805673996) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 1044925282630533128) (lf 3195139) (lf 3195139)))) (node (node (node (lf 756688309946753156) (lf 3506473) (lf 1099005861823414284) (lf 756688309946753156)) (node (lf 8560081976655523119240) (lf 6641539514444890226704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468220762355195970) (lf 6641602578033813061672) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2023657) (lf 1157559254720086038) (lf 2023657) (lf 2023657))) (node (node (lf 113810124955787) (lf 3359063) (lf 1125997771565187092) (lf 113810124955787)) (node (lf 11879702673) (lf 7379409281792660979736) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 8043708253324154880046) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 11945787425) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210760) (lf 3408255) (lf 7748524313849688014884) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 6420178592157042720796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 9372081016405773746266) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578660539) (lf 1157555960211685458) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664234464075638292494) (lf 963865983540813870) (lf 135253218738246) (lf 86441664234464075638292494)) (node (lf 8523341879) (lf 7379454321087469649950) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 1157515273717448718) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 15570370568) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155085) (lf 3277107) (lf 1044919785474965518) (lf 1155085)) (node (lf 1342130966160048138) (lf 8043555114444149587984) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 128106595147913) (lf 6715425585324827770924) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 141302814687258) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849055752) (lf 3228003) (lf 1126034055449444372) (lf 82209907429036952849055752)) (node (lf 12215287987) (lf 7600833261072361553944) (lf 12215287987) (lf 12215287987)) (node (lf 16174948497) (lf 8043744285419708792884) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 107762944933956) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 702645109250031640) (lf 8781532975879558823974) (lf 50031738740763)) (node (lf 16711622837) (lf 8043537106642709839900) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 725162012505718792) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 141303753916524) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 1144014369366499382) (lf 16510681206) (lf 270361)) (node (lf 516145) (lf 6715398556030482104350) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 141296774512654) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 1044913188270882828) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112709673787525) (lf 3547567) (lf 108861181181966) (lf 112709673787525)) (node (lf 96768634421388) (lf 7527172381168909221904) (lf 96768634421388) (lf 96768634421388)) (node (lf 12249124504285802504204) (lf 9297996777246626889772) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129722466349) (lf 141302814769188) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 3178869) (lf 127553416036374) (lf 46732801155093)) (node (lf 134702322573477) (lf 7896017195049270280216) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 9372080996614564446262) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310192311) (lf 1071965570347876385) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 981886983952629915) (lf 774704902311346204) (lf 1044943977147056178) (lf 981886983952629915)) (node (lf 138001528610995) (lf 7379508363183486566428) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 725157614727577612) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824383) (lf 9002641686692668473352) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 94569275629700) (lf 1144046255204073539) (lf 1126034062831468660) (lf 94569275629700)) (node (lf 1548473) (lf 7600878300367170224158) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 107762944606228) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 6567734521552385032204) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 1138821) (lf 3391773) (lf 7231862344203410636812) (lf 1138821)) (node (lf 1324087980348211239) (lf 6198790635077291409424) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515681) (lf 9371765731446508404766) (lf 1515681) (lf 1515681)) (node (lf 778273) (lf 141301337702420) (lf 778273) (lf 778273))) (node (node (lf 112710479093893) (lf 3342661) (lf 9530343438) (lf 112710479093893)) (node (lf 4228243495) (lf 9298059812248247402512) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 9150485875051465343020) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826572574799) (lf 1157559255659610148) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243039680132513813) (lf 3211639) (lf 7231925402294775332890) (lf 1243039680132513813)) (node (lf 1098979476296319140) (lf 9150404799263056248856) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762089264516544363790356) (lf 9298086856935755857978) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445950812216) (lf 1126008769299300422) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025429) (lf 927827290380328988) (lf 15570714674) (lf 33537051025429)) (node (lf 1126004373065261210) (lf 9371765730346996776988) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 738667307118895116) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 1044913188002447368) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989886728896521) (lf 3326245) (lf 891789699281633292) (lf 1188989886728896521)) (node (lf 97318121824393) (lf 6420169578360718196752) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111478853765) (lf 8043708244528061857822) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105565) (lf 891795194289332246) (lf 2105565) (lf 2105565))) (node (node (lf 9961448981879765196810) (lf 3440975) (lf 11006148628) (lf 9961448981879765196810)) (node (lf 3288719405) (lf 7526974227183351070744) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 9150404811357684154414) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161132323242032) (lf 141298385125414) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 117658348617879) (lf 3277179) (lf 1071984264998666266) (lf 117658348617879)) (node (lf 105015642841239) (lf 7896134288639582126104) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426915254355) (lf 9372026965513663807564) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732002875) (lf 17248977012) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 990895282853224588) (lf 1080956277062393896) (lf 127556503044164) (lf 990895282853224588)) (node (lf 12685058221) (lf 8043735265026314502172) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051474) (lf 141296640294924) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3285391) (lf 107761266884616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 3260715) (lf 675618010907705358) (lf 1138699)) (node (lf 3154485259) (lf 7895918111459421437968) (lf 3154485259) (lf 3154485259)) (node (lf 14430101703) (lf 7379535391378320605224) (lf 14430101703) (lf 14430101703)) (node (lf 1958055) (lf 747686059164614682) (lf 1958055) (lf 1958055))) (node (node (lf 927837191354318991) (lf 3490139) (lf 1126008766681628692) (lf 927837191354318991)) (node (lf 11879653521) (lf 8043492068447412797464) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 8855401021365870575662) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 141299190431794) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 972865490711134344) (lf 684626312694005776) (lf 15570599972) (lf 972865490711134344)) (node (lf 3825639449) (lf 7526983236581629083676) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 88520216551438) (lf 122609976631447) (lf 122609976631447)) (node (lf 138555311210682) (lf 17248878700) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 122606218076311) (lf 900818886352986164) (lf 9224444002425929318470) (lf 122606218076311)) (node (lf 12819325087) (lf 6641602572536254922782) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 882794047180668942) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 137448081276936) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9887652997286160605194) (lf 3359031) (lf 7231871352502177021966) (lf 9887652997286160605194)) (node (lf 4094009381) (lf 7379481334988652527632) (lf 4094009381) (lf 4094009381)) (node (lf 128106595131529) (lf 7822230229749414133804) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255283307) (lf 801730896981164065) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697059465) (lf 3211631) (lf 97866601611286) (lf 114908697059465)) (node (lf 64324987412517) (lf 9150359763266782461976) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846519874) (lf 9371864823832450269238) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684415537923154006) (lf 13288128545) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 87421711769739) (lf 810731500307120152) (lf 11140956198) (lf 87421711769739)) (node (lf 4094124059) (lf 7600833263271384809500) (lf 4094124059) (lf 4094124059)) (node (lf 5973385289) (lf 9127075848) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 1157560360137310318) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 1135019264605519939) (lf 16778215532) (lf 1319057)) (node (lf 466993) (lf 7822203200455068467230) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 1157562552718147598) (lf 6375989279) (lf 6375989279)) (node (lf 3326229) (lf 882782497342128140) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 13221568645) (lf 3522845) (lf 9002749775282748817420) (lf 13221568645)) (node (lf 100617059377319) (lf 6862873421732043227152) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 7822257243650597011486) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 134148203487252) (lf 729169) (lf 729169))) (node (node (lf 7526974222789667537028) (lf 3260743) (lf 137448483930126) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 9371864802941729341456) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989720716) (lf 9150539918246993887276) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503521126143666798638) (lf 1157522971909570598) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 47832447000599) (lf 3342711) (lf 1044942876024799258) (lf 47832447000599)) (node (lf 31339772796967) (lf 7600896311467144855576) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 8855419042361449857082) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554777) (lf 14093918290) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129237020685) (lf 1116978477548462108) (lf 137450899849266) (lf 51129237020685)) (node (lf 4094124085) (lf 7896044218846057807900) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195859) (lf 801729253753634828) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056881) (lf 127552475791368) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110510650499205) (lf 3260711) (lf 9396125708) (lf 110510650499205)) (node (lf 128104984289445) (lf 7600761199080276983824) (lf 128104984289445) (lf 128104984289445)) (node (lf 112163609419908) (lf 9371909846634584522782) (lf 112163609419908) (lf 112163609419908)) (node (lf 1777825) (lf 127553415421974) (lf 1777825) (lf 1777825))) (node (node (lf 87420906365067) (lf 3195219) (lf 127554489204756) (lf 87420906365067)) (node (lf 3288702993) (lf 8855139800492854706200) (lf 3288702993) (lf 3288702993)) (node (lf 1071978771065200782) (lf 7896044228741662457902) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132506789224625) (lf 1157559255793827878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 3391869) (lf 7231925407792333471780) (lf 1253401)) (node (lf 135801968418967) (lf 9150548914451132366872) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 9371909873022863589454) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 16778535034) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882915351) (lf 918828887084392492) (lf 9076870048736472842308) (lf 52228882915351)) (node (lf 16980091053) (lf 9298140883638609985564) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 1107974028415385612) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 9002893888271801679880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812062219) (lf 3391789) (lf 78072573493262) (lf 1812062219)) (node (lf 7181017099) (lf 7379454313390888255504) (lf 7181017099) (lf 7181017099)) (node (lf 99135164195684672269221896) (lf 9372026945722454507560) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1108016365787725990) (lf 882790198017556506) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 26939175854093) (lf 3440993) (lf 15972810772) (lf 26939175854093)) (node (lf 1466419) (lf 9371657641756916432920) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 9298239972726016966702) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 1157560356110778418) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269787) (lf 783705504496336912) (lf 135250937036836) (lf 1269787)) (node (lf 8120639513) (lf 8855148809891132719132) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 725156514947497992) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732019261) (lf 135255500791926) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8191075032088930599054) (lf 1116991671687995444) (lf 14093746258) (lf 8191075032088930599054)) (node (lf 17114325175) (lf 7600833264370896437278) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 10805690382) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 1126027459319250952) (lf 3260687) (lf 3260687)))) (node (node (node (lf 95117487743115) (lf 3350935) (lf 9002812826777043746830) (lf 95117487743115)) (node (lf 7315234829) (lf 9371729694952907980816) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443769480) (lf 9150395803058917769260) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007723) (lf 891802896977936420) (lf 1007723) (lf 1007723))) (node (node (lf 6493974569610265067656) (lf 3375473) (lf 9224263832052555104278) (lf 6493974569610265067656)) (node (lf 64324987297813) (lf 7379481339386699038744) (lf 64324987297813) (lf 64324987297813)) (node (lf 14363033811) (lf 9371900852629469298742) (lf 14363033811) (lf 14363033811)) (node (lf 140204444672215) (lf 1157540566243360838) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603019) (lf 954846689523949592) (lf 137450094542886) (lf 120407060603019)) (node (lf 67623924949019) (lf 6862972507520915324956) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 141302814539784) (lf 5973286937) (lf 5973286937)) (node (lf 69827243729007) (lf 1157562559563251828) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 160532187643941) (lf 1144027563506122819) (lf 137455329034356) (lf 160532187643941)) (node (lf 1056817) (lf 9371729702649489375262) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 84671052595220) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 76973061865484) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 882795696314450053) (lf 3473695) (lf 97865930522636) (lf 882795696314450053)) (node (lf 31338833174565) (lf 7822104113566684741648) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 9150422816960100646942) (lf 680003) (lf 680003)) (node (lf 106390194915959185433296928) (lf 738672804677034006) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046286980976582788) (lf 3457353) (lf 1071934784022609934) (lf 7527046286980976582788)) (node (lf 131403519221903) (lf 9372080975723843518480) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407095878) (lf 9298140892434703007788) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 140203907735759) (lf 1157533967026012198) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047979033067543) (lf 3449251) (lf 9224263834251578359834) (lf 1252047979033067543)) (node (lf 65424633258007) (lf 7527172385566955733016) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 9372026955618059157562) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854497302812229816) (lf 2105576) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736230924) (lf 783713201077731358) (lf 9224263857341322543172) (lf 85837127663781805736230924)) (node (lf 8389107765) (lf 9297996768450533867548) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185298) (lf 1157532865769537548) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105585) (lf 1044919785072312328) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110511187435657) (lf 3408169) (lf 137448349712396) (lf 110511187435657)) (node (lf 128105521160329) (lf 6198817656675055681552) (lf 128105521160329) (lf 128105521160329)) (node (lf 47834058006599) (lf 9371927861033094037534) (lf 47834058006599) (lf 47834058006599)) (node (lf 876611) (lf 141297311383574) (lf 876611) (lf 876611))) (node (node (lf 113810124972175) (lf 3391829) (lf 11945787412) (lf 113810124972175)) (node (lf 7583703057) (lf 6420178589958019465240) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 9371864819434403758126) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 882803394304573490) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 48932092846101) (lf 3539325) (lf 107763145932836) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 9372080980121890029592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 9372026971011221946454) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13946306040904549089338) (lf 141302815146066) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 34636696838159) (lf 819750794189783086) (lf 13288439878) (lf 34636696838159)) (node (lf 4228341791) (lf 6346436652957855711262) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 725162012908371982) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 891787500258377736) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403029131) (lf 3506479) (lf 7231799294908138962958) (lf 10403029131)) (node (lf 7181131787) (lf 7379472327789397770256) (lf 7181131787) (lf 7181131787)) (node (lf 119310502125765) (lf 7600842279266732589100) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712016073) (lf 10335821850) (lf 16712016073) (lf 16712016073))) (node (node (lf 82209907356971112272592904) (lf 3539297) (lf 130857453862932) (lf 82209907356971112272592904)) (node (lf 168229171806259) (lf 6641602569237720039448) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 9371765743541136310324) (lf 14027432081) (lf 14027432081)) (node (lf 136355885252788) (lf 945863679390810145) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 32437539397643) (lf 954842291477438480) (lf 97867675353126) (lf 32437539397643)) (node (lf 16711622839) (lf 6346436651858344083484) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 88519813005320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 130849266565153) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 954863182198366262) (lf 1900652) (lf 1318945)) (node (lf 9371806279240076607646) (lf 8855211861385427648542) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 127554154512398) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 9076897037348888281096) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552835723) (lf 3473729) (lf 8781532962685419290638) (lf 112711552835723)) (node (lf 103915460010125) (lf 9371765723749927010320) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 7379535393577343860780) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930564993069) (lf 945846087204503585) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 134150485868566) (lf 7674638256168252833928)) (node (lf 134702591025331) (lf 7895990173451506008088) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 9371927874227233570870) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 108858899480609) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120409073868939) (lf 1143997876692082712) (lf 9002893911361545863218) (lf 120409073868939)) (node (lf 138001394393267) (lf 8043564128240474112028) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885015) (lf 1125988426656464904) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 1044912088490803208) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413499013) (lf 1135024762163740739) (lf 1126027464285306962) (lf 99517413499013)) (node (lf 1564849) (lf 7896017198347805163550) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 91270269943828) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 82472767504396) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 40134926016521) (lf 3195173) (lf 882782500026875916) (lf 40134926016521)) (node (lf 10920724719606218145800) (lf 9297843639466133225488) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459212463588810818) (lf 7600977379558972555294) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105567) (lf 1157516373765963798) (lf 2105567) (lf 2105567))) (node (node (lf 43432789811215) (lf 3440973) (lf 10066509844) (lf 43432789811215)) (node (lf 1071953480082833550) (lf 6420169582758764707864) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858267791) (lf 7379508373079091216430) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 1157540564095877158) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171548823) (lf 3187075) (lf 130852219371546) (lf 118208171548823)) (node (lf 101717107957927) (lf 8855337958876459368472) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109380) (lf 9372081006510169096264) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827377979499) (lf 15973228654) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 846764701413228684) (lf 981871586225709086) (lf 130855037943876) (lf 846764701413228684)) (node (lf 12685107381) (lf 7600977378459460927516) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 17248124940) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 91268592222216) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900803498022609028) (lf 3522857) (lf 1098955282677858316) (lf 900803498022609028)) (node (lf 8560118005452542083208) (lf 6862900443329807499280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468220762757849154) (lf 8043555127638289121320) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1908935) (lf 1157560354231730198) (lf 1908935) (lf 1908935))) (node (node (lf 113811198828687) (lf 3424599) (lf 13153894420) (lf 113811198828687)) (node (lf 16174686383) (lf 7526983234382605828120) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 8855364992568851546158) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 11946696754) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107194376) (lf 3441023) (lf 891802893421166628) (lf 84628054252200188107194376)) (node (lf 9076653868811560468630) (lf 6641539521041959993372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 9372063014101892137072) (lf 135804250415303) (lf 135804250415303)) (node (lf 139654890217690) (lf 1098993765584617505) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 86441664369572614550798358) (lf 1116988373153112110) (lf 137452242026566) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 7600815249972386922526) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 747686058359308302) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 9127690248) (lf 3211529) (lf 3211529)))) (node (node (node (lf 24740957921293) (lf 3309875) (lf 9002704740385986658318) (lf 24740957921293)) (node (lf 1342130966965354506) (lf 8855211853688846254096) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 128107132035269) (lf 6862999537914772619308) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 1071945232335880218) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724190736521) (lf 3260771) (lf 84672461881366) (lf 79724190736521)) (node (lf 12483723443) (lf 7822194189957278826520) (lf 12483723443) (lf 12483723443)) (node (lf 1728595) (lf 9372026952319524274228) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 141300398391364) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10404224882845128286218) (lf 711652308504789016) (lf 108862791794726) (lf 10404224882845128286218)) (node (lf 12416524441) (lf 6641602571436743295004) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 738678858701897736) (lf 5973401685) (lf 5973401685)) (node (lf 139105067049149) (lf 137449758998636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270353) (lf 981886979388497978) (lf 16779116666) (lf 270353)) (node (lf 516129) (lf 6862972508620426952734) (lf 516129) (lf 516129)) (node (lf 6376054863) (lf 1071945231530573838) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 8781289767206029213708) (lf 3178773) (lf 3178773)))) (node (node (node (lf 95118293082253) (lf 3178821) (lf 1044943974731137038) (lf 95118293082253)) (node (lf 103365905588364) (lf 7822320286348798918672) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344827939109294114897932) (lf 7527172396562072010796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 90167201529889) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 3228021) (lf 1126027460258775062) (lf 46732801187861)) (node (lf 134702591025317) (lf 7379517368183718068248) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045637) (lf 8043681238323460374586) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1071965573770756166) (lf 16577650871) (lf 16577650871))) (node (node (lf 981886983818403978) (lf 783712101566103580) (lf 891810590002561074) (lf 981886983818403978)) (node (lf 138001528610971) (lf 8043591149838238384156) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 88520081440780) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 9224002615577585745928) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 98967322140804) (lf 1135043453861691459) (lf 1126035162343096438) (lf 98967322140804)) (node (lf 1548465) (lf 7896026205547059920926) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 141300398063636) (lf 778333) (lf 778333)) (node (lf 3244315) (lf 84671790792716) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 1130628) (lf 3440925) (lf 7305649320498383061004) (lf 1130628)) (node (lf 161631296618535) (lf 6346364587667236257808) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105529) (lf 7379535385880762466334) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 15570575380) (lf 761945) (lf 761945))) (node (node (lf 112711552835717) (lf 3162439) (lf 130851414065166) (lf 112711552835717)) (node (lf 3154436111) (lf 9371846788543219826704) (lf 3154436111) (lf 3154436111)) (node (lf 114362968211596) (lf 7600977387255553949740) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574767) (lf 1107975679092113444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 3252619) (lf 7305712378589747757082) (lf 1237015)) (node (lf 1098981675319574692) (lf 9371765728147973521432) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762974726248130400518164) (lf 9371873833230728282170) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872528070710259286072) (lf 1157562556476244038) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 51129237069845) (lf 963856087936163868) (lf 11946262578) (lf 51129237069845)) (node (lf 1126003273486450842) (lf 7379535384781250838556) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626206978131) (lf 738678858970333196) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056895) (lf 9224011622776840503304) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1188989886728962057) (lf 3162407) (lf 9224263826554996965388) (lf 1188989886728962057)) (node (lf 128104984289447) (lf 6641530507245635469328) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 8043735266125826129950) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810593) (lf 10066599958) (lf 1810593) (lf 1810593))) (node (node (lf 9961593097067841052682) (lf 3457359) (lf 127554354970644) (lf 9961593097067841052682)) (node (lf 3288719401) (lf 7600761203478323494936) (lf 3288719401) (lf 3288719401)) (node (lf 1071978771065200838) (lf 9371765740242601426990) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 111225898279995991998988336) (lf 1071947981584711718) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117659959230615) (lf 3309947) (lf 7305658340891777351716) (lf 117659959230615)) (node (lf 135802505322675) (lf 8043708241229526974488) (lf 135802505322675) (lf 135802505322675)) (node (lf 52232641470535) (lf 9372062994310682837068) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727731871803) (lf 16510099574) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 1134999473396146216) (lf 1126027463345782852) (lf 1302559)) (node (lf 12685058205) (lf 8043744272225569259548) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867162) (lf 1071933684510367756) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293443) (lf 1044942874816839688) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006739467) (lf 3309867) (lf 801718802353127438) (lf 1006739467)) (node (lf 7181033517) (lf 8043492064049366286352) (lf 7181033517) (lf 7181033517)) (node (lf 117661570236615) (lf 8043618178033072422952) (lf 117661570236615) (lf 117661570236615)) (node (lf 2023623) (lf 1157516374034399258) (lf 2023623) (lf 2023623))) (node (node (lf 927837191354310794) (lf 3318163) (lf 14093533204) (lf 927837191354310794)) (node (lf 16174686377) (lf 8855148807692109463576) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 9150548926545760272430) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 1157555958064201778) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 972878685320454294) (lf 702640711203520528) (lf 11006738468) (lf 972878685320454294)) (node (lf 8120639541) (lf 7600770212876601507868) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 10805583892) (lf 135804116164807) (lf 135804116164807)) (node (lf 139654822838458) (lf 130857454280814) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 122606218076303) (lf 918833285130903604) (lf 9076897071433748742214) (lf 122606218076303)) (node (lf 17114325179) (lf 6862963501421172195358) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1157532865903755278) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 1044950571398348808) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9887797121270329483274) (lf 3506487) (lf 91268994875406) (lf 9887797121270329483274)) (node (lf 3020201997) (lf 7527055287578597376016) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035209) (lf 7896017206044386557996) (lf 128107132035209) (lf 128107132035209)) (node (lf 893035) (lf 882795691481792545) (lf 893035) (lf 893035))) (node (node (lf 114910844559503) (lf 3244399) (lf 107762206408726) (lf 114910844559503)) (node (lf 64324987412501) (lf 9297933715856727310360) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 7896134305132256542774) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 13288874054) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 102815008792731) (lf 819738699561877528) (lf 130853024677926) (lf 102815008792731)) (node (lf 4228341787) (lf 7822194192156302082076) (lf 4228341787) (lf 4228341787)) (node (lf 8120901717) (lf 10805641224) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606779068) (lf 1108019659557224564) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1351717) (lf 1144026463994478659) (lf 135255903092846) (lf 1351717)) (node (lf 466977) (lf 7895990176750040891422) (lf 466977) (lf 466977)) (node (lf 8523603999) (lf 88520752545812) (lf 8523603999) (lf 8523603999)) (node (lf 3211543) (lf 891789696731086860) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 11074117765) (lf 3359007) (lf 91268860657676) (lf 11074117765)) (node (lf 12282355879) (lf 7379382255796850196496) (lf 12282355879) (lf 12282355879)) (node (lf 9445588753034933305504) (lf 7896044219945569435678) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 141303619682324) (lf 1056857) (lf 1056857))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 127552879165454) (lf 7527046280383705464964)) (node (lf 61027123585039) (lf 7896134284241535614992) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 9298113870836938735660) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 882796790993436705) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 47832447049751) (lf 3375481) (lf 9224254827052323602458) (lf 47832447049751)) (node (lf 34638307680295) (lf 7822257240352062128152) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206611) (lf 9150566947541339553850) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775456473) (lf 1900577) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85835946946058649289785356) (lf 1134992876326379548) (lf 1071954575231909938) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 8043618171436002656284) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 882782497342234636) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105599) (lf 1125974681820758024) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92919001325701) (lf 3309863) (lf 130851279847436) (lf 92919001325701)) (node (lf 101716168319113) (lf 7895909104260166680592) (lf 101716168319113) (lf 101716168319113)) (node (lf 116561655931012) (lf 8855419026968287068190) (lf 116561655931012) (lf 116561655931012)) (node (lf 2105553) (lf 127554154577942) (lf 2105553) (lf 2105553))) (node (node (lf 96216999387275) (lf 3277139) (lf 1098969576328445972) (lf 96216999387275)) (node (lf 7583703085) (lf 9371648634557661675544) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125265038) (lf 8043618181331607306286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 1157560355305472038) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13745439023113) (lf 3416479) (lf 7305712384087305895972) (lf 13745439023113)) (node (lf 135802505322647) (lf 9298122867041077215256) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 9372081009808703979598) (lf 65426780905495) (lf 65426780905495)) (node (lf 67627146502203) (lf 16778272890) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 34636696870927) (lf 954857684640227372) (lf 9224444001326417690692) (lf 34636696870927)) (node (lf 16980091037) (lf 9371927859933582409756) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 88520215658510) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 9076680864566774104072) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122891) (lf 3457325) (lf 1098956382188765198) (lf 122891)) (node (lf 3959808011) (lf 6420241635954756255760) (lf 3959808011) (lf 3959808011)) (node (lf 12101460473106039095304) (lf 9372080988917983051816) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081641) (lf 891797393312587802) (lf 16712081641) (lf 16712081641))) (node (node (lf 26939175837705) (lf 3473761) (lf 16375513108) (lf 26939175837705)) (node (lf 32439284441139) (lf 6862945483724127797272) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 9372026949020989390894) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 891820489163980868) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17044376608779) (lf 810727102260609040) (lf 137449960325156) (lf 17044376608779)) (node (lf 12416639157) (lf 9150296715071022415900) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 1157502079175065608) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329366109) (lf 141303754850422) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627843104918) (lf 1135006070465912884) (lf 130855977467986) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 7822194193255813709854) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 9530515470) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 1107960283043561480) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112709673787531) (lf 3375425) (lf 7305793436785970806798) (lf 112709673787531)) (node (lf 59926403915789) (lf 7379508356586416799760) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 9297969755648862617644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930667) (lf 1157533966891794468) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7674566190327676371080) (lf 3408241) (lf 15570485270) (lf 7674566190327676371080)) (node (lf 93091568025198314593337380) (lf 7527055291976643887128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14631469267) (lf 8043744286519220420662) (lf 14631469267) (lf 14631469267)) (node (lf 140204444672183) (lf 127556636950561) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008776331) (lf 1080947480969371672) (lf 1071984265803972646) (lf 102815008776331)) (node (lf 8254873627) (lf 7379481341585722294300) (lf 8254873627) (lf 8254873627)) (node (lf 8120901657) (lf 141296371859464) (lf 8120901657) (lf 8120901657)) (node (lf 69826975227999) (lf 1126035157578367094) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 160532187676709) (lf 1117009263874179139) (lf 137455463252086) (lf 160532187676709)) (node (lf 96718788214909369626001440) (lf 6862999530218191224862) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 141297579147284) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 1098955282677137420) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1122313) (lf 3490079) (lf 9002812825677532119052) (lf 1122313)) (node (lf 22542605918217) (lf 7895891089861657165840) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 9297996769550045495326) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 738678859641421846) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3490121) (lf 1125977980356362254) (lf 1171471)) (node (lf 131403384938639) (lf 5829873772398985314328) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423588720590862) (lf 9372026947921477763116) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140203907735727) (lf 11140382753) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777044239291973655) (lf 3473785) (lf 115459056353306) (lf 10256777044239291973655)) (node (lf 65424633159703) (lf 7822320290746845429784) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 9372080998813587701818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302006923448) (lf 1319020) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 103914386186381) (lf 837756396606275614) (lf 115461874925636) (lf 103914386186381)) (node (lf 4094009373) (lf 9371783744745506291740) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 891789696731193356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 9224065665972369047560) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261177481) (lf 3424553) (lf 1044950571666784268) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 6346391609265000529936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12027664488512367419458) (lf 9372026940224896368670) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 23757406274) (lf 1157555956185153558) (lf 23757406274) (lf 23757406274))) (node (node (lf 113811198713999) (lf 3424597) (lf 127555294609428) (lf 113811198713999)) (node (lf 11879702701) (lf 6641539518842936737816) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 7822347324439237607470) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011328954544) (lf 891810587452260385) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 84628054144109948558278664) (lf 3359103) (lf 1044942876695887908) (lf 84628054144109948558278664)) (node (lf 9076653869361651925142) (lf 6198817663272125448220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 9372081014206750490710) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140443) (lf 115455969345569) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52228882882575) (lf 918829986596020270) (lf 130855172161606) (lf 52228882882575)) (node (lf 8523341883) (lf 6420223629252828135454) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 725164211931660302) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9002902895471056437256) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403045515) (lf 3162419) (lf 82472901722126) (lf 10403045515)) (node (lf 1342104577880981514) (lf 7600833256674315042832) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 128106595147973) (lf 8855220876281263800364) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 17248239642) (lf 15638012073) (lf 15638012073))) (node (node (lf 82209907429036952849072140) (lf 3162467) (lf 137454523727892) (lf 82209907429036952849072140)) (node (lf 102816619602099) (lf 7379472332187444281368) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948553) (lf 8043618184630142189620) (lf 16174948553) (lf 16174948553)) (node (lf 138554908508340) (lf 127556503478340) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 50029725442059) (lf 1116971880478695440) (lf 107763280150566) (lf 50029725442059)) (node (lf 12416622761) (lf 6862945485923151052828) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 74775447896072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 141303216980076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270367) (lf 1116992771199623222) (lf 15973810286) (lf 270367)) (node (lf 516157) (lf 9297933719155262193694) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 141302814588942) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 7231763265011608305676) (lf 3457297) (lf 3457297)))) (node (node (node (lf 86321394720901) (lf 3506497) (lf 9076680867865308987406) (lf 86321394720901)) (node (lf 846773498580074636) (lf 7896044212248988041232) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249124504285802504260) (lf 8043618180232095678508) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930637) (lf 1157540563961659428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 3506545) (lf 135249997512726) (lf 29139004497941)) (node (lf 103915996995749) (lf 6862999526919656341528) (lf 103915996995749) (lf 103915996995749)) (node (lf 46734814781461) (lf 9372026953419035902006) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783959) (lf 108862456561734) (lf 17114783959) (lf 17114783959))) (node (node (lf 837756402579759242) (lf 711654507528044572) (lf 9224254840246463135794) (lf 837756402579759242)) (node (lf 138001394393243) (lf 9371729701549977747484) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 1157562552315494408) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 630578721870413832) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 810742502202318980) (lf 1135026961187029059) (lf 135255500439660) (lf 810742502202318980)) (node (lf 1564833) (lf 8043591150937750011934) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 141298384551956) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 9002686724887965515788) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 40134926082057) (lf 3227941) (lf 8781532961585907662860) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 9371630615761105649680) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1459212463857246274) (lf 8043699237328807100446) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1826977) (lf 801729254424723478) (lf 1826977) (lf 1826977))) (node (node (lf 43433863553039) (lf 3457357) (lf 10334978068) (lf 43433863553039)) (node (lf 1071961176731410574) (lf 6641530511643681980440) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967695) (lf 7600869301964008489006) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 127554490212390) (lf 16040714415) (lf 16040714415))) (node (node (lf 118209782161559) (lf 3195259) (lf 134150754304026) (lf 118209782161559)) (node (lf 101717107957911) (lf 9298059816646293913624) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269854716100) (lf 9371873843126332932172) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827377979483) (lf 17248927854) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990879889489084556) (lf 1116979577060089886) (lf 134153572876356) (lf 990879889489084556)) (node (lf 12685107373) (lf 8043699236229295472668) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 141302814572556) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227907) (lf 7231925392399170682888) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294115631236) (lf 3162411) (lf 1125976880844734476) (lf 900812294115631236)) (node (lf 8560118009301034123400) (lf 7379409277394614468624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 118211393167559) (lf 8855211866882985787432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908903) (lf 1125988427595989014) (lf 1908903) (lf 1908903))) (node (node (lf 783713206245908618) (lf 3539287) (lf 13288128532) (lf 783713206245908618)) (node (lf 11879686313) (lf 7600770210677578252312) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 9150512897748741242926) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 11946434610) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101715094462601) (lf 3473791) (lf 8781541981979301953572) (lf 101715094462601)) (node (lf 3825655861) (lf 6715326497336932417564) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 9372081028500401651824) (lf 119311441649815) (lf 119311441649815)) (node (lf 139654890217658) (lf 1108000967859552338) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 86441664369572614550798350) (lf 1135002771931029550) (lf 1071984267951456326) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 7895963155152276619294) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 1157516373229092878) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 130851011411976) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42333143965709) (lf 3326259) (lf 9224065669270903930894) (lf 42333143965709)) (node (lf 1342130966965370890) (lf 9150359758868735950864) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 114912455598217) (lf 7379508371979579588652) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 1157559254988521498) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015053) (lf 3309923) (lf 7305649325995941199894) (lf 97316511015053)) (node (lf 12483739827) (lf 7895981166252251250712) (lf 12483739827) (lf 12483739827)) (node (lf 50033618231379) (lf 9372080995515052818484) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 1098986069003108385) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10404368998033204142090) (lf 756688304778575896) (lf 8781541983078813581350) (lf 10404368998033204142090)) (node (lf 16711622825) (lf 6862963500321660567580) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 1157516372826439688) (lf 5973401673) (lf 5973401673)) (node (lf 139104664395965) (lf 141304022384748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319071) (lf 1135009369000796218) (lf 15972810860) (lf 1319071)) (node (lf 499769) (lf 7379481342685233922078) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 1157555955648282638) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 9224011624975863758860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 112710479126669) (lf 3195205) (lf 9224263827654508593166) (lf 112710479126669)) (node (lf 103365704188044) (lf 7896107262643771342864) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912724033677) (lf 7896107278036934131756) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845393964) (lf 141298250907684) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1243022086335823893) (lf 3277173) (lf 90170288537626) (lf 1243022086335823893)) (node (lf 846777897163571364) (lf 7600878297068635340824) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 64327672045589) (lf 8043699252721969889338) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144050661371592886) (lf 1157555959406379078) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 981886983952621706) (lf 837755297094647836) (lf 9002902918560800620594) (lf 981886983952621706)) (node (lf 138001260109979) (lf 6863008536317934354460) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885001) (lf 141296639574028) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099733975230) (lf 639585915219591176) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 98967590576260) (lf 1144052852273938499) (lf 1126034055449444460) (lf 98967590576260)) (node (lf 1548449) (lf 8043600158137004769310) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 270356) (lf 778329) (lf 778329)) (node (lf 3277083) (lf 1044919785340747788) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p35455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189430e86ab0d4a12fc25c84c70d0233946758a75091a0374257535385660ad4621803714e94d463c7879519ee1e4467d842119ca19dc6b784651e894d3e15a934d898e036a9a5c2b5098e1aaa9a4cb85011206929a3c39b0b7a1c243ab8911268b24bc496534382962c1a9a0c62f081a102c04080f4a67f208c99dc8c711054cbe99d8cd49d933b249978e84a67b1a0414f533b83e20c2299cc7b70ff14cde0ac8e618e4e398243ec63710fa4cd648e88d6a66736941338e7ea6631894206840103494cbe1718e0ea65b0dfc16f4f579eae0a24752532b80ae05fa457c4e50f47000c45788e90f454ca61bf8176a64f070c0bc53258c5e18ac008800908dd4c8e01288270f7724743dd5321a4fa082a98fc7910f1e1cf42d1879ea54b20c4952843aa63b015c003531b85da07ba98cc78f0bee18ca98bc3c502de074298ac5b10baa4b42989c2bf03e208da988c3ef0e0e4ba443952d1a5a20652987c3f90c3a0742986c16b000d4c2e0f081a0a60f18549838772a613185495f9307926e2322982c1e107420f04207530389da169a980c09f013a2ad297fc2b704f94bf62bc851aa5f717ac6f992ee8d6f1e5426b86b69b2b36446ca840ea5f310842e38484a5ef1e5435b4df38b7e17042184df19be637c420752f5957e026c57852f390e20fba90bc637242e096a977c4cb25de18ca978c2370c7e0902977c45509514bb602a808aa5d7158496852758f6e23523f3d2750fcd4ba63d88912a5a31854402892f1195063e968818ea5cf24bc45a48d18f6a234430a433f867e1b8c972c3ef257e21bc49bc939126d1fee3fd92e392421f9a970c57f0e2d1ff648387fca5bf197c38c4ac995961af456452dd857e0e940f892db9b12361c20752d9857e0e940f88276a5af197c36852d5832a0bc44038863922a218a0a1c1e30285072e0ef81caa5a715e4268842108dd4b4640583ef0f6a21da967cdf51bee103a966c3c107014b2e3ff92c991d221120a4c1e302914b1e3339146a58b077c1e281caa58720ac960c9070f9521a649c88688eef1e1c2f18776a57f1e1c3bb52bd8f1216f41f7819510e24aee4978804a5731e3435492b787de23cc47a8874a56b24bc47752b3920e248a955c615118224e446448bb927222ea476c8ed114724e44514d3ba4fa081a46cc8d90c6d345e41687eb91d21faa397c7950f221e3c6698ccf0cee32d2395c62f0c4a001c006872980121232392c40b0802004c00882808e471e443c787230e4a1cac3978d3a8e471e443c787291a261c8c68b47298e521c746885215a53a10e2447c8c7111d39ce02892ad246526f602280068f3f1e7c72b47ad906213943d688b28f43013c143825e8f3f26f43c8878f25561cfc1b187951ce61a8c141921510861e843cf5215a42a48ca958d25b104d49c602992709ce718744de86430c5e12a43c8878f0e7e0d8c95580510f3e1e84421921504ba39cc78c826d1b3a4abe0079234a42b199c78c4e7384ba39cc1348f188f3f104c3cf921490931eb442452aba55626f2956c7a7108d4aae3218eeaa5531eb441852a7906210f4952c7ad11214a8e3fd87c992421f22950c54902554a7e3ce820aa4d30c4c9349260a53b223c463882e8f4b216c3d2929b8f46000a94cc00d000d4a5e4448921115926f63c8878f137a1cf294ac0492527107c3ccc87d0f321e5e3cb8002a523198c31b528f882a13d494148258f5a2092946c66b244d4a2e944825889c71054271528983de496c41f521b8cd6486a455d247115548de0249236a473000c91c81ee8fbb24743ee52878092060c0b04ce98d161a1c67452858a5249ea458c8c71161237646e8636a50718dc27188dd91ba4a0647488ae937b26f4312861d0b4d49fe144825aa4fb18dc414892111b149ee20a84e505aa49e645888c710b949de146820a937b1e443c789bd0e7d49d64908858a4e70c4c92ac63724aa0b52938c011000d1e76414879d10b20b52937c0fb1c1d49b63ca87930c5e18ac31e846b0cc149ae0c18104a4d3082c9078858a4cf1e744148208a4cb0c4471e52638a221b42930c31305a9497e46e8636a4bb215c92dc91d1035496692b92550c6d495e17282d28f8324743e0525591ba494e474885aa4a3241c3cf49bd937a3c7a905d21904b926f61b189bc99a31b8c66849bd937a236c3d08843241526f633589bd0c8e493e9048636937b19ac10083f908160a6c14489bc999b1e4c3c882fb0da531663ca8791199a3162905c66b2416395a926c79d10520812925c79f00054926185820aa48f247443e524580a6037406152438842120a666c7950f2219ec33e8ccca483082c916d22d105126f610087930f1e101c1fc8f290c6e48244e089bd24821b7419d85491375316662c867718ad49063c9878f136a270436f89bca47f18dc46f87a78f521e9c001523d83da48ee0019239903624743cb5237830601a291ac053000d48ce028825ea46310f4917c889245b1e743cdc79b000548ae46c922992422222913c637242e097a912c9071085488e3d0922191b618da90fc7930f22327c65f86bd198148762a484f0a437482c90cc637242f210c48388daa42b0144001521384164846420920f924220a2906c051051219ac12f520b80a20a2412f520988263baa903c2891e9148163c987910f1e1bfc901c2d70da5480626182b30d51) (ReplayFast.packedGroup 6 0x19e41cc8d4b1ade09c4425884f0f721ecc40789310296382c0d08757164604bc0a685fd1c6a06ec0e18c20925b0a3c0078625081a1004064892d03e202540478a7580aa0682496c78f0c5610342038cd919d606d63c7828f001e18942068401036a03dc5d0887183421fc602a8006836b1e4c3c78d270ade0d1c3c88d29072a1e5469284c7056a0774147805b03ce1e1430e840d07f20bc443087af0fa61fc443880d702720fbc04b8107036a074c610428f8f1e18942068401051e29d40d28ba0851f24b47b0863f0f1e1e4c69387911a521e54317862b0c4a103420584071896198414786bb1a42146c28f846501ea052c5468b230032357c6b7931f0e9635da147cf610f2a1e4c31c878f1a4e312c1a586610c7e079c147492d9ec218fc3c781e70f26349c3ca8625081a100435c81a5174229d462586610c720d2c147c78f0f2234a42008625081a06945d0839b0b7a076431584071e4a2a3414780171a010a3e3ca878f1a4a131c15987911a521e1420583f9043e20d441b87af0f6224b43ea887311e21d5c06c83ef0d52025c14782a10e5d3c963ca878f1a4a0acc3c98d270f0a18bc206840b01ea005c01a821f164620e42b787b3122e1c2253ac78f1e4a33647b087911a521e54692862f081a102c0f881f30462322407a8a7515193c963c9878f1a4e1e4469482e10d7a3c943698f58a65f4cbc7524f258f1e1e4469487951a4a102c2008f249ed30b3420383f90c7e18ec7568f69265f0cd418980749ec31004205878f0f2a34943c88d291e8a3c9633c827d19113a1643e841e91af235c31b4d23951a340600c8cea99f33d843c7840b07f20a6c7568289196933de3c9878f1a4e1e44694840708021ae435e8cf586123362402c805125e1fc2672c05519c933b63d988f299d7052c5914ce58e361e3c3c88d290c4a187420083f9070a16a468087271a45338e2038401061131ce205840118e607d466ac009050131ce2058401000e310c0f8803f00da09f2621c40b080209e253ac18104c219e402e80951b49276e3ca87931e963a14118866091df1c2422889170e4b23d444a45b98012001a23ec40b080e08e411f80898016001a03ac7950f261e443c787850c56189467d8cf719f2022467184c30ad611f42dc807518e60abc33c86ab11e21ec4449872513b61142392c8ef00b61e3c3928b070112338c317840d0816005c00d80f514e923be3c7879519ee022467184c30f2633e43c88cfb00ea31cc33c8785055e1aac47787af109a16e47ac86bd19aa0e64203840104e22e160f3830893b7105c28f48b58f6e20f2392c8b500eb16e423e80890c56189420584010a3e1c94003842d00ea09f245ac5b908fa1e3c3ca8cf70f2633e43c88cfb0c5618942068407080231cc33c8f451eb21af466a851f0612052c006872b846207ea2dcc78f0f2a33dc3c98cf90112338c2b584c30f2233ec3c2862b0c4a103420384010d7222d463982af0cf20e6435588ef11e21ebc3d8892d12261d5c38485bd0b5e16e41a68b8519ea339458381a1029605b439548b59e2a1e4c3c8879501121b4c330840b08021a960f8827888fb1e3c3c98cf90f2233ec67686bb26823c92044c78f0f2633e43ca8cf70f2233ec0448ce50cee11f467686bb0da23d6223ec8b5082e1e3c3ca8cf70112339425f879119f619dc2dc879319f21e1420384010d4a016c23e889b113e1ebc3d988ef12621aac1f082af05661d5c6398c430d721af499746a58f1e022467286a5002e18bc206840b01ea276c53a48b58d4a005c315862f08d61e3c3ca8cf70f2233ec0448ce50cee189420684071c16052c28c8b07025e38d42a481268113022445a8f5919d64d063c987910da133ae3178625248522d63c7879319f21e4467d862b0c4a1ae435d8ced0842147a044c6a5002e1e3c3ca8cf70f2233ec317862b0c4a19e49a98c73268229d445a848d00b602245c2935119da4d0c6759348a6871a9400b878f0f2633e4315840d080e15bc9a153498f221e3c67d839b0b7a1e5467b84c7056a07743c98cf90f0a10349a453518f221e3c67d839b0b7a1e5467b84c7056a07743c98cf90f0a103435d856726931c2448889130f5e1ec440287d5119a064c06b8615029a06c404b930f180922d63c7879519ee1e4467d867918e64d4c35280170f2633e43c2862b0c4a10342038401082e108467686bb0ace16d438489110f5e22d4283814b160e03e49a449db8f1e1e5467b879119f619dc6d2805f26622e12352c78f0f2a33dc3c88cfb0c5e1894352867719ca4d4c4ed935109054d4e3c7879319f218ac2068407069a4d5c9a1534d80ea001a4edc78f0f2633e4676879119f61aec4ed86d11ae5276e3c7879319f233b42b3879119f61aec3c28709122e1ecc41c89130f621f543ca8cf70d4a19dc672867918e618bc312840b08024d4c4ed848d050211940f38f4b043e1b640f88c4293b7016c0408a7503ba4d32352c78f0f2633e43ca8cf70f2233ec3c28d6f1e8a116c23293530d4a23c43d8891326ae276c67686bb0ace1c224edc78f0f2633e46b793571e8a116c2328edd1df211244ed84f326aa158421d841d26b3491c443535786960d346218039160d4d566b78f4508b611943c7879519ee4d4c35288f10f62244c3c98cf90f0a18ac312870919d71ae428f46a58f1e1e5467b87850c5e)) (q (ReplayFast.packedGroup 6 0x34fc3c98d3d0c5618942038401037638d4666840b080e00246bb87af04810a966a5878f0f261e5469e87b516660d340ed87911a7e1e1416b820d1a2a333c1c883b307de0aa41528a9300f2325a6bbc01100121ed4317862b1aed38d661087950f1e1e4469f87931a7a101c2008007001e0bfc66e86bd04e23b22675cceb1e0133965d885bd01ee339440281389b7f21cc1f74d5f8c961562610c40d00a630826a5cdbf000e1e543c7840d08160fe402980551abe0a649878ccf186e026c549806f00da06d44278d4b1d4937960d08bb09b7f1ed4317862b0816101c0078009002208dc6bbc883264a35be31e846a8377147c1848d31037633726afc7910f1e1e5469f86250c3a10041fc805300aa36fc3cf83850b52379468a87271a71352e3ca878f08160fe404b8299050e333a6a1c1db027a036c53ac7f3122a1f523dacd191a02041c02d87950f1e1e4c3c8840d08020fe4003805300aa29d49878bb1186e347c6908d2500ea047c69a85e10f6a054468a92030701349e1458ea88f6b1e443c787951a7e0e6c2de81d90f0a10041fc81931006202c3dc87b5101e24cc0de8753076a1c6c1c28d149a4b1e443c787951a7e0e6c2de81d90f0a189430e83b91a4a064c401880b0f721ed44078933037a1d4c2ed871b0b5234e2692c3b90f1e1e4c3ca8d3d06861e4469f839b0b7a1e14312861d08020fe40a981511a7234542d483810e361e7c1668753063224ac691c93910c934863c8878f0f2a34fc1cd85bd081a4c3c61b81070f2634f43c286250c3a10041fc8e5f1bc6054c0a881af1a7234542d483810e361e7c16687531d5a24ac19487b900ea21941a183189a3f1e3c3ca840d261e30dc3c88d3f0f2634f431586250c3a101c20086b90d761af46988cdd0a360c0c68f812b09e20ca416b85a91a2a1e7c0a88e469a3f1e3c3ca840d261e30dc2738d3902a6395a68cc62b081a101c004814a94eb1894206840114e9340620684070c56051a67cc91919ef234c3fb4cf5a40e3a82675cd7308963b82672c39b032924b64968ed899b332d446447d78fe6245446647b38f661f5a65ac939101d322609e8805032924164908904989749e41684c43862a01d2610c055261d24b64968d6c93cf3be479c85291eb5213e3ca87910f1e213c4f38d3e97433b147ad840707f24cba591c01d1ad92a363c987910f1e35043708d3693cf19ec64d484f8f2a1e3c427492d88963bca441c7950f2619843c78b33189a346c00f8d6c90e33b349328eae909f19dc33e8c968f5f102c203863f046d1ea608482858dc238f20ddc6bd24dd06d60da878f0f2a34943c88d29037619e46218c88837706d473f81bb050a1e3c4f387930f221ea467b8f590da61b4417084f30f5e084c4278edd10c31194216484f883e212e99f81ec8f5f0a143d481b5109a33dc7ac863f1d4a1e4c3c886d103761e5431586250cc2119428c931f000e33947af47a9909a06ec0da8625081a10040038c4300aa068442541bb850a06d43c787911a521e5469287930c4a1034205840103761ea41408c890cf236946b781a517420174546802b005a19823d4c1bb036a1e4c3c78d270f2234a43ca8d250f0a18ac206840700b6002467b8d6f1a86052c33c8b23191215bc1a680790e122a3448d82b5098e036c1ccc7b70fb506ee0da87930f1e349c3c88d290f2a34943c2862b081a101c2008017109a052c591856f069a06ec546807900ee32245d086791c164d1c07b86b919e906ee3c9878f1a4e103420380170c5621340a58b23069a15bc008805b0f5e279c3c88d290f2a349415a84c7003606ec1cc8c8883771e1433c81bb0d563b74478841b0f62220c48987a90e12208c35e81ec909b102c0da878f0f2234a43ca8d2508020a04644867926651ebe00b878f0c5e18ac206840b080e1ebc07a8d228f5f084c00b8285002249b221bc0191ad90a160da8c4305090e66200840b036a09e2142c78f0f2234a43ca8d25191219e47a241b58f1e06d462589e70f26349c3c88d290f2a3494205840707f20a146668f150c7e1984224863d0c7218ec14d8335196a01d47ab82030cde3aa47578e950d121b84177c437051f48ac31b42859e2a1e3c3c98d270f2234a414786bb1a42102c1fc863f0c7a18e414d8cb51eae1d443c783f90c7e102c14d8cb50f2a1e4c0da86611a4e349462582b3069618ac312840d080e147c232814b1646076c17786891d520a1425c92b885df1e3c317861d094e347a147cf4b0c7e18e467c41b5851e016c0f3878f0f26349c3c88d290f2a34943c281b51a3215ac26181bb191207c466c86bd072a0d1c38489110f5e218417782711ed23d2a138c7930f221b4a0ddc2af0cf20e6413886ab256a21320dac28f00b6079c3c787911a521e5469281bb002e00dc54681dd056a131c06d87d30f5e21340da8cd903e2322433c839904e106d63c781bb00722c8c01b8a8d0f26349c3c88d290d7a06d20ddc28f001e1e3c3c98d270f2234a4312840d080206ec35e8cd903e221c4425c62f081a102c04a809300a603ca0ddc28f001e016c0f387930f1e349c3c88d290c5e18ac206840b080e24b454680f300a606ec5d080930b7a0e6c0f88cd9068e212c07b8cea9097076496a41bb8c5e102c20680f3012e0a3c02d81e70f1e1e4469487951a4a1e143158625080e100403e8c89055e) (ReplayFast.packedGroup 6 0xa24669484f80b6068400b86b90f221e3c3c98d4103761e140ed834d0ade1c2448989150faa213c9a78a94909f1e443c787931a8215bc1a681a1002e076c35c8f150f0a1c2448c88d30fee04ec083828508b61034315861d07f203740e98c390c76042c3dac5591a6d0a161388f15034218fc35c87910f1e1e4c6a081bb0f2a1e14317861d08160fe468e8661098615ac31e8639050a1ed459a803d069a037438484af0542244c6978cd3122a1a2415588f10d511ed63c8878f037618bc30e840b07f2001c0198c2100a62a542538299187234bc669809b0d12377a142c4011e2a06843ca87930cc208c43c8878f081a189420581a517660a1459a8033152a09dc3c8878f193601746d282691b110a1678a81a10f2a1e4c33082310f221b4c3c78d1d002e1ae46a081bb0f0a18bc312834d11de105c96c84850f6a326a138c1a1002e3c5435c87910f1e1e4c6a081bb0f2a1e1420686250802002413881a5176607641428d1d0cc2130c2b5802f00562cd454a834d056a1c2448989150faa036c02e8c7319350a163c8878f080218942068009034a2ecc0ec800b002e1ae43c98d4103761e142058031005a2cd454a834d0ade0ad42638709122624543ea80db00ba0a0464d41a19e2a18bc315884f1ade1e443c787931a821034203862b02962cd42b7834d0d721e14384891911a61fdc0ed8865020e04ec4278911125e226c31786250816100420b8a8d1742108469481a1034a03d45d98a95050a006402f8cdf189e4b640da41a1837612fc3c8878f081a1894200805b0fe206845d985bb08f12e863c8878f109e2a343c286b9081a101c315814b166a1e4c6a08865020e333c31284011a6610c407c8bb3034a01cc66e4a8d884a4d02432cf150c7a213c3c8878f081a101c315814b166a3c54317861d07f211ac43285550c762a3467d863f0675213e3c8878f0f26350435c840d080e18ac0a58b35069a3c543c2856f0e12246446987f70f2a187420583f91a3a198431d863d0c7e1b4c11b9313199a07cc19a8ba119f6213c6948d210ab22a32690c7910f1e1e4c6a08b350ade0d340ed840d0c5e102c083813b00362a5407a8d1f80de001a68dc0550b7110de21b8c4e9a2b11d42468d289a270d2c1a68c4f00722cd2477c4c30ad623ba672ca8d19f52c8e5918d1c909b152409241b5909a06d266ec7930f221b442138006975f003422c842c951b1e443c78a8d175e34da667c1db069a15bc09c8cf90e11202e469880a983318f42374bb188b201025d7c10d1c792e5e5d88baf172e056c5a94bb1976230640a98d12992f367c72d81831c112066210848c8f6f1edc40c4b6b836a213c5b54c89a56e1aaa61ac459007d2ec60ac815118692dde3c78bb116ed31361b7825c97631e443c78cd319964cdc6594b6b8f1e102c2008da504fa29865b58a3300c629825b5c05f00c22daa3a0cea11e9e0c4c76141bb8f2a1e3c312840d080206ec3a081a5176130de22c803c909b213c6d24741837618bc312874109122132549c1d915252cce2b381d9069a03e4549c13d100a0642496c09d1bb5220e20383f910e70ccc32483368f73139c28c47b58802102c13b81b5109e4cca3a0c1bb081610043a087b51b491d060dd87950f1e102c20080630e811ed613e884e8f5f18bc312840b080209f4244884f03691d0613e8c96850b0d1c0ec856f01ee04e20ddc7910f1e1e5469f87931a7a016c3da8b3303b615bc1a6828519ba1d046728625081a10040d081bb0fe11ea63f88625081a10040d047418f2a1e3c3da8b330f5e30dc1428cdd037618942068401000e014c02a8de501ee37bc0d48db0850b06ec3c787950f5e30dc6a587931a7a1ed4599834d0ade016c3c88d3f0c56189430e840d08020a143dc86490f523334003805300aa21cc0d08bb10b7a0e6c3f980f91a62220c083810b021234d403a855709ce0b5c69c87411a2a054c73048838f1e1e542008625081a06ec1428d4b0f52001c02a81a117621ae43d78c3700b6349403a832905ae384c0a88d148f5306ec3d480070f1e1e543d78c370c4a1034200805300aa378c0d08e5f03522ec46908e3a8f53352c14286490f7206ec3c787950f5e30dc3da8b330f2234fc3c98d3d0c56189420684010d7634c428f851b000e49c402a81a11762347c72d815102a6345469c82d709ce01d43d48d3490e71e543c7862f081a102c2038017048203cc626801915251ee631f8d4a850b352c31f8d4b050a18bc3dc862b10e6192c236483991ea20e2439c28503761ed4203840100760bfc14281bb03f601b400347f383b632223dcc1bb0f6a010444142858f1e1e546a5840708020bfc181863f044607c464b87b90fe60a12432c7930f22498a142c78f0f2a1ebc61b87b5166601d40848d4b0f2634f43c8862b0c3a192c32486d10a22154c69a812905091fce3c787950376352c20083f9041a333c1218d150fe20e023dcc78f0f2a352c317862b08de346c325892c8f630fbc09d8873054b24543f941bb8f1e1e543da8b33080e10040078011037609c417f878f0f261e5469e87b51666003c00881bb0d720d342b787851aee1c2448987b110e6243c3dc886504e21ebc61b8d4b04020b34152807502120ee418c41bb8f221e3c3ca8d3f0f2634f43158625080e10040dd47af98421e3c3ca80070022003c3da8b330f22))) (q (q (ReplayFast.packedGroup 6 0x116422d8f4b086f382444a8ed8836f020c0d087910f1e18ac312861d036e016c00784ff1a3a10dc7078e090c7e115c6fb851f1bfa34cc27a8e05000e13bc02a879f0b5110de3c8878f00b613fc68e840d080e18ac0a58b350192020c0d086250f522ecc07c8d330a3e115c248843689ff1e3c3c8840d080e18ac0a58b3503421e4c6a081bb00361fdc6b988951ab106de3c78791081a101c315814b166a079c04181a10c4a10040d284ff176603e407b8d3319be147c0db805d00be326c69481f10842313c31e8b22836f105c3c8878f0f2635040dd840707f2353c3fb80191a3a313c21092dd0369020e041878f0f2218bc205840d036e03cc54a86091bae35b40658d9e8c131e3c3c8862f081610340db80f3152a18fc3fc44ff9afe35640658db0810706dc3c8878f081a18741fc80831872074430487f081071e443c780831766016c317840b081a06dc0798a950f2635040dd862b0c3a101c0a58b350c121ed420b87f71a3a20f400c8c4f092236c404e84fe907b06dc3c787910c5e102c20680f3152a354c6b1809b013a226c6698d2f0d3e35c23fbc56f098e0ad40ee801b01b611443ecc7db10f622623dac78f0f221034203862b02962cd40d0862f0c4a11ac28f8d1d1a66006c07c8d588c1306843c8878f0c5e18ac008800f08d613f46758d1c81071e443c787b51872182404180068f6b1e443c7840d0c3a0fe40e887f10107004404280831742326a304c78f0f2218bc205840d036e03cc54a81bb0c3a01c403984a9193634a4697867b125912460d087910f1e101c2008bb301f203dc6998cdf08420c240f88094836f1e443c787931a8206dc68981b7109e1ed423286090f1e1e443fb8a9503ba005c24888d30fb2036406d8a8d11f221ec41e88f311ea245c3c98d410f0a2194627803904622cd42b784fd0e112a3602d81bb0f221e3c3c2862f0c4a1aa4355889b1a2a3b42432c05b0f221e3c31786250816100410f81e7091a0a046948061193512463c787910fee2a540db87b508ca182442780170f2635040dd8785107623dc3548681092208041148c4f069608723fbc1b70f6a1194427801703421e443c787931a821034317840b01e200dc01a805b189e2cd41a581db0ade21945468d331742326c03e8bb301f2183409e83930fee337c4698ce31076079c10f4ba18f1e1e4469481a1037619ec7ac8edd112a382a546c1a10c56189428f48658f221e3c3c98d410ade016c0d0862b0c4a020403f8c9b17660e5c432860d81f216dc3f94609802e06843c8878f0f2635040dd840d0c5e18ac312840b0c1a182426384bf152a34a40788037006a020403f805b189e2cd464d8bb306960e5c3f980f910c91ed60db884f03761e443c787850c5e18746eb8ef311361ed435484b909fd1ed60db81a11e96213c00b87910f1e1e4c6a08407080223cc47c88f510f620f43da8b350072313c1a5821f03ce23be704830905da337a3dac7f5122e352477987910f1e1e4c6a087850c5618741a6856f0e0e04ec36d852f020e1ed2427c1bb0f221e3c15982b5189e00dc54a41b7802e06843c8878f0f2635040dd87851a3a130c2b581b7166a213c7a58dd71de6382444a8451112e234c47b889b0d52480415a8c4f00662a5244dc7910f1e18bc30e8681092612bc697489583421e443c7862b0c4a105c2808864909f1e3c3c881b7166a1e4c3ca8661045200cc54a87f98c721246317861d08160fe442741b7836e041c3c8878f0f26350468e856b0376130c00b87950f0a076c1a6813b0fee1fe4469887b123222643848451082e1244330823109fb06843c8878f0f2635043158625080e1004184851f19be1afc69944918f221e3c3c98d410f0a0d3468e856b002e06dc08381db027606ec26187f910f6226422788d50c5e18746eb84fd0c2a124427fc4a91a5d13f60dd87910f1e347426180170f2635042b5810703b60d3409d87f910f6226422884170f0a1fdc46989190e120684315862509fa21920dbc7910f1e347400b81a1081a18741fc81d31872340459a84ff1e96375c0db8e3089ff1e3c3c88d01166a347400b87950f26198411888950f221e3c3c98d41069a06840dd87850c56189420384010612337c27f88ef1c1e105c07d8864912b1e3c3c88d01166a18741fc840d03a630e468e80170342276c70c81b71b7513fe3c8878f0c3a0fe420681d318720bb46f48db1036f06dc0eb87910f1e1e4c6a0856b0376130c0d087850c56189430e834d021634dc2ac86db0e0e244c48b8919122a23d446988cd112a1fdc30a8451027a13fc20b88658a3e34ca427c4af05421e443c78d2f0376334c34487910f1e34bc3ca8cd30d46027c6ef428591a61f62138c2b5098e035a0d0cf150d721e443c787931a821e14206862b0c4a1874203840107f2068400b863f050a116c13881a5176607644278b35069a15bc384891911a61fdc09d81070c76156419d8ce4909f1e443c784010c4a103413881a51766076478a81a1050a119400b87931a8218bc01a8039152a313c368834b109e017c97c8d28909f06ec26382b50c5e1894205840101b61f64469883b043e079c140848d036909c678a81a1050a09c431f80170f221e3c3c98d4103761e1420583f900b6213c59a803500722a5462781dd056a131c1a580db0fb2001c4698053107623dc14c821d0d52) (ReplayFast.packedGroup 6 0x37445f58f291de63b0c79a8e310a520c5493d47418f1e1e44312873d0e7e37443a08871189e18f420583f9053601642038401066a0e040b980c7088a33d4591c6e11e9d21c63c787910e7e1cf42c2874118ae01645d9840b07f20a6c3ca862f0c3a101c20083350702129c477887100ea33a45918f2898af0d8c20383f91d523d943cf931f06fe3cec19a8ec7062649ec290852d188638da3a0c741189f1e3c3c8873f17670dfc3cf8e9a8e83190c31c878f0f221cf42c2873f06c610041fc83810b461d02438cbb31c3a21c418a8e8c8e833b0c7798f4f0e824a1479a48899c3a14ac74e47239de6104c21e888912422104391825894db29b47a74c43838604aa5f6c41324612376209852911ba13925f5c059081a18bc2058125000e030468c802901e92ece4388313062e38825bbd27d041118963128dd102ea2e840dd8f1f1d360a2420583f9053601647948b23166b18f478a4b238c5e18ac30e840707f2129c477855906761b82347c76d0d1d1b863c9878f0dc129b67a48e311d861db462148f39a5a1a1c69546e191e61b8436f86dd19451b863c7879311e601d43708cc891df070c06348e59242239246dd2a704151cbe47086368e4709847a2826d04d2367c73d800f03f5189639780838c4a18742d4840107f20e143918f311e2a3c7c20583f90c7e18ec14d8f290eda020a391c6250c3a16a420083f9070a190c9048f311cae1c8c1b78e728e5f10041fc83850376189430e85a91e62395c78f836f05122ecc74d8c730e5d210e008842c8e5f1e443c78d031a0e1c7c68241bb8c723c5202cc059166a1e7c74d81758c7e3c5202cc40b11de025c1fc8b23053e1e54317862500b201546ce8b771e3e0a2c0ba84891e321cbc13681ba82eb2c8c02c8f1f0cd623bc1458f31012e2ddc205840d0c5e015407883f9053e01143c7861d04c2096c421890711b605d45d08f290eda330c5368083013a4c5c5f64ba18c763c52041c78f0106332c3938cb282eb3cc404b840b081a18bc02a80f10f2a1e440ba8171174229ac660872119552e863c789c10c6d29ae3428a6b013a2faa0ddcc570d0a315202ccba108020fe41c2840b11de025c591829f1cae2ddc78f8f3100b23c6414581bb06de31640398ca8974323bc04b8b7708020fe41c2840b11de025c591829f1e3e016403881ba964723bc04b8b2291df1e443c7840d0c4a187420083f911de374402980570176068c6ce8e5718e63a6c3cf83850b523cc46278b9706de3c641368ba098e718bc30e86450c96129a627cdd100a618bc312840104c2015c4778e57081a068c05d80450f1e18741fc83850b523cc45cb872306de0974421890711b6313c78f84a70eda191c7944c4f8c86493a5d0cc210e3e31ea5bbc62f0c3a2c8c25648ef808a1e443c78dd100a6015c6ce8f190cce09b44778b770f3e1cfc74d83630c960974904921896ef3c7c02b8e570c4a1004206805303461e3c30e840b07f20e142d48f3103760a6c05c8ba08377395c798836f0c4a18742d4879103761db479486491d360a24657871f196106ee3c781bb16ee1a2468348ef9cae1e543c786250c3a10041fc86450c821a8c74d8f2905061e7c1c285a91e621c8c1b7923311de21047608c3992420b7c4149248984331dc3908c9497671a2c34481ba94cf299c54480a314812e865cb86490eda3ca25b5c09d013e2fa259ac7910f1e1cfc0ba873c964718bc30e8a950c8612a23e5c1a90156000c92887ca952b1e543c7840b07f21a8c3228298951b076407c834902790ace3c682b30d5506963168621074e06924edc2c101e124b62f6878291e732946688cc691df0c4c1b5820b2422096244dc32505be0f140914895875e1d9a407c4c909511f46004819e87c306fc40789390fa2200c06b83e10325219626885c10c651aa63c686a890c3078c08e81d2909f1364078483d8f220d6c36587148ff307840d247f7858209f23edc39b0ea91f5e00688608f6b047c1a981a08f5f185c30d84888f5315cc2f884cb0c651d5e30a8cd9038118260ec838f02b206422dac563021604e227fc1dd00be16ec0ca445b8f1216d43608756836f0b9417690b2836b0d342b786150fae04e20d0c577028d020e0da81a1246a020a0d0c1a10012003c0db41b58c4a18bc0d084850f221e3c20584011a5209f464d81b500c64cc45d941a18106103431786250816100422d81a1000e014c02b81a309fe03d431786250816100413e848916d513fe2328489085906860d087910f1e1e4c6a0840d0c5e18ac312840b080e100400680110026069407a830902962ecc54a8cdf166a03dc7078d590d7e006c69984251a3913f6952820889231224215445b81061e443c7840d0c4a100422d9271000e015c0d18c971765116e009845a836f06843c8878f081a18ac312840708020c240a584fd0a3e337c59a8e0f01f634ca041c1b70106116e0d08f4b1cf61e443c78407080223ba041c63d010510de1a5821e836f079c04181a10f221e3c206862f081606dc54a80f301e2002c24889db08b618f421b445b9a3e10b20dbc083034206dc22d87910f1e06dc27f80170376131c04184330f2635043c28d1d0ad6113c44b88d30f5e23dc9a544ff802e06ec26382b503ba020c21987910f1e1e4c6a0805b01b61f6c43d889909fe34742b5844e89ff020c248c1a108b7)) (q (ReplayFast.packedGroup 6 0x1852428c8c90c290fbe43b83ee8f5721d41f740038f56000a270c41509c1139620a84e4837b075c0de41bf83ae06fa0dcc1d7037103660ee80d8887b104c21e41c183ae0702159c4c30565213e2fa88608fa307843e8480f8bd6203a3c7c78f125920de3c992e08f231e4444a483183ca276a414c1e5109d06860f181a08f9f004c21747cb873e4bfa22dc39508b509c60ee82708c1316c430447b583be4c5a3cac4d125f103d60f280f481df079407740ed83ca03b2079c1e501e503c60f280f0833f07840cf419d83c206720d1c1e10345074e0ef81d2839f077c0e746b58f2a1ad2359c7950d651ac63ca86b08d5f1e54357479f8f1a48020a5c1e3029505160f18144828f078c0a347698f221da238cc7930e311e0e3c787828e2f1e4c38b47158f261c52389c7930e2507360ef81cc83a3077c0e847818f1e1e023bfc78f0efd1df63c7877c8ecf1e443b347658f221d923b1c7910ec51d863c887608f0b078c3da4741922a20da370c2d509620972347c3ef0c2a49d443c462f90de0fba312c3ef10f621e230ec2d504be12c6964885a895f070c060408f80a6037404744ab83864caa21cc05711dd0a8e258861b09550a7614e83f505451036334868e8817104c27e440792722142200d22910390fe6006846c861f19a43b68870861b48bc21c41bb918e1f3a0bac52f0879020e5fe809d14e501d602687ca80b305d402c8625012e102c20383f9053201d40dd80830c8618f43238a6d081a0cd459141bb80b21e443c7840107f21cfc39e85a30701020e31281bb081a18743178097095e102c1fc82990f221e3c20384010706279c6618cc119563c54390863b1ee20cd43cf407588160fe43128097053201643c780830c8618f4323840d1d423d247a7931f00ea3d4c185876d04162704418886d11c20c3a041c0590f221e3c0dd8083061a168c39e430d8c4a025c20583f9053210344f38f150c763ca430e862f0c4a025c2578793197e01643c88785080e0fe436d879f0e820c3419d86e11972041c16b811f0da6325490f8c9f15e2139c66780fb196d1b863c8878f19863304655830d0e423acc46d8f0681070164041931f1d35020e31281bb081a020a03ac63d0c86016437085491e9201d47a9479f99421d063c9878f19861b7c65f4723882610f4373888d0c5723a4484447d91d22492187cbb31e890c363c9878f19861b7465f4059966a0164324830d0c7e11f2186c40b00b219141fc8625012e0a7c315861d0c92154c31784af13ce191431f87411e9101665d080590c4a025c3c9878f0f0a18bc315861d0816101c1fc8553066a06ec25782a1081a1b847818eaf1d9a3d047b28413092632e46508cc3197e148c293830d061e3164383871b12261dcc48a893c88fb3bcc7a785291e69016602c86410c761e7c29086fd05be11f41b1872313ce1892391c625081a3d2433587228f3f189402c8641081a025c1fc840b0542187431784af0c761e4c3c8878f0dfe0c2c1968c731112082c418882910da248447088410f3e1cfc64b88f31dfe3bb433584150c6d325e3c8878f1986330465587211ea51e7e31286410c7618743178097095e1e3c3c986ff065a31cc1b1920505ae1e7c1bf8c97243e23cc77f866b0f4123ce24988f2992f3db433687a0992b18743178625012e12bc3c8878f13ce330c6608cbb243e1c7c7b6479f88020fe43cf83849113222474a4c738f2a1e3c65c8cc519921a147a449e798e63c7a02cc625012e1e443c7862f0c3a102c1fc80591e063abc209829913ce12bc7b2849318b21cfc1bf879e98b31e44312828719821e3c661866b1ee21c8454ad2190f41279e31c8f4e80b318ac30e85530c4a025c317840b07f20a6402c84af081a1b841858a9518b23294335804f24ee20c4414886d12422384420825b13ce32542498eed082a4a4264ac7950f2232f433c8cc0952b18743178625012e12bc3ca878f1972331466486851e3d10361438d2680b3189404b862b0c3a154c31c8a95091e326c64b830b08fa32540278ca5050e082c4178829118e24843e788410156069c6548ccb05ba103402c81fa881b103431584070016052c092405980b207d40034ccb86c60b5c12b8cc784c207e2654c625009e279c333825b04d239dc2948e6e994b3a542948e9c88fb016423e4c958c4a3bcc7508c9511b5326e315861d0aa6101c1fc833b192f102c1fc8625012e0a643708639192b0a1c7504c7b882610f4914884098e7124c7754c599dfe14a479d4c57882610e240dc1ef0c6e4cd440d4a6d8c8e0fe420383350c7a190c2a48a6d1ea501d63b680751d420c5c7184c4f8cc6497a473c8e711152ece332863691b7104c46d49238826485410548f39e7614ac71b48e7920e239a441c91d103607aa438c7352446248a3a0c7950f1e23cc65c46258c4a1d044388649189d21c620583f90e821924320829b0c8e1e3c3c886250e7e1cf402c87930c5e18ac30e84010702168c2538dd111de220c2aa86fe8e8318943a08871176637425f5c32902552ece3c787910e7e0dfc325864506c618bc30e9209094e2ecc3358beb050639cc72b4beb80b2001c206861d0816101c1fc80c70186073c19482db042207cc01592f09767191478f48718e82192c322863f0f1e1e44312873d0b0a1cfc1b1862f0c56187420083f9070205cc2d184a70aa6) (q (ReplayFast.packedGroup 6 0x123c62b4f3b842607f279cc411247d3cd62448011090533fe2f383bf260d307e1738ec2973f2e7c60f815119fd3cc62d181789e532ce45e98159178d3c9627385a69e3f037401e4f1983263c561388f078f662022781c34d0ade1c1c3548ced122d3c0600981fa9dff0dbc12f4ef984d207aa779c31105a13bb6424825c9dd748ec6664ee180ae12ba76ec4110e5d15462a883349db334440a88bac9da30dac30e4ecda6160242764c3290245023e004808e8fb31f642274ec7a5d22182762c44908393b0e92f8ec1a4a60b4268acd1508393ace02780a88ff706a402681630ff60462757c413247d06ee0dd80aa9d5b303c5fc810d15713aa6923841e85df1b741774ea586d64952750c05304f93a7648789370ee539fe0058e7e9d3706f474ac7b70c291b963b686e49d1b21c446b4e7f844607ea73dd2ad1c4139de17681ec9ce7123c46d4e6f89ce1692730d2b1040d397e18582e105b5396e3358e209caf21f420e4e478512081a0fac1f505b938f69a2885a9c77015c0bb8077017d3006144820a96072c0c0858c008d071a0c31b4e3783d638d6933881c9c630a2490b4e218096096a70ec6a10f0538661aa87169c270aec0788d1b01e5383e0ee886f10c21ecc15280d907ca04f2705c00501e203bc16280409c13188430c857d0aee4c0a702c5bf0b5137f6009842c9bef0eac13e4def879e07426f4c03906ba052a6e3c011085d37166e28dc70c6537962d184ee9bc70b7416d83630616377e909920c9bb7031c0608dd7857603d2689cd13111537461a78336997b0da465e4dbb8bee129a6d8ce311c5e103a6d2c1231b3f15dc0a54d9d8f86492a6b9c31304111e3e3c783cd1ae61da26c4c317041135fe2908d7789e613b26b9c6170f0535c62908d6f8b4613c261ac261186935b618a82d482bf4a6c3ff815e9ac70e9415b840e9ab31d1c39f85c31a39354e3678744840b0c4c1024d4f89ea1b1a6a5c31305a1352612d826103f6084c10346b780261adc163842d1a83134c97b4d3fa49a210269ec553024934e617b837c896307f40fd82e104c20b44258825a9a6f15f40a342c385861aca66fc3130412084c66f4d358c5620b266fccdf03f934ce09185770aa534c695585969a5f135401f4d2d8ea216bc3474d2b88963e524f3c42d2452279a694c5290875349e1ab823e9a4b0bec16d46b780261adc16382c303f5348626a8830999309b4033409588ca3322048c095000a02423c7c7450e7e0f343c74d1f8e8e1cf41d187689a3b0ea43b44d1986aa1c5268ad33f03d5344e912825c867b12c41694339867a0fcc19c4d0786d24982682c511085d3406288843099f7166c2cf863299eb1d143b483f10f0533ae92d8ccc99d314442764ce581be022a671c7990835065e0cb817699bf0b841684cdd911e10ea0ccc17903c206643194a73a44a29ca0ddc1bb108d3366006803e993f0c5464f47c78f8e2212669c2bb053533460068459085d333e1a6868e999b085c0f54ccb8516485a664c00d085d3316264842c99870a1c660c317041532fe9718118997b0c4c30e4cbb902e0fba65bc62b09c932ae143820a914f229c4374ca9802210bc21685710b8e18ca652c5750e29327e17282d099371124279842e992f085c69d4c9586c60c2c16f4c73850e096a62cc26903dd312e06e803e986b084c0fd4bfd844607da470c8e10c6d2ece21d929709c12ec60978ba1822a2cd63f5929a96671e9c42e82d086fb0dd416e437786ee0df217ec7470e8a1dec3ad840e84430bf411081fc96470b9c168437d86fa103a546c5d1075e1fe2539c36304b929b6438885694d7120421849e7889210ea4edc44b087524e610981ea925f492c3cb922524b60974496c1ef119f0d8c4674925875a1da2490c2e31225247627c82e7122b312c270491385a2242692e81ee920f0ca416f48ff86d21b8247dc36905a60974170826103fd23d6468894091e70bec47148ef802610c2474c4150005238e1bf82dc91c322c427048df802607fa46ac79b245210ea469c00f0fe1233e17082dc8ed7105491f44e58dd213943b585850e8d1eb620a87ac87c307641f0433f87760cfa466c1d925a1063e0ec818e9197076498a48c98d1629aa0dac1db0369231e0ec92bc8c1b15a430648c58b6e2cca461d30125e923062b48a8c917b00345d8487b801a30d22dac1db0b691f6e3c487da8f271e4c96f441f8822107a384c78b0e111c1e3c587068e071e2c381419383b2064a0c8c1d9032106560ec81948ee71e1c3b947758f0e1dd23b8c7870ee103560ee80d4883b104420e441b8822106a382c78b0e0910ee209843a81b7077406d40d783ba035a355c78d0d5504f60ed813c826f076c09b413983b604e209dc1db02751d4e3c487528eab1e243aa46a78f1a1a9a435c87b10d5203643d880c9153234c462489791a622a2436c8d3112d205e4698816800721b4001485f90da217a3f7c86d0fdd1f9643687e48f8f21b43e34801918e20023f6c8c70fd91f8e46387e28f8b231c3e247bf918e1efa453c8f5114d227e47a889e90a723d442948b7922a22f244ac915116d224e48a8892911324bc46148799272230243bc8e911fd1ffe47487fe8fc323a43f04875920e238a3e1c9070f851ef649087bc90e3247447d463791be18da30ac8d50c2921be467861490c3233430a485b9196) (ReplayFast.packedGroup 6 0x2c6459089c5252218ec74f4869883a21fc44287bd0fca009c08182b1072607a456b8087162a16ec26081931e0e035a433c1e303be06e455d81e1154636546cd8799029e026400783ff0812219c434841d10fe22143de87e5004e040c0f4827915ad21a60f2800503be078c0dc8abb03c22a8c6ca8d9b0f32053c04c8db7017e0304007840507fe0fdc27985b701fa13dc57c8e5905fe13bc16b8afd077221a40c9839b163e1ce41c2486983c6077c55d83f71006202465a87b3037e09c42f38b1d16421a6439d924c90cf078c0ef8abb03c22a8c6cd800f080a0ffc58483b5071e219c27985b701fa13dc0c98af91cb2200c17f84ed196a21a416682df037e0dc42f3871b1eca2c82433c41d110a1f9408182e105c60b74724479983c6077c55d81e1154625a4004800f000a219c5688177161205443cc4ad1800a003c004886703c6077c55d81e1154625a456881791636054c3ccc7991c852dbe16b81228f331e645ac4ad190ce078c0f08aa312d20c64568879981fa1e62568c40507fe10240f18af905fe0b5c5b78e171ab64bc420283ff08120fdc0f18ad116f7085c6d8863f1c352dbe0f18afd03be2aec4b4810f16322d644e28e63062e39e431d8e8696b31e5c92d81e503c2338c0f78471162f098404849c58c5a187c3248d5e90cf078c4b48d611cd21e5c3dd8027042e3a4431f8ed68633078c0f08aa3080a077c1ff812502461ee458b80fd1c962be20dccd9b0012003c6ca800503be078c62281b91ac204bc00c8e23024a048c1858319138a3b2443382e31d6927162908d61025e388c316840503c2189c2048e91046e102c5ac8ecf01f2152428c8c4890cf078c0ef8123061610141ff8ec91d6a0bfc4e28b328633078c0ef81b91b2a366c0048d61025e388c0918019000a003c622862d0c3e10140f283ff0c62189c6c08ec91d6a0bfc1718bf11882026410680bf1b8906e60028d9b001e00240dc80191acd06e62088c45080a077c0f083ff0812078c96d931516862d6411b820116de08340918b8102120d041dc8b7b05fe0b3418c879710ce205c04c805103712dee0f08b7b05c60b6c70f4b6f83c2077c5a18c45080a07941ff80bf16de026c6a8812f1b6a3b246e082ff05c62dea622c40503ca077c0f0840903c6357409780191c2e048c6228b4316b208dc10680bf1b722dba622c1e303be35740978e170246006420281e5081203dc6228c4117e208dc10680bf193a36e604d8db8988b078c0ef8123080a07841ff840905fe3b2416b823702ee31145dd81511c854c7e1d983eea62f1e9416a5315a48e496c20e80fb03d94b6e07c80f71e891ee631686270f7136560088d9a9b03011420281df03c20ffc20483f703c63654009801125b608dc6be8d4d1b16085c5ac8bbb15a2053c09780f71b06360462081770246392e16b82fe9b2b0114316840503be07841ff862708120fdc0f18d951d2235840078e69046e37ec10b8b5917762b440a7812f01f2392c7118c4902f21ee4092531386ea1cfa94bc4cf252d4c3e20887a69e4b16fc2f48f24a60f015c0e184ab260b05dc980c5c50ff14bee5228109142d09fe74c83171c5109ee13d83fd04fd4be620183fb069e09f40fb52f5856a131c3544a75869a15bc09d8a7501b14bbe04d83bd03814b861a882b9041a08fa96fc34d0e094b762fd81d2a5ab10448c952c5a5aa0b7c96283c503a2151496852d5879648ac0e892d18bde13c213ac59309c509ce1398275070d22ae455841ca5930f342f986fb0f054af69a28834a56f15d438952b58a561382955c3d30bf60742953c5c30ecd4a963b386d6a52f0aec05b80f0a52317b439d877ea50b15fc2bd87ce9c3b0f4470e527b8bd20e242b985710f9d48ce2f49232a4eb1d2c3634e3d9c7a1d4a937c5cf0ff149b62e587f8845f002c11781fca4cb15c42ac525d89ae1ad2928c5c70711493e0fd83a503f9122e26484ac890f122c311848697fb002c5fe524d8bee1e02924c44b083538762fb8e1ca47704bc0134de98b0237a2120c65f048148ce2b98864a4631fe40bd522f86a2487a915c3cb0242488e2fa81d2a43f0afc1cf8386a433140420e5217887e12a290ac1e503c648526face45030637d290ac00b24293b260ef81e31d914856111803aa413013c0015207870605da675c217040e33ac4134b2583ca077c0f18b25142e02745615205899a1a6415e86b4a407135c35741cd8bea07323f7c7ef112148062b885f107113a963368ea4a16748a43de920f0876009c1048521025a0c2c0934f95878a17bc0b981ce855f19e41574f718aea1c5a7b6c57109ce155a3c9c54b09d90d7e1af87929ed3046c0a346a7868e1af438242af855e1a9a7b2c5f3079a1bec3bf4e218cce38827b0c3ad0ecd3d7e2c1836102952d865b0805f00c629525b0cb6100c228aa7adc2c901e93d662c181468ca3194497b4f5780121fe228ec14702961f5c28e851f0a9616fc2784805900a04e27a9c5830e31358e2e085c709dd016602c8d6285fb016417e4ca980b232a20ccc059033133ee02c8cfa86ef01641bb486580b221923d4c0590f513d3e02c92fa8c670164982440f80b24bba1c4c0590c650e1e02c840e860f0e1c1f88388860b0c1c1fd83048f331e6420e4f4b9db230ca7a4c153172932ce02387a6996332c4659871f195d3d16425841c9e83))))) (q (q (q (ReplayFast.packedGroup 6 0x189c1ff876703be07540f1858b0b2616445c58cbb19e61e2406981531a063ab460785630a67218445b853281a71e240ef81e3025207940ea81e1168228a45bf8b8d02120d041dc85630a6638cc45f88bb0e9a4ce4317885101a604ea5c5c1df03c232c232dc2ef0c4e0ffc38d876703be078432d8b8b1963056c0ac872716a12e2e38d861f07ee1dfc36d878103ca07845c98cb11a06054c51484c709762e4434a8b8a996332c465d4c1583ca077c51e82b518252e4e0ef81e1182a054c5c94cf383be07846794d0383ca077c51e84c70976304c34a8c0a9977077c0f081e31542054c55c4cb18b22162c610c1d50e39277613881830271196e38d861f07ee0bbc3bf86db0f02189c1ff876706de196a48bc1510b7a30ca38fc1df03c2078c562815115551c763c5834d0ade3b1c383465b8d0207940ef81d503c2078c6088a791a222e3c5898d0f0f1216f41a6856f0e0e245c48c8ced25ea343434a8d030bca12ec46842ef8c4e0ffc38d876703ca077c0ea81e10c6210240f18b970f0e355438f8c1114f234445c78b130bce16f465d82ef055a0ad415882a9184234346238cb105864bdc32d865d0d32343c67e8d030ade006c262809d10de383c3d9818301a90bbe0f08b8f0c4e0ffc38d87671a2216f41cd81df1822179c1df81e31626079453c878703aa18c42048d6107de18944a1891b257e360468692f705de343c32c8cfd098a15b434742ef83c22e3c31383ff0e361d9c68885bd0e3a077c60885e703c62c4c0f28a7913ba1e1c0ea86dd0ade342c4688709098a12ec3a58cfd05de340c21f8ef69b03075431288f903ca4bd453c4d6183be30442f383bf03c62c4c0f28a790f0e18b420281d506920d041a68345188e33846878cd71abe34342638d610e2e2e0436d86f51a124afc685855d11e9358632f86a919fa23dc2b688d09abf18c42048d5d8cb64bda65dc62707fe1c6c3b381df03c22e5c6aa871f171e34441cd8c110bce0efc0f28a790f0e18c420486810d66343434382b5098e32c40f18b1303ca29e40ef8c1103aa10241fb829b053e025c65d8ce1041a311c00c83490f5703643d987aa997704241a08cbb038135560ef81e10e5a1c847a5471f83be078438f8cf39e92305a65ec28919790f461a7833a85430f4434e82a10c921e0a1b9c37305b933c613381ea98e7013c6394b4383b207740eb8a21006a2d0a64ec1d903ba012c0324c4986b215f40a5468d851619ac3464c4583b207740eb824b048e057495180a4988305a42e281a2985b18e43c14c2b824217d40e74c198abe177430a4b8186b61b3438c4b7b858203d25acc04d00051456289851507112c8613483d6963f01440014b1da5120972339c6730d8d06ee0dd825e963700342154b19909e15dc08e83f3028d1ad62e084888d271a4c26686b4962f00149934b158bf61dfa57ec66b0c6d2be62e087cf09a249ea535c01114d52b46368835b0dad2a1e16e834f05bd2a1630c861b1832111a541c3c103fe48bc0fe4a818992358c278920109dd29fe284842e94fb198c46b4a71801248d2537c4111d09299620a928292d307940f083ff0c62189c2048483012225a413c4a4d84de07aa515c1ef2562082a4b4c1e503c2003c0464551880a077c1fb81e302461544092495392a6011c0268d8292a735ec0248db690ff0bec0fe486983be078c6788c2b02122caa426c1df03c633cc6168109166120160ef81e3157e043461147b98c5a079431881e30076010c00684688f33112401e431986320f7e0278dcc87af2424169431983ca077c02280c10372053c18c84a300b618b43188ee70fe249c40048ed308d6359c22580988633079402281df0182187c31884a7017e0fdc204864b053508660ef81e3109906e60288e52829f012c6cd40a183ca077c05f40998c5a07940ef81e10c4e078c6ca8d9b001e002404c8a2b141e28fc05080f901ee29f4537851f0d9a1b3c35c8a83150a0d342b7839b0b7a053c3dc8a8102a6064c40392e90e11053e0f281df147e078c50781e1145610141ff840907ee049453f810b1c2e356c7118b7b25b502860f281df013228fc0f18a0f03c228ac6cd8009001e3654002840507fe10241fb8d551a8e37ec6f883190f321ee40508a7d1bce16dc2b4812307ae0f7c0a781bd1bd6179c0bb8805150d053e0f2895303be28fc0f18a0f03c228ac0ea814f03722d641a48219072604e4433c2a51b7d0f7e408881325760a940ca83df0271201637d929087af0f5c1ec880503291e660f281df147e078451581791502054c6f540a1880a366c1ff83f70812003c6f880091aaa001404c8d951bf6028410b92cf0c7e381a1f0c5e7077e06fa050c1e503be28fc0f18a0f021229c41ff840508120fdc6f88a4d037208dc10680bf14ca02846d7431983ca077c51f81e3141e049453f810b1bcd06e620881e503c21e5c671925b08e22c5c0f540998132380206bc39b0ea502666ca8ed31b36003c7388d9b0012359c0f181df03722aec0f08aa31b2a366c3cc814f0132003c002840507fe219c0bc817710d216dc07e8af905fe0b5c57e83b906320e5c15681931006202465a87b3037e180406b431983c6077c0dc8abb15f2366c20283ff001e0bfc16b8afd0772365418c81e115461e640a7809907ee2b5c0f78087103a2c543de84c1004e0f8410b85e10bce) (ReplayFast.packedGroup 6 0x3384177801700324b84623418b835a131c15a868f07de061c0c5828519ee09c40d48138835b0ad40d981b1035a0fbc1428cf713b9090618d815503c62c4c0f08b8f03ca29e40ef8c1101a618b420281d507fe189c1b3824106920d041a28c4719c2335c6af86ef1a1a2e5c26385e706ca1da438a835f1db21b6c67e85bd0ada33fa1b2c1e3162607845c781df1822075435c86cd0d96342476c85b70ad238f218dc15503be078431884090f1a1e1c6868b97055b1a44359424182aa0e3c1b3824103c62c4c0f08b8f03ca29e40ef8c1101a618b420281d507fe189c20483ef25e636fc1428cf706364d143a08cfd06ca311c00c88c11a120ab43b487191db219642de87db043e34340f384c70cf2036c63b805b05010d960aa838f06ce09040f28a7901a6357c1b284c71a190e3e0ef8c1103c20efc1dc8b970dde33821b3c1e102aa2e3c0ef8c1107fe189c1c9839b19ae1dbc76c436583c62c4c0f08b8f03ca29e40ef8c110c5a07541f792f319ee4d1418d8cfd06be0ab468485b70ad203e434781ad02710c6e67b82850ada1642156c6b90d923b642de87528483079453c82b1056a311c6af8d0c82ab034c0f281df03aa078438f824102a20e3c52381550bfe183c30385690ac615b42b78c271852306c61882ad05e22e5c18d83650c4a0ac415a8bc10cb630ba1b2c62d03be0d241a28bc117ee1b341af431b8c5a10140ef8943126a1dcc36d87150d721b2436742f18c5a187c20283f70dda0d9a156c1df03c20ec41db8bff0dde2e5a0aac1df048205440f28a47071e1c7c069840503aa07841ff815517820064158834905e22e5c1568c2f0f1a131c18d83b117fe1bbc61883651a86036c07b87d517ee4ba43a08709086e1ae45c2436586920ac400c81df03c20ffc204805b00ba060c794813d05021fd40f38839086d0c6e1a482b100320fbc1b2828506350ab60f281df148e075431884090d661a541568c25018a2fa425d8b6b076635143d542f18e3e0d240f281df02a2291c1588019071e075431884090f0e0edc1b2862507de060c4a1828501b618042638775185e1a04359415583be09040a881e5148e1c7c06981d503c20ffc31382f102aa0f641a0834d068a2ffc6188bf71abe30bc26386ef172e1d3436d86f51852177c3b9894111a2245c3b7c6cb0ed11d360ef81e102a21bbc5cb81e5148e131c1c7862d03aa20f468c891718661d0c35c8f6f0ea624c44998ced11a21dbc97a46ef8c5a187c20283f70dde0d9e616871682ab0d9c0aa47298c3e0fdc34e86f90f050ab631884090d2e1aca0aac24102a20bc40f281df148e034c0ea81e107fe18c4313840902aa0aa415a8be9185e1acc32d86810d321a5c60d8c25172e1d1c26285e30ece1dd448b88f482ab09040a882f103ca077c523838f0e3e034c31681d50c4a36fc1f78935054a0a142c88c1b055a2fdc0aa8c3106be1ae436589170d9f1d4c6194155848205440ef82ad17ee1c7c0f28a4703aa0bc41c78dbf054a0fbc14285911836196c617880b0c4a22e449a899d02aa0ffc31387290ed21ae43678c270b6e141a156c1d504820544178838f1b7e0a9438f80f7055a04f2283c0f909fe338c283472984820e3c0a880d303be07841ff8409122e30cc3ed87530d7a19e45fb86a51e51196e31884090cba4bda2c8c01b098a0e3609e831b8306036a178c1df0f1a1e2c6178d5f18610ab60ef824102a20794523871f0c62102400d8c1b055a1e343288c2e855b09040ef81510e3e0794523801b183603dc1c781d503c218c431383ef101613fc5cf82ad2486309a156c6310c4e16dc0ca805b0911090638f840503ca077c0ea81e107fe189c2048b4b14620ed41568bad0ed21ae418d86cb0d922df45d2838d068a03ec2b48d4706ca2d6c6af8ba9056a36fc1528863027a0bc400b801b03ce09045cd436580320ac4433813c863707840f28a31081218c41568bad0e3e2eac1a6856f06364bdc5d482b50f16189c1ff87690d72077c5a583b503aa0d94312891b0e110c6e31383ff0ece1d1c177c61f07ee18ec61642ad83be07845a583b50e3e0e441778bab069a15bc15687490e890ab60f081df01a6187c1fb8f5d055a1dfc5cb81df03c22d2c2f3878903ca28c40ea831b17520ad426386250d1e246c3a787088637077c0f08b4b0bce1e240f28a3103aa18c420486b30d021dd449e894112864ba4312870905521d3c5ba88d10d3212ec5d142ad8f1207840f28a3101a6077c0ea86310db61c1c487891b126e189415682a9056a2da45ba8ba905861a5c3408771172d0bbe3a4871f01a60bbc3a18f5101a63d740f081e51462077c18d8ba90cee19e45cf8b690b1635d400d80191736197c5ad458b83ca18c431381e30b16197c23287290075162e0f283ff0812078c021803d0462335218dc1e103ca28c40f18d5f0cb22d6c02180191ae90bbe3a4861f07ee0bbc3a2877e85df0e443c481df03c22d2c1da81e514621c7c06981d50c6210240f186db0dde1bb45c1812902120d0471f87790d662ea415a83690c5e348c18d40d38c3e0fdc38d82ef0efe196c37786ed01a60dbc0ef81e30252189c1ff871b0ece07940ea81e10c6210246088a791a222e3c5898d0b19c21e242de839b021e158c2f08341077238cc3a58e390e164bdc68682b5098e1a3a069c71b0c3e0fdc3bf86db0f02)) (q (ReplayFast.packedGroup 6 0x1cb415042ef8ade0d343d842ad856a131c64442a1876e1dca142d26b0fba1e5a13cc15116f9090643886c683e3077c0f18124838319ac71841b1a442489463941ad90d624d20c4c56f199d06163b686e882af006c63a40d383be07840bd80d31ca505561a6856f2621035e14180be81a707940ef81e101a6055406b815b02b228840d68b4d056a131c0ab81850d0206245cb83b7035d06260c2815501ae056c0ac818883574d143aa418983c207940ef8a210c721a7434d8b3b018a2d1c04f8dd4830b077c0f0815501ae056c0ac81e3152e187c1fb81850f061bdc31d86f902522d2459f810d1c5d06160c286b902ae07840aa80d702b607940ef8159144206b45a684c7056a1e340f18a9712ee034c0ea83ff0c4e2e5c3a383b70ece2d442d783910ea63d4449989350c7e18f446886251d623c142b1856d06920d0427e418582ae07840aa80d702b607940ef8159144206b45a684c7056a1e340f18a9701a618b420283ff0c4e1da40c28b510e8a2e5c2d78391076e06247a8856f0c761c545a7418983be078c0f08a970c5a0754428868f126e0d041a68773167e2d3c36d8d18830b07840aa80d702b6077c0ac8185167a189c1ff876916a20e442d7815703ca28840d68b4d098e0ad43c681e3152e034c0ea86310812062442d886f268a1ecc3aa86770cf22d14794848904f2016c0f880db00322cda0c2c0d703be05540ad815903c2189c1ff876916a20e442d7815703ca28840d68b4d098e0ad43c681e3152e187c0ea83f7068a06143c186db0312218434792e907621a9c59f86ef169d06260f081df03c62a5c2b1856f16920bc45a7418582aa035c0ad81df03c607840ac8a97068a189c1ff876916a20e442d7815703ca28840d68b4d098e0ad43c6897701a607545cb8743076e3d747b583ef0d1e19bc36088a90ac623842ca415782aa035c0ad81e103be056430f83f70baa17642c785d716922e5c5a381ab03c2055406b815902b6077c2eb8b470bb21a6c5cb40d783ca077c3188409030a28f406b84c7098a304c3288c0681af055465d80d7172615bc1a681c103be07840c28b410b62079451e80d303aa18c42048189172e1764468861512820e6499c81570d661a043ba83db0b22090460380190cb62ee20abc1551976035c5c9856f03aa077c0f08185168216c40e08189172e176446888f702ae079451e899718261e9c34192f48313055465d80d7172615bc1a681c103be07840c28b4102ae16c44cb80d30c3e07541ff86310c4e10241fb81b111a2246449981890d661e0c60986db0e0a1ae43b48cf30fb619bc91f41898c6210240c481df030a1a6c60586810382055465d80d7172615bc0f08b410b6207540d8861526720e6442888a3069a079451e862d0c62305431c85910482301c00b846d08661252120d33907320e320d8c15503be06142ea858f0bae303c605869b0c3e0fdc0d5c7830c3e18c425385471e15035e0e081df030a05540f081b10356035c2ea85d9181e0bc45cb41c183be06140f0863108121e343c38c13172e0bbc97b41ab83be06140f08b4102aa32ec31684050ad2158c2b68c0d181e301c1788b97035630540e082410e2e1c645c086f50d922fbc5fc8cf3072a03dc1a283bb118d09060d58c1503be304c0d881e5147a10241fb865f177200641a480db0faa0a143a088f7043a1aa410086810d0e0a6c5ee41c183be079451e81e1168218c4313805b00be206460441ab8c6210240d541b183be079451e86310812131c2628c13180e06ae32c92f681af05540ef81e1030a2d042d881e5147a32ec0ea86310812234442d861512664aec97383992672035c60992f71abe19645dc8c0705620d242c840d782aa077c0f081851682055c2d881e5147a32ec069862d080a0ad406b86b90e3218ec38a40d783be079451e81e11682265c1ff862701ae305c3b486c90d9630345f783450726164428341858c4e0ffc0c2876703561d1a0c2c1e503c205540a98a29035a2e4426382b503be06ac5cb8787030a176c65d80d303aa33cc3a185af1eba19e433b8b5f17123d440d88b93069a15bc34788d10ea206ce48c8708836307940f08a290b1635d400d8019170e197c5ab41af8eea24fc67686a8835b18c4204818a835707840aa81530c6210240d582ad172106ae0aa81af035607940f0815314522db404d81e503be18e434d80c51ba906ae0aa815303c206bc5b6818503ca28a42ed8cbb0c3e0ffc31383f70f0606ac36d8b930ade06b42d78b950ed21ae496f86f70df2243c5c68b7f196a043c97741af830a05542ed81531976187c0f083ff0c4e10241fb869d0f061b6c0d58b930ade06b42d78b950ed21ae496f86f705421be44878b8d012e2dfc65a810f038106b60aa8cbb03ca07840a98a29098e176c61041ab8c3e0fdc3c181e503c2054c51484c7056a1e342ed8cbb080a077c0ea83ff0c4e10240f186ef05e22dfc0948b8d02120d0471985631b621c2c3b48e391a5a33ca0c2c1e102aa054c0ef83bf077a0ee45cb8b6d0e522dfa0aac1550c6210240c28d0d03171acc0c4c63925ed06160f1815516260904687856f069a0c6c0f08b8f03ca29e40ef8c1103aa0ffc20482b5098e06ac0c58393072e06140c48cd718ee350c00c86a5188d06ae0f18b1303ca29e40ef8c1103c20efc0d781ab077a0ee45cb8a75195e) (q (ReplayFast.packedGroup 6 0x332a76cc28921313b5e91f8cf304a2340a5bcc31516f13b3e33391649d8f08c400581fc9d830c4c6554d0b8cd6099c40d4d0780a21e9468349dd8a5227720f5d25b0616342c0f5499d8822267275ac31111b248fc92a920f1d63093c1054ead904621746134e918c9245725bccb791ad927764ee84e1115a22cc907885f1a22352a734c1d91cd1344617082cf1a2139a60ed810093bb14a44ee92609cb3075c0ed8110962b112458a4dc58cce371272bc52909c129e638586d08ccb199453c4733a4a611f439982d29a17084c10847339a161cca626c0511899392e33691bc9c7f164c8de4e3d8cd619b48f44e39858a03ca71ac5f30ef938ce12a8253253d38be2088bc087a70f4c3c14d238cd6348a0c2c6690309388e10982049c43012c9494c3186d230c234ec66b0d39387e0d4828d17b5386e18992769c2f48b493b4c31862630c2703c66b23cd37ee09781149be3169c06947e78fce0b426f5c66d1f89379e0258fd89bc7012c8154ddf8cda474a0b1c1a902c5371633691e49b7f0a2c12f4ba9904a217c0f78ba905a52a56336836b152936e642f836b05a536c63c1873c9b0313dc6194d7580a23bfa6b0c5f30f01219e4338b909abf20945be4d49809a06a46a4929a9aab190c325916691ff199c134805111fd353e17287049a931fac08c4185a4be18ac0c24d478e161b526a2c30b1a49350e1448d488eb31b5436987590a3134b63d28d6c9a47236418b920f1801344679d8208878f0f1c3c14d0f8dae1b44686c35b1ee11b3e910872f244a217c3674d0b8e920b8436b4d0986d20c441448dde9a070c449204cff85ce45025bfc82516fd33f62088afc99f30d8c16a4c118822304267bc311166533ce188931699c7199c8da4ce18742067266bc66b23bd33560d48369051619ac0dd4ccf84d2096a664c50124d532fe0978102997b128424e8388997717d40604cb1a4fa32aa657c0491fb13226025901480d309bc0248475030601a420f4c7588224a4a62cc36b05a9311e1b4920c988b0f2414c4c338a5a1b2a618c287253d228e2088b88893321444518498972f2e5c397489d91262272617c4f50d9514ce2ee853296db01445b64c2b847a33e409d4c2783de092c1694c259e824912610c2e705a52e6e0d48b9a8f8f140494940698f8e01a260dc04b04ce48e260cc7790e8d304e60990b0982f173c0cf4c1585da4642609c26726350a1602482ed0509304623a92949817012c7574bff8fba215a499c03b10520102454c8a912652fe627b84f51fdd2fde1b4826707ad2fa61718fee97bb22d447c4bc180921e9a053c0a7258248825d6c163100221725d5c85d05a5238617388e0975309240014ba585ce3bca5d1c66704b92e7e71a8b90973714bc08c4b97904a2e425cac50105da19c25c9c493051606a40dd4075851601d25c8c2e303d92e3e1888b8d842e2e2e71a81ec9713013c91f40aba58202aa5c3c85d11c124d6333826912692e16887836922ed2c861b482e316412e0e333866b23512e06171870496ff09a498d4b7d85c631625bcccbf10b12dd63a58d4e96db0da412e4b6b8cce19ac8c74b698cce23625afc44b24312cf622584f716792d6e2bb814496af112c62b4b5189ea13dc8674437886e00fa5a7cb1300752d2e0a8825c96830aec1c34b3f879e073a59ec41d26b22c56295843a9627050c0a38581007d29fe2f58e04811707840f2808a91574ad422588aa94f31d2c3994a7583de19fc43a881e94db19b446b4a318822395a514c32d2659277693c84e0933b2c7c4cbc66b0e5d24d602883692415246e46d819884f3246c13c8b3d02b22fda13cc15b04f1246e5bc8cd702a62fba48bc3a1261523ee39c83a30ec923861b482d291b7188c314851e918f0d4c0a3488189da220427848bf879e074a45cc6630c6d20e641c904f05c641b2440c5bf0a3d219e760882090c7170c3b0483d88963e1241cc2e505da411a3edca6d0d8d0cae19582da8ee319ac3b847d586de48323d8c7070d851eae225841c8f2314a436547718cce42523b7c53b09d91d4633390848e9b112c394c41d26b210ea38fc4111a761cbc91f8825048a07aa38ec5210d9519d610b8f828ce70b9462c46718e3e19c420f88851102209443b867303dd19c633a867103de1c74363471f8822497c3978a6f10ee2094363867d03dd1c7643b88208e0b0dac59046f98896085c7a246f58cda199c84b46ef8512378a367c05111f506260ed81888d971054470433f8f0e0cfa177c1db05dd0ab60ee82ac82ab076c0aa46a780a231120ddc04f037514762be851c833301540cc46a583b61c7234ec05119791a6e25b8c188d27012c66442fd81a60bf20dac78b03690d9e15583668d23104c001468386a24be2178c0091e3d05d62098174847b15bc178423b847a100c11d466f88c229fa32dc3531ed1194e2f48f6c8ca309b4710431b878e0c6a312c3cb1855183e2bd8b808c030f4c58a45ff87a64b722dec41325a90d7e2bf835e8b5f0d847a9459189b63d6a2c5c3611eb1141e2e68f6089fb17443c8443786ba051a1edc4cf01e10f6616f83bd873a0c221ddc493051a236a1cbc4f914c90e56297843a87270cb416d43918ad61c1a1c7c2c70ca61a4a1c6c2ab0d510d9e34486a886cb0ae41e4820d05310d0620183fd1c950c6e39d85ed0f010bc61a687068543) (ReplayFast.packedGroup 6 0x49bc2e58147163607ec0ea81d705fe2f9419282d7070e0aec22d407184c200bc01a8033005201f43c281d703ee01c41d082af17e22fd45f7824317b24a5c5f98447044901c60178033005209840fb803500fa00e40eb87f924de188c2e58b1b17ca01c40b580571c26116e5ef8bc708322f82157c3a104c207dc59a81d7055e3bbc5dc42af84c207dc59a82431dde075c5dd8bb7177e4a5c2238bbd044b10d46cb82671cd500be03e878506a600e40ee81d7002e29141128a39055e0ff40cd83ab07420ebc1d38a37147a292c51d845b0afa0b7426f800d001600bc28c8a351ade07a4744836b1cc9137e0eb81dd147628dc1e4860b07d60f9c1f1816d263a291c1b282990e4e28d40fb820103d22cd423bc21b257a1d5222dc1d703ba28ec525814d0c160f8c52186c108ee05b4523872708b622a43a9416d82da001a23bc1d703ba28ec005802f166a3bbc51a445b8c16181439382fd89be165a157c1d703ba29140ea87f924de4c047a285cb0ba229045238a49148613a452586771279089603e8785007207740eb82fd055e28fc0188224855f1fe42e5926f08922c6c15742fd87560e8451b824314790abe0eb81dd148a1fe498085cb148613ac706422583ae07743c28a45261a28f41218007146e05b41d58a470ff2172c52184eb05f901f668d8039844a16e4112803900fa07740eb819d075601c451b407d8072076c0ee81d714062acc03e82ae807300e4130845b074e4c2c0ce85cf011d116e11285b9033e172c22d822503ba075c3c28df900e2290c5228007001a00c47068a3e88b700e40ed81dd03ae280c55b80e319c22ae41218ab50792245c0cf85cb0b9e2b0455e81d703b60ebc565867d08b624ac4988879113e067c0eb81db075e2b2c309860b0c0a171456287271bfe165427b8476922f07540d183870b9617441aa86d915923c82112c03903b607740eb8053044a245c50180af156a090c6708ab8922f0894130803900a600140eb8353122e038c0578033006a18cc60b8bc7033a067c1d385cb03ee10ac5f08be508322f7e603824317bd2f966c782671ccd2f86606824317c921ce16e8872978f2f841218c08966b09a41368d84922f075c0ee803900a61e140cf8a450b9617145218df9148e0bf626f8f08844b00e402981dd03ae089451b82af87560672112d099007202c407181db03ae2acc1a980350c66075c5e38bc9179a076c559803900a601141858e5106d20894713811f033a2f4422383a7086a0b7475b422583ae264c59a40718052001a01cc2af007200a4900807080e72cd470a4071833a067c1fe862301e100e603882af06a607740eb8a3700721e140ce819f148a0fc41fe83a1075e0e9c2e585c5147a292c51d8a431bf2291c12186c109be1c9c51c8f431e7a0bf414f403983ba075c01c8a4100e616e201cc00903ba075c0388a37055e0d4c7208a3d07820e841c0863305ae28ec3c28917148a37642e585c51472290c2758a470072137c51a81f703d239d201cc1dd03ae290c2388039044a28fc21584191b860a1c7474e4180e200240ee81d7146e0abc1218a3906ca00fc2c081d703ba28dc1218a3906ca28d41e483530f0a051c6ec83fd074e0a6451d81f7065248326ecc1d703ba291451b81d51e8a4c2c52485cb0b8a19ec52184eb148e24f626f8f3680e30eac0ce800900e2001a18ecea3050e3762157c1db03ba075c50182af075601f48d4862303450abe0ee81d703b6280c30983eb07ce0f7430281d5002e2acc9058ab904862ad41b283c905760a7c14c8ab10d02080418e8387075e0e9c5658ab703d2086c3a08bfd1c8224f4478836f0eea0abc5668697158d0c760eb81db15660d3c18e8e7f156e48360f48e4106d23992905c1d703b6077450183a1033a01dc900c06b000d46a603e8830a323090c55a50978c2e067a0b4c1690b8a1f440034f4980760d4472c4f338db213ac27a8a149ddf07a473e407f89aa01fc2e784889dbf17443b44ed589b63d22706c1dd03ae173c2e28a41148e380e20c84df1da937e63c2819f0b8a13aa27ac4f51daa380c2808f3c89eb13d46fc84f91dbd13d627a84f71c1938b67778e2d0a563cca3efd0970fbd2a0e17d8a829cb30eac1c382bf1cb1463e16081faa2ef0b0416281f6a21f059c1d092cc9cb30b0401d4b35966a396284cc3ab00e2067284bd2e302212b260ed81d715922ada84ac3a70ff141b61d3926ca09f143c277504783b607640ee81d7152e00a45104f8580961e6a19ec369067a2db27b7c4150f4d388623a8e209edb16fc2f683889cc3085c73081ec82c701340b14f6ba216465c2c991a29ed3004c0fe4f618b8216a27aec2fb03f13d6e2a5832d02553d6618e8f5905b50f4616f83d105b92396472840c9eb30c7c1ac81229ea705dc7a8c3cb05bd3d2e2e5930a9e930b240784a8395060b72013c7bb042e4c540134f4587920af41c347138afe1c4a79dc5bf0ae217a41c44f079e0e10ba78fc34f06aa1b4a783c431246613ba76bc5eb0711212e217842d0ae2494220dc84b08353ad63a58240810b02149374e3386223b5c7198eb4867f177c19f4b938cd62e4a782c4130f4d22be20a88ae855b1e34156430d88260c3257ccaf911dd31363368c4c9aeb19b46ba436789720d9a61bc00d186d312e0048c4a9dff0a2433593209def483c6554ef38cd6)))) (q (q (ReplayFast.packedGroup 6 0x1ed42fc8aa7088e01f2017c1d903b6002c004827b03ee2a6a016c1d903b600ac4ad81dd1402075c54b80dd016a02b4553802f0242070c0038aa9001600b45518447086a393c6cb8e6b00a2099c6ce8c9c805f07640ed802b03ba28040eb8a97005e2a6c05680dd000e002c0fb402f83b2076c0ee802b1402037401783fb055d00be01581d903b6075c54b81dd1402038c1e581d5070e0e7c1d28872805701ac01783cb03aa00ac1a783a7070e00e4071807302ca001c044802f079600ac1d381d5069e0e1c01c82c901c601c416081a500d6076c0058f5724de185c2e881d306520892044c02f079601ac01583a703aa0d3c1c3803901c601cc0b2800700160bfa039c1d10c2e068a01cc039034a00bc1d381db03ba01cc1e581d5069e0e1c27a8e59058d01ce16b910e80730694017806b074e31040ed81dd14320f2c0ea834f070e182c1f183dd00163d5c1a0830905fe06742e88a0d0d720b340a68a1d0e4e1d4c0d6837080570694035802f0c160fac1f383e303b6077400b82b300e608045fe808907420ebc0b3802b0072282c5038a0d058e281450e8b35017207a40b4821b143220d439381aa8073059c04483a107f600bc1e588730242070c01c402b82ce02241d080730566069401781db03ba083416380ad0056001a0b3c089075e0e841fe82b300e62ff410081a500d600bc1e581db03ba059c1b282c701e200ac30d800702ca07420b3c02f24560694035860b07d60f9c1f181db03ba005c499800502d21a0c5058a07141a28645028a1d166a07a43938476811301cc0d2806b005e0f2c0ce8165011248ac0b380071eae137c30b862103a60cc431f8e1882cf0f2c201835106420c72044c06b034a0674017816718820acc0398bfd0796076c0ee81c7038621cc1aa8351064619141e980890166282c5038a0d143200ec5028a1f1eae07a439685d10e863a22044c19d02ca059c0ed81dd08b60b1a039c06b005e0f2c039808902d6059c0ce81c3033505ae044807305660694035802f0796076c0ee83a1033604840e18039058e02e4003800b0b2900e615981a500d600bc05980b5015a001c006800b00561f4401685cb0b9e111c0b581db00720eac575408985660694035802f0796076c0ee922b0b8a0ff41d08c45058e03c430d81d102ca0224341c82907b6111c0fb816a8b8b00bc03982b3034a01ac1e581db03aa06741c38165000e002c7ab926f0ba2165403882c9044b07dc5698ad915ce0894571459583b607740fb8a0689eb0ae401d44df805e01ac0d2816718820acc0ed81d503ba00340058f5724de172c2e884eb0db213d450a8add161e01c401683aa80e70acc0d2806b005e076c0ee830b08060fec1aa8351188201cc9158933001a3d5c31185cb0ba203c47994073833a059c0e1807282cf059c0ce407380e602cc056845b800e076c006800b1eae00b493785cb0ba21b6422d8be507562c245858419161d116e56a8ae515ae2b6456e86bf0832467a1d5c1db17ca090c5778aed08322bca039c1db03ba25145058a05140e283401d81e90492002c039431d83a6185c30d8f5701e200ea163ca09140e090c50642b3834a01ac01783cb03aa0eac1578e5900d6002c13d42af880609dc0058682834b01ac01783cb06a6046c157816710e6069432d42af805e01ac1e5811b212e073a0fbcb351cfa099c6d0419b85ba0cca035c02f00d6046c1e5819b14e2074a0cdc02f00d605b608d8619118d01ae004923502da01ac2dc416d801200bc1e581db03aa07747a4803b140e0d441b28a09048628340b386332556074416385f914361a8c50986891e3505ae0ed8adb15be2b5c03ec4351dc900e60ed824316122b3c57b8b11161a07a422d402f80fa07740eb81db005e280c01c8ab307561fda01cc16b0016075c0ed802f0072066c9868ab902da46420cdc26102d6002c34181dd03ae076c0178a03007207540fb83a700e22ad4121930d157105ae0eb81db005e00e4157819b15662cd40b5831d07420e9c55c8ab704862ad4159816d86ca05b4995431d807200bc0eb81db055e066c559816b261a00bc0eb81db055e066c5598b3503ba280c0ea8ab904862ad4038834f06a22adc159ceef1561066e1d5827682d7075c0ed81dd140600ac558802d1576003400281d5002e2cd45f282b303360e841d38ab902fe2adc12181e9156a05ac94b8ac7157e136c18e8ac11e762b0c223845b886a39aa18ec1dd03ae076c501841908b62af2159c1db03ae0774501802d15763d5c93782b2855f07740eb81db005e280c1fe82c105762acc55a824315720abc006802d1eae2f949378abb0567172c55e841915810abe986803882d70fac1f382b317ba087a038c3c9168100be03e8a8d005e00d4019802900fa00e4038816b063a0abc8bb8df703ed0c763c281d70b961fe41fe83ab000e2f445eb8bc900ae03c476a83db09aa2f545e68447179619dc21a8ef4855f01c40178035005201f401c842f0f0a0c743fc83ab02da13a4157845b89aa123218ec7850b9e17140cd84eb055e0b0413b42af83ae2f445e48bcb17a6380c5e7416b80e200bc019802900fa0d4c01c81d503ae0e9c0d2926f028e05ac17f832505ae0ca41c3930705820aec1648bd717962f0c5ea82258cee0c720b5c7f703f501c60178035006600a403e835304c201c41d39095034a) (ReplayFast.packedGroup 6 0x126a26fc61f0c6212a40ef845b164a339c0848c228937308c547809b1971035e06b84778c7e3c421f5cb0516021b7458343e386220c5c76540d781ae18e478842bb880a079420481e3042608fc3cc840a835f06bc76940d781ae0aec13083e30cd63c721f1c04507c611dc1f58e9888ef187c31884a708120fdc14d804507c6116c14b847709360a1c1458ea68937011400281e503be078c12d8af114d22f8c420922918ae10f4224801b021600f46ad447799963bf222dcee709263c721f5c1df03c6048c1858c7307cf484465543e383ca077c30f8631094e10241fb829b018a0a5c6de87711c6237721eecddd1b7a1bbc6db43db850639ca06bc3dd03ca077c06b82bb052e0f6c42383190f4d0f6e130831907b50f7615d829704c20f7c6e68e99050e4ab41edc1dd1e2d0eae086810f15690d9e0ef81e116e6026c5a342c98c3e0ffc31383f705910aee15d86431e390d566508a63013a2f6a1a0c61f07fe189c1fb83830b4a034a191c1e503be128c06042a38c3e0ffc31383f705450c760ef81e107fe0fdc7989206858336f46e08db71a1236d215dc3ff08120b0475082ba85930e14163c5a901a50aee15d8dcc85830aec20483f70d020a6c0f281df017e373215dc6470c621a0416082c305750b060ef81e302460c2c145809707be0984335825b1082483c93b8e9885770fdc30f86810f060a2c3188097095a102414d840503be078c19d82bb15e22f8c65081091c510aee20283f7067607940ef88c91e4e09fc65342b383be20145fd42af9d8a00f2151c3811be10a5e2098ee6810f021c9a6424388221f1a112c4050812190c31c82390f71087e167820a843b191c1e8421b8c5a187c36884ed0de215620fbc287040d0776333825a835f35ac2258ef0835b187c0f281df0c6202fc0608297094d06ae2c2836301a50696316861f03be0ffc31883f701a606641c0419d8702034a0cdc45908ae08fa0b7c35d034105b62be814482d7171c28d4169a50a1c5a0b3c0130456463c0214165878a3d42090c0b1028d047e3f7843a823717b427841178bd213ba088c7630ed2166c2e484ee81d31d8c953904f0ecd02e61ac82da816315dc2be84ec815f0b1407a40ad89961ea421f846908da00346f940a78ae217241c440a580aa16a2044c5e30f0e0ad434292e480fb1e04320877e80e70b5c6e8406d8ad600743ec80d880d7444471f91b0805f16b4016c85b11121662015c02b005a0d4c017806b0796046c0368073067607640ee87850cb628bc2be864709da18ec7164073805202b4003406d83ba0764015802d005e01ac100811b00da001c01487850cb628bc325857d09da18fc716406d8796025c30983eb07ba18140ec81dd017202ec02b80ad144a18940e78a2f145a17bc2fd84f114661a2c148885510a6225c49f849b257e14a42978e2a80d700bc01581d903ba075c510904700d602bc003406b83b200ac0eb802d03ba28840198b37005e2d0c82386130c220fac1f38605002e2cec03688a500fa01ac039407d812e113c44c88b5043a0a2424d807380e62d1a036c1d703b200ac00b802d005e411c5a186130c22224c03e806d168d01f60ec81d703ba2884039c0b1000d01b6227806b86a610d45a4811f034100be016802b0c260fac0ec81dd03ae005c017806b14422d0c0198ed5166e2d340368b4707b64a5c1608b3b167201cc3a088f10f3e1aac145826d1af101ce1f583e7043a087c14382671af101b60ee81d703b22884309861107d60f9c0368b53079a01cc1b3879f16761a0415d829e80e70f341a988f711f221b445a844f043a10d41008b49023e1bec19d406d83ae07644bb86130c220fac1f381db06161a1403686a90cda23dc47c886d116a113c10e843524be1cbc5a487eb2552047c08b8cab1b6501b630983eb07ba181401cc685035d00be016802f00720f2c08d85f903a500e60ec802b03ae00b40ee8a21006603a45a1802f002e00e41008c4516760a1c6e5403983b2075c59b86130c220fac1f3821d106620ec3a08937080e21b4478844f08660a8c0ec81d7166e25dc24783eb07ba18140ee86810f3e2d3434c869516762d4c1488775009e19b4053402f805e07640eb802b005a00e43c28b48805f1484017802d005607640ee81d700d628845a18b4701d210d46e4806d167631140ee81d703b201b4027830b014a1f343f587ff00e6346c1948e4f1d6e0da40ae407383b6075c0888e2480db0a1c1458e930c8a3bea035c02d00730f2c08d816d03a500be01683530056111c32584490c8e2d0c1e5811b067500b601581db03b2075c54b83cb005a00bc01c81d30bfe072c30d85f90fe207640ed8aa7155e07745008ed501e220c455682bb15361a143518da704da3d5201cc02b005a07640ed81d7152e48ac554802f03ba2804003803915360b0403683db10522a9c223807d154500e60ed81d90056075c54b802d005e001c0ee8a01007200dc26c8a9900d63b540788aad07fa0aec54e824315421ed40b792cd0bf617e416b8aaf0d462a9c54f91770d0a07a4740406b83b2076c0ee802b1402075c54b802d005e001c02283cb061603a468d92ab03a22abc2fc8aa71b9639440358a9d05320ca475d83690d4e1872035c68b050e3c6c3228e968073076c0ec802b03ae2a5c016922b155200bc0038aa300820d9454e82431542)) (q (ReplayFast.packedGroup 6 0xd8c069831904c60b7416f830b0682001405282c70576181434c8ed30486361c6bd82fb1afa22046d585210a0248245d88885055e3532121c1ad06c60b1c15d86991da6035c302836304c60b7417082df063218b40f281e11e5a373473882fb1c0222047918f65048614049048a6112061c843634699835a0d8c06983410c0a0b7430f8627014a0c6434c82e1247209a46d146998632099c796866d125d0b1e1b1861f0c4e0b1a0afc1a902bd0d061b180d303be07840bb86aa867f0a2472e426b995636da131c0d30c3e189c2d241ad86820ffc1fb838301a6187c0ef81e10c4e0b240bb81ad014a366c75e80d71e5a18146e6866d06d6165406983190b0a187c0ea86310f4e211c42e892704ba097c62c8d6d05a61cd4131826b05060a2c19f83670d4e3c9c2a384a88caf16546c68d831b5235ec6cc8369172516560348e288aa3035c04542bb83be078415d44a383ca07840f18a0b01f2289a15dc05702ed08e622487ce844b035c9764219842e4c8c10441f1842e07b20d2c20b253a10ea0a9c413013348b41034069813207c40348153034a36320a9c1f101a60d8c0ef81e31d92054c0228123061608640298e991b9a32ac417882b0f4e489431a87a0843301a46cd4153800e01a46cd801112d101a615d81f101a607940ef83ff08120fdc03481af07023b240a98219017e089414d421987fe07c406983f700d206bc1c08ec902a6078c15d840503ca102400287270076195c11c41af83be07842ca41539ace3a640a982830576077c0f181230616016c0a781f101a60d8c7388267042e34fc12b415383be078c0348123024a148402d814f0576035c0f880d303ca02fc02b81af05ae07940ef80c5091e1024202823702a6398c72186ef17da3a0c2518e6c82a7099c0a98d6703ca07840f182171bea288c00c8a9a82a7077c0f08c3d176a2d540a98e5280d301a415d80d70132079420483f71d7a37347388ec905323a6414386991ace3c4400684650e4d01a615d80d703ca10241fb81af1d920a640348dcd1d32359c73882870d3101a66e681e303be04940f881af08120fdc76482990c4e18c402d84850576035c30f81e106ce12a410c843f0e4e00140bc8e531c023b4c7858f171ce213dc03442bb81320aec7648ebc8577035c0f880d303ca077c0f185510246002c01d82310e820aea2a8c1df03c207c43a981790aa11d4e06b81f101a6077c0f18005035e048c3a0c2d703fd154606b840508121d042a8823f03f115461fb855101ae187c0f281df0c62189c20481ff000a003c31c8485053602fc2568d9b06ce37323a0c3ff03e2034c1fb838103be078c5b7455181ae004c0ff81f101a602640ef81e302460b5c75e42bb813210142048e8b0aa208fc15d8eb88d4f07940ef8cad181e026c53b46998196099c5274613a422097a1aac1e503be0d52308c8af1ba5182e5178a5900c62a2a1b3c1e503be07841b38a670c16314c02e8b708c17026c04f8c1c83e306bc76485850c3e077c0f0862703c607c42d385a526524cb402b830b024a14847858e991b9a1eb465541f1835e3b2418c81df0c62189c0f182191dce3a640f8812502461484273830b0c220014029860b1ace1bec224844b09223b4a0f8c1df035e3b2410c8ee71d3207940f18dcd050e07c429084e702460c2c655882f104e20ac447925b244a10ec22486130e4e002c02180091ce2084c6788d9a8c273b9c6b389db1da63c5c21786511b2918460f281df017e0f6c06043e787ce1e82234cb5d153603ec5b3431da50e1ff492541af9d7a026604c8610835b015c18e40998c6218b40d6861304321a6423480990e4e06bc18c86a68e4f07940f1803c8d4f077c0f1872702490266309821903be078c091830b0d320c640d68413013206bc0058e0116660b8c73c40998c260864318862d035a1a6423486270132016c24280d703ca07845b08b9914f6017463e468381ae02420d6c613035a00340f181df02460c2c0f2803b04260494166840507ee152c19a92151ce238041718866835b184c0ef81e30d4e06b42738124835b06b43168613043218c423682cd080a077c1ff83f703c6034c1c083830d0635ba353c2cd0c260c643c981ad089210141fb86a7066a077c0f181290e4f148437dc41311a91aae30f86270b511a9e3168613043218c40d6863f08d91a6630982cd080a077c1fb81e3024a1a0e091854b0c7e0cd20d6c613035a077c0f181230616104c02286830a22380479187a516451a0e002842e835b184c0ef81e3035a152c09241ad8d0606b4166840503be0fdc0f18335024506b6309821903be078c09180070616004c00881ac8d2b109c27741ad882606b44a987a710ba0b4470082e31ce11a0e30982cd063902a605492c3040d0aee0f281df03c6002c091812500760c2c29082310575187645787a70b0a217467c80d28c271844219861303be078c09186fd0249184e316861f03be078c69e46119dce0b3432585508c1707940f1803b007a084c224840a8c0b1044769436783ca077c1b386050c16018c51b80a3149d182e0f281df03c228940518a208c0b077c0f08061013a017c59c43678bfe017c1b345ff83ca078452b80631459171630f81df03c2189c16485a50b2b015c0bc44f58a5614bc79f449b9ace04bc700429f8c3e18c425481e503be10241fb829f08b6) (q (ReplayFast.packedGroup 6 0x159407e84a307c20c2440886b925ce140a069c083029a077c0ea81e301a6063402e8ab315d22b7456b87870bce0f842b284c51d29034e31886270912090a050c5c50142187c31385a502ea034c1ef861081a707940f18a1903be2b1430f8631013a2c9c32084ac8143187c0f181ab03ca01a431680a10aaa30dc24d85948143187c31385a501a60ffc1fb838303c62ca42ca81df1852042467781e1174e079454880d3010618b430f8631014105d606980830b2a01a4316861f080a07940ef81e10c620fdc0f1855715222ca46148ba7021233bc19b80a185ae066466d80d701ee324402e8d7c810706ac041801102ba37340508f27033a0a5c729804d0f364b8c5ac88910c3e18c425480a10c5a01a42ac8ee70b2a07940ef81e3173614bc1ca92fb164a112400d803d1acd05760d5801100a61542041ce5308ee09dc0ce82970356086c2ca81b90f3648a43d3882f01061444050828502ba3d9c755817519863782142c0a10b2a362c6d68cc302ea35ea0aec0a10372035c0ce829704ee4a6c3f0879b2452492c3fe87a7105e020c279828502ea0572142c1ab1c220a149358e8704ff0b8446f41758b2a07940ef840907ee05d424780c505060a6c66086391d3d086e13b808309e6067410d8ee684ef0144302421b8142165427a819d052e4a6c94084e11e1506e60ce8ee68107028431680690c3e06742ac821b09d23b9c0dc8595033a0a5c05084f50f3648a40418f270b2a06ac0f281df087605d4224848f085e001406040838142165427a8dcd03720674050862d00d2187c2ac840503ca077c1fb829f0c8a2fb419d808304fe3c9a10dc0a10c5a01a430f819d0ab2189c981419d8c7a0ffc10d83f7081206ac0ce8011002609dc202800500d2028419b859503ca077c325864305820a6c22280bf05463a646ea82b307c6387a0cec21b07fe0fdc0ce86430356028403482c10ca6110c21742c18142192c135421b8c9606ac10d8013080a078c0f28c37081218f411f80d703f5086e30f80690c5a028410d85570c96190c135c40507ee01a419d861f08121e0c14d832b0c7a0b04199831905921a1c135433387ee187c3c185950666213465186871e8d0cce31684050e2e0fdc30f878303be0ccc5ed8c0518061a1c36e8f62866718b420287170b2a078c08583eb1e990b062ca81df03c60b045818868865718c420486b284d716540ef81e304d60d9a164c59505923a9a18cc59503be078c426810f021a2b32159cda91cba3a9c1598ddc85930c5c7b142c18b2a077c0f18869021e0434563426b8b2a077c0f183aa84370b240d580a100d210141ff83f7043613bc278851106120b6c4e2833a8437028410d421d8cce335a10dc62d080a06ac31e871700d20ffc1fb864b043a0cec39c82db24c60c22050c64705920b040d583ff0c4e028427784f10a221bdc3b4873c814306ac160831901420a5c10d86490f4e20bc31d862d080a33a438c868306160ccc32081e503be10241fb829b018a3a6410582871b99086e18c80a105920b040d5840507fe1484273826b04360c243e7844906321bec773421b89ce01a410d86fd0e720b7a135c0a10666190414b859503ca077c20483f705b60cac185829b0f4e031441783dd1a9209ac74c43338c3e18c432084a68583394c2ca861f03ca077c318862708120fdc2d380d306c6190432486470536129c0628dcd1e3a2e4c77342b388120fdc14d859503ca077c0f081a9050e28e459d805d17850a8e20483f7053601a420283330b2a36dc7228e49067e0c441aa40a1854619240d580a1070210bc224864703720a5c00188910566148421d8ee6856701a420283f70666187c0f281df0c621024320829b094e031415982c11bb90e061ff83f70702034c324861f03ca077c31884090c820a6c32384a7018a137a050c3ff07ee0e0406986490356187c3138409000a0044320829b0142195c981864709bd195e0dc8547052e195c92587fd02ba394a26fc06903560c6414b87a710ba10141fb83330b2a144479282b31b7a36bc6e08ba51bc10ace22d861f0c6212b42ca81e30566137c087810b15fd1a0e30f83f705be1bfc39d807c8c3b002c39546058096360a0d5c6310c4e120c0d5436797ce042457a42c782be090c02f806380c6281a121c1e503c2078c0af8a9b00c228020d5c1ab1da506b690d82890f360d8c61c41ab848606b40d584751e2d06b602d814e83570d9c0d685950356035c0af81dd02160424729841103be078402b8f3126523c2c30e8ebc83bb1814163415f83c2078c0af8aa48357373406b8411249648943cb87c11e2e09b40ee869301360b1a0afc1e503c62b6402e8a1082bb01242ca8e011b9a060c0d4815d0356057a302c1e503be07843028b4500ba2902302c1e503be0784031806114410d9e12180d703c2380478b818308ea09b45b142638822000a0d6c1e503c2098c0d686831b2106b630281ac858f07940ef81e117962ce402f8a36835b098c0d68ee30cda012c925922504ba09b476d4263835a07940ef824300960b2416382631b9a015c05f828304be211c025930e868307940f08a89190e01745ce4263858e035c12181ad0c3e18c404b826305060d9c254864309590b1e3368f2c855f0984689426380961044913424383ca078406b80911b3506b60d685950c5a187c0f2862703c6) (ReplayFast.packedGroup 6 0x16ec0c9805f14a2136c26c84cf18d6317c631878d0d362144633856b0ada31b456a86c906c2152c28d41d182a205645e28c690bde07420a1c38b10224aec0c9805b0f6e32d41d683a901fa13cc07b83fb07fa050c0a580350052317c2b2834b0c2a1e3463584db1daa4c7425485cd081212321a5c3ad07520ff425984bd0986318463581d78b9a350404a848c828718a42c185810aee03d46368c5f18ce00cc3c58c3b0d360d2c631862f252e0a9c62840cd98ba0ed40a881d707f60e2c1fe81bd037e041c04b81470286162c0d086290ab616046368c6718be1e2c0878c5b019a294401980f11876016c1a58193100e202c40692e907de1a6c38382a718c61b6c36e8c511c3a31c2066c78b012e31741da815103ae0e2c04d84c518a2216c95d8193019a1a3c1a583651875137e25e885b2576064c02d805f098f03c452844a981ee03f46308811196a4aec0c9805b01ea00d458d8c5f097a10642b28e4d10a103de07b8ad501f2319207bc0fd01ee2b721b3c3671ff209b488044a383ae12ec04e85e50ead126e58b931c88ef171c22dc4d102b90d862c183610e291106371877283b7076c2b788d088671bb465243ff8dda17cc1ff4347898e0d1a207c40f227a09b4803440f84d2099c812440989e611240068490880b042c09d43ff985a3dc21fbc541243a17bc09243eb8a1205721f4c4cb08d90a3e209828f1a51045618b852f02290f8e26780ae87c3070c09143dfa1ea438417290e487bb134424443bf8896009a0a9c21702a50eae1338e7a873742a41368fe282c3211c4008160872b0e541718c14872b42e417290d8871342ec17290da870f0e1c80c836920050e1e1b7836b1ff50e06134900886ef1a043ba436784ce09a480043558bae12d4017434581e60d1405a80b717850d165e680b318a90d06155931e82af156c30c862903b614840ab80f701f231a462e8c6518be31ac2ea81590af61e3430a886118da203499c92e911260d340c9839100b60d0409d852f089d055e2ad8629068a005c0ab8c9306aa1e3407980f500b623342f085dd17a602d46454157802e156c31481db0baa0d9c465861500b6203407a860902ae294a1b3c0170c521e3463c8c8302b2007c00d8c3f14ba37b4057805502f90d162ad81db06ce17541a286150f1a0fa463c815915250d1640693390c1204f41a28c5c86cf156c30c81db18ee31a46408c93068a1e34549813d029a05443fa93391e521ecc34d81d11916025c05a8a5b068f0ad406c434183b6005c07a8341068e0d542d885d506ce1e2c42d92bb06ee03dc62f801b14a10dde0da8107021606440a681cf1e510d9e642801b14bd0d56640801b14b50d1e1a38c83098e29521a3c01b098629721a0cc7f0036296219fc5eb150906362f585bf0a1207940ae818d19890cce092812b010715f4041432b83860492191ccbf025e1f7a16bc2d7025504267ad854b021205cc27843198096403a164c5ef0bea13c2163c3110583082c15dcd1702310ace2e883af26150a8e22e842c853f13b453f84f0852f14441354285885a06e623f81b883770a1c0dd42778b0a13aa135c26b09d909ce103929d0879008e0118a8284d7008c7834071804601c2121c0231095029e01180a6815b008c056422580463db210dc0231e7507960118cbc83c7008c28a41e1804609ca0efc023246507760118af883ab008c54041c78046487a02cc02300b106e60118ca8835f008c67d41ab80460dda0cec02310c9066601187a8831b008c7a7417580464c620afc023081d05760118388829f008c1c34109865a0b7a06bc057038e376a050c1c31886022e092808386a6052a034c3c90189018e011800d08b21524223808b085e48746b184c90a123b5a011c083035607840f281090c4e008c31884888047008c6e68d9b029e008c034862d0c3e18c406b84a903ba028422d809d00c619042ac40638b2a0774031810b03ca0784305414f9b36078c0d581e5186e359c0d580d7029e078c0f28c370b2a032c24d806383ca078c0af80630485053e0f181ab03ca30dc0118d7b1aa216540f281e301ae36bc09782c68047020c0ef81e100ae008c0bc40a183c20d042ff806100be2d92011c585004610cc04180570c3e07940ef8631018202fc34f84a68047008c0508ee68213004411240a18a42192c321864704d5022e220842c8047008c04181df03c202840ae8057029e3cc404540a18046028477340d38a8e35ba050c1e30356079461b83df01ae020c04585a30b2a126c084408b915e3c2a011c0d31dce0f7c06b81e30356079461b80a10b2a187c3138dcd093604240118d9b00220294045402383c606ac0f28c371ace165424d80690196251450b8a070f36151c32982670f7a39c411c80228213020c316861f03ca077c0f0863103c606645558a1915c201746cd40d3835616540f281e301a63b9c61b849a81a73b9c04180a1057606bc02b809703560534316840503ca077c0ea81e107fe189c0f18323018202fc18d80d319d22aa45618a170c7a2cc43b28719263a48143c383bf07c22cbc5968013165632d41cd8309056a2bec1a3862e81a7020c02b81e503be03040d782bb06460c6c04b81ab00d2151c329843f01ae3804938810901a6366a084c1ab0f9e1374041814d082e10140f281df03c20ffc0f18a15143e283c5018a010b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfec1c583fd07e2025c00c805f019e03446308143032218240a6815118d22f140e78107036a177c63887371ec1050e403880b25760a941f7885b0b6a0ecc2ee813b978a314405e8c628033160456a80191876005c2bf8c6d069a15cc633834b0ab6065440188071012101c15287b3027209c40868c6b18b61974970823f24ba3144100868107660aa414840f3875e0eb41d48b5d03b20e8c62e838b07fa0fc40a18ad5027618642ad857f0ae60d2c6368c670f160d340d9801701ea03cc02d8195100e202c40682a50b6a2f1405980b518a2318c1d983410bba0fbc6358615054e12d461d8c610cba35020d9c34d0f162a4c3f9814d02a2016c0e88bc501ea02cc0e7803718a2041c61d83b3054e0bba09dc3a9075a050c56a8365075e2d741d1838b07fa057409d882901ea025c00b803718760d2413c81b301ed09e662e8b5d03962a4c0c885631006319c65a84a0839705440ac8bc50bde31a20d9c3ad07520ff409d80f5006e30ec414836502ba050c56a83fb0366072c28f84210fae318438c8c6d0f1615bc26e85d3075e0eb41d48b5d03b20e8c62e83fd0ec24bdc38d859f18d631a425f81591a61072e1d4834906ca05742e983af075a2d740ec83fd0d721b242888c6d091a1e2c2b78c610e12246446884b5097e318c63584a50d6506ce1a4836502ba174c1d683a907fa146497e84210fae1ae43648c6125ee31b4635878b0ade12fc0ed81b282770d940ae83a9075a050c56a805b04f2005c01b80dd18760d2468d83ad07520e2c1d78b5d0c1a31941d18c5d07e207440c98803100e32d443c82a508d62f142fa81cb18ce041c2b1813a88d7174c1d683a3075231741da81bd0216128c633427986ca0ea41d683af07460fec1c583fd01e6014c04b815d16ba001c938807b08d60e3c63085f50bd2150425082790a32204495d81d6871f0e3c23544a18ba631742fa85e9178a09e4202c3b5037d0e3e2508a8482870fec2c0814286cb0ebc1d683a916ba0e8c62e83fb07160ff431085cd0b92170c6308c6902b2075c4038809054a1ecc1b2838f028631745ae8c6902b2319456a840501ea03cc029817d213d101600b8037118230ea1c7cb5d18c20d940488a5100be3fa21b2c0f7029637a400b80351876294402f84c10562036a0ebc1930322017c07b8a51028700d40a5410f82620eb41d48047021e318c1d18c5d076a0ebc5ae815103b20e2c4088817257625040c981910952075c62f834b02ba17342e48c6118ca017c0a18a50869715e42c080f683af0e2c09883ad07460ea462e83af16ba054440892bb0326016c3db80470f1607642b58615097a31842e6848882630eb41d48047021e318c1d18c5d076a0ebc5ae81510f1607641c583fd0b56181c2db85b118ca31a42f5821b02ba319c2be857915aa317c085834d037a204c65a82a50c5e101400b801b003e294461d80f3016e3144155838f18d5011e1d683a3075231741da83af16ba05441f8861b008e16ec2d88c6118d2135426984c914a231ac631809d037e205467692f50d021a1463887370f01011e25983ad07460ea462e83af16ba05443c581d907f61d240eb8047196a21442b585610ade317c6338ad509a206841a58c60808f12cc3118c5d076a05443c581d9037e011c95d885b0ad6158462f8c6703321364631809d14a1011e62e83b502a206fc0de84b303ae13cc3c589a90716064c0c88047019a1e9c56a89010ade04c40ed89190d8e1c220ebcc5d02a21e2c0ec838b18ca159c42d861525761edc0c880cd01ed043e1d683a3075231741da83af16ba05443c581d907160ff40eb8c67021e0d9440192bb196a21e40df8097013a29440798017094631942b388c510b62b5425b803518bd128e1d683a3075231741d78b5d02a2086c0538c690be61026638872d0b31043e1d483ad03ae319c1d78b5d0b6e043c2b88c6486cb0ea41d681d718ce0e8c62e83b5075e2d740a8878b03b20fec1c5819106ca319407b8567034203340838143094629421b2c3a9075a075c63383a318ba0ed41d78b5d02a21e2c1fd838b0b92086c2b880a718d217cc63884090ade2b540d081070a8a0d92204c3ad07460ea462e872d076a0ebc5ae815107160ff426384090ee9075e1d683a3075231741da83af16ba05443c581d907f60e2c1fe856109ea204465a87b72576140c0c9869b10a2016c62f84bb097212d45288c6b18c203d40eb85cd1031140e1fe83fb07520eb41d78b5d074631740a883b509ea204c45b856107e216dc2d88c6518d2043c30c857d0af22b5462f810b086a14d436d86dd18e21cdc3bf410f875a0ea41d78b5d0b6231a42d5810f02b913d62b0878b03b206fc0de8097013a041c0858a5115aa03cc00b803518be12dc21a844f0e4a21bc2db8d3718c9131e0ec893b12824aec40b88d1032606fc25d805b012e131a087c3ad07460ea462e83b5075e2d740a885e90bda319c63886dd09ea1ddc4a08817037a041c087810b18b6231c56a44f5875a0ea41fe84088953174c2fb85eb0be231c46348c670e5a1b743b944098d021a143598c6a86cb06f440892bb196a1e2c0ec81930a320d94428856b0ade317c56a84210296318401a805f14a10d9625b84b518be108463043618d921c521a5c107075a0e8c1d48c5d076a06f440892bb0f6e32d431484b30c460ebc5ae81d90716) (ReplayFast.packedGroup 6 0x1c343b040a7875a0ea40538c650ab6019c638813b0032317c06c8c6b098600bc08783af16ba07641f88c6d016a234430a8851123223dc4068879016e319c08587810efe1a0436d86a907ca1c1a085c3af075a0ea45ae83a318ba1c6c39b8c6902b20bf205bc3af075a0ea45ae83a318ba0e2c1f8857715aa03dc304810b0e6e31a205ac3ad0752019c638802f07e202d434087810f061cdc63485d50bae319c05b8c62816b0eb41d4801901b231ac63680a700ce31c409d802f021e0ebc5ae83a318ba0e2c1fe83f1016a319c2bb8ad501ee042c39b8c690bae04e2085c77f1eca435c36d823d05b2244485b92bb06da064205ac3ad0752317c636855b0c42130c1f885d50bba17846348c63178a1cdc30087810db61a84628838d11e24ba40c58702814f0eb41d4806718e2006462f80d918d6130c01783f1014e15ec085857d18ce31b439b8ad50f021dfc34086db1e061a9415585dd18a21a846314067875a0ea4017806702ba02d42bd817518d902d6017806702ba0eb41d4801918be036463584c3021e0ebc5ae83a318ba0e2c1fe83f1026e02d463641378ab607642ba858318ce2b5407b85df10c2185446682a5101a016c0c8814d02a22f140e78107026e005c00d80f514a104ee31c83ad0752006462f80d918d6130c017810f075e2d740ec83a318ba0e2c1f8813d18da062463883b700ce05742ad87110aea160c2bd876118ce03dc38d85df11a218544a0880d0eea0644342868702a204ec0674067821e0eb41d4801918be0ebc5ae83a318ba0e2c1fe85cd0b92170c6308c6518d21594033418987e21e043c1875d0e1e057209ec639075a0ea401783f1016a31c431d8782816f14f425340b5875a0ea400c8c5f0ad600bc08783af16ba0e8c62e838b07fa02d40ae85cd0b8631840338c68816b0eb41d4817518ca0e8c62e83b70032317c2b580d918d6130c08783af16ba07641c583fd07e218840ca8c670aee2b5407b813d0bc6179c6318bc5016a316c36f8155047a0ad4155891114a2314495d80b7019e064209ec34d03b221840c488cd054a0ad402d813d14a2005c07a41958bbe1b74468894112321dcc381871b03171ae43b04175875a0ea400c8c5f01b231ac261802f0b92029c0ae8c670afa177c36e86a515a9050e34083ad0752006462f80d918d6130c017810f075e2d741d18c5d07f60e2c1fe815d0b9a17246308c65083215940338c710d4231441c688f7101621b4304845101ee005c0a5413998ca156c62e8b5d18d2056462f8c6b0986076456a80f702ae18246338809257615d4676885b18da4bd41c685db118a294400b834482170eb41d4801918be036463584c3005e0ebc5ae83a307160ff41f880a718ce15f40ab8ad4806731942b284c303b205642eb88d10c2a23dc406879f25ea18240c98c3b14a203dc02d8033015d03ce08e81a081b30ff40c540b5a456189405a814d14a2006c4624067897a07640ac872d06aa176426f8c630c2a025c40687b7080a064c5e2805f016a2942017c3ad0752006462f83af16ba0e8c62e838b07fa072c0338c6101b200bc3c38c710bf617b40bd8e5481b3186430b83ad07520fec2b2856b0abe15b46328c6d18ce2b5436483610e32153c2a181490fae145a017c4bd0396174c0ec84df0c2a025c3db8405178a17bc2fd8c6918e21cb4017406787520eb41d18c5d075e2d740e586190ba6185c00c8c5f03b20e2c1fe847101b229440338bc5076a03cc4a1810b021e185425b84c318c631ac0ba85eb18e231a4359872d06ed043e1d483ad07fa1e343c58c6b18da193c97b410b8c32174c1d683a3075231741fd85650ad6157c6328c6d18ce0d842f485f30db631a4638872d0ee503ce1c583fd101a1edc0c9840500b6025c07840678396174c0ec85ef0bf617e42fa8c6918e2318c633872d0f0e0edc25b869b0abe2344435880d12820dc40c9844100960b4403387c110ad03661d483ad074631741d78b5d0396174c00c8c5f03b20fec26280f3021e2b542b680d9178a17bc2fd8c6918e21cb43c3802c81b318642e98617076a036404e8c6302ea17c46388c670f0e042c74d40d9837e205465a87b310a20fb406c410f875e0eb41d48b5d0746317400c8c5f07f603cc26285d303b20ff40a18bc5019a04e440a810f0f6631b41a380d918d60ac46ae8c3a828718642e985ef0bf617d432d8c6918e2319c62d872d0f0e0edc2af88f5088104e626286190ba6185c0ec809d019a318c65a81750be231c463387870abe2142079c61901a3005c00d814b15a900661c583a9075a0e8c62e83af16ba0d940798a51003205740e580d10326017c630805b0f5d034662e8b5d02ba072c2e98803126e32d443c80d102722f141da809d037a318c0cc81750bd6319c6388c690e5a1dcc29685968273174c2f785fb081231a2068c80310f232d449b880d18ba2d740e585d303b212846338405178a17bc2fd85f918d231c46318787076e1cb43b984bb0b2e149430a401987520eb40798a5106ca0ebc5ae83a318ba0e2c1fe83f10c32156c2bf85730b020d2c6368c6715aa0d34068809700321fcc09e805b00be1fd463087b3068e31ac97b8461091903460678191100e0a9409c85b5020e074c5e240cf829a074200cc3a9075a160456a857f18da0d343c5857318ce0ebc5ae834b0ab618640ec83a318ba)) (q (ReplayFast.packedGroup 6 0x180c0448c5f09a2132c26b8c6118c631ac02f84ff0bc617742eb82b5101231c46338c690f661cdc1ff82711eca31b404b8c5b0686033c1d8818e81130fc41c583fb075e0ea41d683a318ba0064017803900662d7463285b7096602240678191100e2024974889f014a318c2648c6100be106423c40a58032186c1d483ad07f60fc42f185dd0bae17946388c6718d22f1439b83ff24561dfc6368c5b0db60d0c1c8408987e20e2c1fd83af07520eb41d18c5d003200bc01c80330c06186c259862316ba076404b808918c6178c2ee85d718e2319c634873707fe3d943c08c6d18b61a041a183b1014a31ac269869718c2314402f85a9055205340c740a5856a4ae2044c4c9099a3184635805f1e2a13fa033c435092d00ce5ae804718ca16dc314803302962b54033878d1aae31ac00d84d718bd019e31484b303b2233430a805f101a31840c884d1019e317c04b80d11c1d00ce5ae8c650b6e12cc0ec801700ce31ac3c6886f0c2a1ecc406834700660642033c0c918ca2d7426b84d318be2c6c63080910832017c7f2403981920fc41c583fb18ba2d740238c650b6e18a425981d901ee051c0a5801700ce31ac26b84cd09a6317c58d8c6318c2024420c807d00be364c01c861480cf03dc1fd86290296005c0a3810707e20e2c62e804718ca16dc25981d90f1a019c02f8c6109a2132462f8c6300fa21444378cb511761c940668bc5023a319c21a844d09ee14c203ec5dd0bca319c08e8bc480cf0ad463285b70c3612cc31180db0fa64aec0c9814d02a205645e28c69023a4c0a023cc650b6e18a42b285670ad2157462f8c6d15aa319c26884cb09b2135c1ff8c6118c629446358c710d0a011c0eb815101e62f12023c80919da4bd2017c0190c520eb41d483fb005e31ac26b84d318be011c2b5856d18da2b5436483610a3a16ba023c3af075a0ea45ae8019005e31ac2698c610b76136c528805f09ae317c31484b3074631741fd838b07e2034401c88a1008e105c23c404787e20e2c1d483ad074631741d78b5d003212cc0178c6b09b629442698c6100be16ec1fd862909ae317c0688039099a318c31181d911b614643648c6d0f16185434d85d718ce139c6344039901a0e640c980d50067025c067402f803218a425983af075a0ea45ae81d907f61e340178c690b6200cc26a84d10992294462f8c630bae00e4633855f086a218444980d1089d00e61d683a9005e31a400c80330992318c2eb84d118be135452883a318ba0ebc5ae81590b621e34314861b0966188c0ec83f1008e31b42b588d110a223dc43c92f50d021a1463887810e361d6c01c4047875a0e8c1d48c5d075e2d740178c69008e182400c80330992318c2eb84d514a216c43c686290966188c0ec83fb07160fc4364836107fe146c36d8c710a960edc342812101124c2409a8ad4808f0eb41d4802f18d2006401984c918c6175c2688c5f075e2d742d8878d0c5212cc0ec83a318ba0fec1f88803257624dc42d856b18da0d841ff86db054231c2019c3ad07460ea462e83af16ba00bc63481590b620064259838b07e2318401985d50bae176c6338c63178a133c2658a5118be017c15a81931e32202404b87b3109e036c00d8ad480670eb41d48c61074631741d78b5d005e31a40ac85b10f1a006425981d90716019c6368047178a00cc528805f014a064c9758c6680670fc41d483ad074631741d78b5d0032186c3c6802f18d200cc638815903b213642678c5f18c615ac1aa871b00f902963c681d900be064c78c92bb012e216c58c856f15a9019e1d683a9006631c4017801907f60fc436483ff0c52188c278851a80670eb41d183a918ba0ebc5ae802f18d205642d880190c52188c1fd83b70e5a17640198c6d0d920d8436d87731276222401cc59709ba146a019c5d9075a0e8c1d48c5d0e5a0edc1d78b5d0b621e3400c84b303b20fec0238bc50066250446881db0ac22b540798c6680671dcc3ba86dd0dbe1a143438c6718b6318c62880bd245500be00c86290c460ebc1d683a916ba0e8c62e803318da00bc38d875b0e6e31c41db803918c216ec0338c6709ce146a01cc4b309aa13245288c63056a178c01c402f8032188c3b083ad0752006405b84c918c6134426a803318da1e34314861b0c460e8c1d783fb07160ff41f885a50b521444273848718ce02d405292ed001217740bb814b15aa00bc0538c70816f0eb41d480330032186c31183af16ba31842dd8e6f016b0eb41d48c6d0032186c1f88c6700ce01f463840678ac21e3400c84b30c460ebc1d683a916ba07641d18c5d076e0652019c3fb003218a4033401987520eb41d78b5d07f600642db8c65006631b42bd80678d920d8431d871880670eb41d183a918ba00cc63883b7075e2d7400c85b118d216dc632821b18ce16ec63085fd0b5604c436e8bc50bde05742be8ad500ce1c6c74e823c814f0d3462f8c670dba31741db839102aa243c15a82ab126e294462892bf01664cf2033c86303c6120a019c019005f0fc41d683a9075e2d742d88c690bda1cdc03e4019875e0eb41d48b5d074631741c583f10032317c017810f01b231ac0338c71014e05743ae85c90b861e046348681028600cc63140a7875a0ea40338c710032317c06c8c6b098600bc1d78b5d07460e2c1fe83f10c42029c2ba858318ce2b540ab87370efe) (ReplayFast.packedGroup 6 0x51e1b78d752596058a05cc8c70172051a158d0c908521c4c5ad88ef1f7645148ec90ef05da04bc4b6897112ca1aec1f78972813743240c1911880db104c4bc8981131a25dc4be82b1013601b2030c4152395017e097894480bb018402e805f135901864c1806112f5153e1b48b788a7b27cc07d80f913a242544c843ef875223bc182830909de0d3c1f782de8a6b05740d7854509e114c6954884909811496336825a8a0b3e9c28291588a3f34ec46b824511050e7616f839d05b514765c2836f06d6441228dc993134219f44cc4517862e145c6604519862e362428bcd350dd114562808a6e8a0b085c89b450385c6306a08ec289242604720b5c42f02d610b227fc00b03f511be018858108dd13d68078ffd1fea3f6481984df862e1fea26dc5f1018113660228f6e898f397c10444c58416123c141843886fb04441d4837c8987148462144c18f42325465544bf89de0b74836817c8277124c63d813a897714a427c8142897314ac08c44b588222ea2256c7890f161b0a254c2671dd510ae008847f085502060408d20886b0d640a541598bba10d42af815889470d441ab82da841b0d441064099809e0a1c04c44a1809648fa24bc411132d12462488497191a1b0464c44978d7e1af4647449198de31b435d8c64891b18842bb82f1092111de240842a875f0ebc76f43d780021cbc12ac255049a0f5a235c2b523350aee0d482ba88d3199c8cd44618cda468a228c3131719113e94d87e1197d1106027928c876311041d8906488830a1c145915a88371b4c36b857b1c3110662bc82248813132411b8154880f17043d785a8846f17c490b420d8572083411b438f87f210841c74331866204aa1a5c36b0e960d2a1c7c61b071d0eae02583aa880b013c779416180a2058207bc0f708d1019e2ee806681af186c06b406d898a01b215ac66705690ffe20988b887470de47a9413b8cd604ea039c3c100e509e61d1827882af17040ab43f98af211da1f7c5c311f50f4e2fd83d287db19ac6a143e98e161b441d48d4687cf136401b8e3887cb053c0f0822d1e010f8e2088e20816b02d46d84143882a050a138c27104350f760289118878f012c7f543b78c7e419a1dac64b047501ee26a8489090601ec217438187023e6a1d9c369244d0ec61449074873715cc26c815c86cb03042528364873313dc3c8439186220c4c61541b786ee45fc0db912e871b0ff414d438b8736099c1348fec870309a47e4437786ee0b8c17290c286ef33fc8514371835e13c21b2c49f02b90d862f983c685433e3415090a686ab17042f4815c8147230c5098a03014628221a6c7cf05fd0d2e3ed82d28693242492b434799ba078a1a2c1d7068316840ae4239865a152c16d84f109da08e431d860e863b17a42ac86210b510c6e17a82f9029d0bf62d18de511c60dfc6a942ef8df6221406d4291859a0a4417382e51fc50b66334813b051623944204161989a0dbc0b042c19c8e484408e417782ee103215ac04f199d0aae0228eae8553030459f80c2854f001414b42a5879e488a150c21721590a6683082171f010a468068be9202d0a161c0902c84f31ce49534085874e02120dcc1df0bd206e2138c61b0c521552121d26b0d8e1f94481423f80220a1211ec49d08a6111a11cc2df0dfe190418d41fd8a2213ba0f1c4130c6d076e2a481d9866613b20ebc4f109de07462a081cf8a1a05720e5c15105b5071e024831c837f23bc1ee87ce833b144447787cf0da215fc0ce41bd8996136406041b58b0a29920d9c51108521a5421741ab893612ac1d087f8832f0b6c16e836306160f9a0cac6671f7906462f485a8831f014c672418b862e0b020c4c14f03c208b40fd417791ce10f20bac1a70a4204aa06fc0530386037c0a781ab032d037e029829501be02fa0acc851117614c20abc5eb099205720aac5f1048505461e081ff03fa0d440e341438f46138209ec2d117fe32fa090c1210afa231c05c413b809e36fa09cc01311be07ec1708213197e48ec09bc4f3047104d623a924882630ae414c83f3047d04761448e5a819b033410340ed858a03b2087c0bf07c6031a085cd2b222503ce6b8914e81b714846bb841c81b3112c10b841a811b038404640d59d1a1b12068c0cf21ee15248dd40cf8a8e152c87540cd813e009202cc2dd150e016205ec3f307e21fe49858d1b029502de2b9843f07d102d61bd8747079a0b7a059c5eb0959029e17382d317fe03fa052c50d09dd022610b807d86262e7a023c43107f210a201cc57302b9008e0118d248067196441b402f88c210ba00cc3ad07520e8c1d783fb07160fc462e8b5d03b200642598629005e31942db80470066294426d84d9099e13546358c5f18c631843c68419007203dc0a3814b00fa005c437872508a100e61d683a9003200cc52884d918be00bc63284d518c2106426d8c6b0f1a0fc41c583fb074631741d78b5d008e16dc30d84b30c46076401c861510c2203444a81910c1214140a68c6909ba169a01cc3ad075200640198a51099e318c26c8c5f09b631ac1d78b5d005e31942db861b096607641d18c5d07f60e2c1f885e30bba175c2f28c7118ce31a45e2873707fe3d943c0877f18da316c34086db06860ec41c892b912220aac95d8c51032202cc0674033805e00641d483ad075e2d741d18c5d07f60e2c1f880390066))) (q (q (ReplayFast.packedGroup 6 0x42fc0b7851121d604bc3b091b90e9625ca0d0c4110826464c33791b5003e46f400b845d02ba17a42a290eb09de14440b681498ec246e485f874b023304bc4b940f78a1a29aa073c457047d02d613d894a80bf05bc02f406d882a0a248b0401f814a18f420a91cb014a190c036859b09de03dc20880e7014a1524873919b00da17242e3801f04c209a489a800f255e1fc483881cd221606a428d401f81ee104407390bd014a152487385472342007c8cf86350a4202d48b9831505ce0d9c19e87f1221502d603685c90b3602942a38541016903de036859b0822039c85e80a50a92439c8cd85472342406c13680f7221637942e4811922e60dfc3a24119800218d418a86e106c61d1207bc4112336406c1368487030613bc31185c90b9625ec4c78983058619dc4c540e780da166c31180a50a6e075a04dc09b013a255c35d89588137267c35d89a080e706a44cd8949013e2652036c0a50a82151c2a4801f0822056c273806d25920d843c1873705be0fc41f9843300e60c040ee919f2342439c8b98315066d01ce052863d014a01b42a085470f06007c1f983f507e2056c27385a30a6e05742a4855508a60774668842b0292068c14080f680db007c05285410a8e056c27385a30b0a14dc0ae85490a42068439f8f9500e618f422981dd256e10ac1d783bd00da0e7c1ba81ff2316478488f914b21ea47ac18a88fe80db168c273801f014a152429b854102ba07742908547256e114c21583af077a33440d18f9506c61614222864b0a2e10a411d800509aa0aa427a849103fe039c08c87cb013601b2248d11f21ea47ac84484df22d10ebe20183fb050247640ff834f0c9643bc8ed81cb22c60c5c4d541ff8922072e8ea914504de40aa073c9ef139a1b044fe40738e7e10448ce919f2216468487381ff00e6039c325841121ce46848ab831703961bbc19c40e788220d6c1a783ae80e7104487391a1233e1cfc38a80e700e60ebe3259157062e0cde4eb89d90d7627520ffc41106f6192c8b9869d22ad039e20890e70e7e0d8c0ff82db26260c2c19d814f0ff641c40f2829301ce03120ffc41121ce46848b98337062a072e4ec89d50d82270a0d0c01f014a15042a3815b0a6e057468e89250ed20fec31e801f014a0ebc27385490aaa114c0ee842b034203de8ea91452056432413780f682b7347c1b08cf48233255435f86bb129e34744ac40a5823215742cd8411082602948c941198aba056c00f84110002104c31a854f232646e485f81192272004c0ff8261124a1d0c1b1825d108e21143f19253039630848bc41cb8822104c8c98013217e0dec277837f09e644440e5841305c20bcc93581e1204507fe0ff8d1d0e79046620991b9236a0bb408c8269003104663a183630231153e2ae84130822464c27385a303ba09ac2099139222246d420891930022408c2a790be8abb105420991b08a2f10c40ef842e881f117c0ae415b882a104c8d884130dee10448c985f302b637942d185710a1a057420791b30c720d843c183d307e248c20adc4130822464c37b85f30aba15c4273850d02ba103c0ad85170ac20f4a207c4130822103c8c9415b8826444485f86f72046067c0c1898902b625fc1b085618c7246ca2aec413222210448c990bf236a13bc135859b03ba004489c90230a9f067c137855c8a2f104c20891930ae214340ae834d081f004423f842d071711748d9434d8826444485f9023033e060c4bb401980321da208cc0010c6a09a458e401f882604648d981190826154420891930a223794888801f0c7246dc964863b0c7e46ec1b0915d05be1a748bc4119803e04642a842b396fa42f2150c2890a2d04662a385f30822110c31e864325921e0c1b083f107e60b7c7b891990a220d3436a407987de46c200fc2a1082215442de854723421524873801f0a4242f403c82fd22e60c541b387f080f30a8420890bd0aa216f42a482b300f206842c583590da501e620882a1221615442de854723421524873919b003e148403c81cd20e206a44ae812f1f4a002408c854f22e504662de84110c86001c8ce8561023101e620882a10aa216f42a490e7003e01e4538812f1f4901e600f8053054210442a885bd0a9215048cd9235255e44d4134896100f2111415442b385661044150910b217a15442de8547234215248738537003e14841c591730172190c8ce840f0ac30c5c2abc64b22ad103e2a884110542442c2de854921ce466c00f80010c6a148408c80070012003c7d29135025e37ec134895b12ce1fa431292251696257208cc411000a014c0119071226a06a414582b502321fb4423438b88220c541b3923520e20e060d4854e86cf1044004800f1f4a44d46fd82e30fcd0a8600f8551033b1444008826a803f15442ab83810e7a15442ab851107021b4436b8de5082617a42cd819d033e09ac00686f11a1a09ec00f863d06ce408c15089ae870314446f28413151a07f40ee826b001a09ec00f8367135e0a848118fe90a9203e45ad89608543104c150818301f203f48888961135214dc21a42a1882642fc31e864b0c860a8485582c121990d9e1b3828503060e2a00fc41312f6103c2a4863d0c96110c5ad823b1302256c4bc801f0701157613d818312f5156e31e91988aaf16f431e8555882246622a8c4150826058c8d843ef8c7a472a0b1c63d00c1) (ReplayFast.packedGroup 6 0x105420987cf01fa10bc0088f350c7a1ad481190bf0b9e17348d89139237a46d413780ed209e1d2c8dc40fd9b8e1ad4277806081f3358c24440eb81d610542098445236103b631a898f13e203f453a40eb9ac63cd421740e78ae2073a067d2d71a1d02d64ff868513d5026e33b89b0810b04bc4b0405f819609bc05a402f813a062a012c411137225344e089950eda027483a401b84261544042801b0c4218a42b98571004a3cd421440258aa2006c29b8571005e068a00dc5510036143402f84430aa2006c28686230c2e00940678213082646d47d990eb03fe408c0109139149a20743de850d082642fc91d844900bf358c2144021802609aa00dc01b004a104c2a880cf0136039c8758fb3236a007c8de805f0292004428b81fc8037009420985510036033c04d80e721d63ecc8da805f0426007c2909023037e44e4526881d0f7a4b8c08b815d01d60a9c85f812f2476008408984490192069c21484c9018103ae20991b5029246f2073c54102ba18f422982c281370094067805f0aa2007c288876100ba0744229864b0c7a08ec6fe84d500e70a94114405d8826046487540258036154400f84130a9246f48da80250a22139c28691b90ec242fc3a59271204606ac888819f00e5009600d80250c4649c420985510a9246d400f91bd00be01748dc87610e9625cc4f890bf01f203ec4c79095139d017600d85510a8a033c02f801f054e09ac0fe80130b52070c091820d021d009620980cf0aa215247d9801f237a152c2a281ff02ba09ac00990bf004a46e419e81fd1ac6170c96b8428804b104c8da8213204644e4526881f10ea20743de826f0c6a1d2c176867f08e210a4224802500ba0afc14083ad0135017602e85d11365033e02f801b0aa2104c07380ed02de03ac2a49023019e088e04a91b282df00342b98571091903ae00d805f01da154405b850d03a205742a180ea81db003422f80e5007902de05b855081d7104c0739023001a088c2ac80cf22721ebc47740e78036017c2a882f100a6039c07580dd0ae608fc2ac85f11975017e2a8857706ba017c076814b01d605bc11fc545047d03b61ae857702961544209805f01da408c00680cf04d503b62a4816e810b007c20885210b7a468c2a4854721ce00dc8d0401b8036017e20885510b7a151c8d0854921ce084c208801f2346148401bc5bd0822192c3219157233a1db428c401b8aa2021429b854900be07440b7801b186e13545d7401b810a154429b805f03a2114c2a4816f003e14442868761006e03b415d835706020d8400d83758c7a0a9200dc973003627821b0c63d1f750c064ac8945060204bc7e2874b1f790c06878874b21f10aee8448fc120620aec065894480bf1544180805f06bf077c2774357a196434c7f48f8b20961d2c0d0405f80be021418084570aa2150429b845302ba33442a482b185620cf668785c303f90c06042863d010a3344161c7cf07690aee87a8fc1025e433a152d1dd23aa1d2c8ec422992e625644f0801b1f7502162a88229016e08a42098037204641ec8da801f237a017c7d980ed0196255415289590e9646e436b86d1217e34347af865f128a10bc21480f9010a251a152c955003e104c27e8947217e03f407c894f128a0d5c6cf4229882600dc811907b236a007c8de85510a2214348dc87610e96033c7d980ed0343032c4ac40cf819e04ce2098228819f003420991b5003e46f42a8851123721d2c85f8635034610b41188471227209bc1768a7480bf154400f84130a8e150c2a58539019e46f48da907b00be14442868119237205743b0800d0e96117c216840909aa27ac4ac809d013e04cc4d0405f8aa2017c05bc00d04d5026e1d289ce80e7060c4c7405f882600dc2a88547204641ec067854b1f6603b4065805f217d00de2a8801f0822104c01b85470a86152c29c80cf237a464c8da907b00e646e43a580e7023207fc311876113e210ac22e80b707ce0d7c4f589590136027c099c2a5137d04662098fb3236a46f48dc874b0822464c286816d0ec2046485f40e7882615442a391b5003e46f42a185390822464c03991b90e96033c2a5805b002e039c273850d02ba1d8485f816f096611fc22f89f712e627944f081330b5a113444e847881cf104c2089193002203dc207842e80e700442888d0101ee116c21740378aa2104c0d080e7001200dc03980eb2272088c2a2853b047f07fc23f87d70345088e20990eb044608a623291b28447154468284132376084c0d191b90452457485f831705da2e2a075c5370a92150422c833d02ba03ac0b78c3680e700dc2a88213082216f48d0919b226a15248738557062e09a471b40378342039c0048551042610442908223006e16f48d0907122ae152487387f1062e362415d910a806f06840738231044600242a884130a4203dc11f857308b2117c01b819920f646ec8ae815d0fe217d42a2911121d606a40398283031508fe3e78dfd0ae2139c23f81d70345039e2a8841108263ecc7d285370a8208fc19e80e702ba11fc6fe40e78a82039c1da41a18aa2005c0d081a30a6e15041618301067a057423f8dfd07690cf6008850d08ed0cde1fe82bf1d990c060d085548587068422181a2847f150429b845303ff03dc0ae41a3882646ca0d0c551003e1044209863d237a464c8da801101ee068411f842f0a8a)) (q (ReplayFast.packedGroup 6 0x19c07686230c3613542d481fd047e33647d94067882600bc00f91bd236a444401b907b004a13442b981df021e11947d981fd23721d2c03384810b9a408c07781a080cf104c00f91bd236a46e43a5815d0ec217d42a289a1035243aa017c02500ce00bc2688457021d00be01b8025005e019c0e68541003e03b431185a90c7a06cc3b09083223243bc15281168167009401b84c9046e03b2058cfbb025e4322033c067099200dc3218085816613c2033c44700ce009202ec74b016900be2a480b90992190c059921c804b104401284c9005e10548cb80cb0905016620884130c96464a012c411006e41c401784132326192c8ab8643233a0a3431e8447004a439c02e8415232e032c27684f1090a0fe496985851a36167c88581472345009602c805d082200bc20991930c96455c01b9071082a465c323921d0c86049406584470c7a46848ce80b108de001c24284ed051a0dc4112806f23460a740124059805e104420a91970826464c04290e7243a111c2f78058810b104420991930c8e0214321919c810b104401b90710826464c3259157051a041c20a919723420c5c16488bf03a60f2c4da405d882200bc209818b232500be2088415232e104c8c9854921ce151c8d0801b0a4200dc83890bd00ba132426884d50c96455c017922b0f0a010c7d2812f037e2512017c31713a6254404f802e80bb104420a91970826464c29b848306aa171c208841509de465a02cc3f909d900de2088413006e156c8c940378aa200dc2648059084e10842848155010901662a88037099201641af80ea80b300dc02e80590aa2132409e86211e6a19ba0b0c12f21d501760b08551006e132425385f100b9058631e8058827b154401b84c9094a04640ab84e88233171c1f54059806e1324087855100b21424042c15709e101762f584e880b300dc2a884c9021e13b201bc551082600dc02c805d010a04648bc816109e6142428890bf23720b9c09e847f236a0dc41a591bc827b104c8bc8511237242fc17384f321d6408c0b98413027a0c44748413d85ce104c09e4173882643ac8bc91bb062a04f609e82d11f66217410d87e324d644420b0c05d09d9046602e805900ce111a07cc0f90e2e0fec1ad92a481f31b540b086d0810b017402c8085017318f4031844725a613b2042c0b90c36021205cc03700b20174033841319d246e48bc8ee91dca032c0838415017212cc23f84d5236a408c770911109da13cc85f819f03060b9c4c289871302090c3a78158819717042e384ea81730574053c50909d9021601b805900ba104c67491b922f2000431a86170c32072429a8125025646f4096830b010a031c1418ed0810b104c8bc805700a64444811816f217e060c0534067884213b202ec059006e104c00f806700ba14ec2a28549236a46f404280ed06aa057421181fd0b9a4c748dc91110e960db418389de810b01742a4854500b2006c00f84130c46134426a8cd91f6608fc0fe82a7095e16a202ec06708260174875863d21dd019e01b841322f218f48c2405d8036007c02c805d0c8e18f42a08537021e188c23f84d109aa190c325887b0efa051403385110ec201ca033c01f0a4210bc00280c10186069c14182c722d645b485580cb22cd017602c805d00ce104c30d86290ab218ec8d94083825e257a033c05906be03b202ec01b003e109c2108511023234bc0764059806e1044209919322e6191c8d080590a42152424390e700a60c54003841106ce42f202cc4110826464c22384d11ac613b402e8484806f10442098059232600dc27684470f2a01762bc8a71071d00de20880590826464c32391a11ac6148400f801b0a92120c24391a321ce134462592af006e192c31e850480b30afc033805701f2016411e864b0c8e4c742a480c301821a541e7817307a10166033821b00b213b46748d6f01060cac02e405980ce03e423f8413204646d410d8fb309a218a402b82bf1ac608fc0fe851103ba42fc06180c122720f3c0e1817304de43ac05c8059010908fe209801f237a006c8da91b90ec21d2c16140f980ae08fa033c0f9047e03e415f8097096611fc26882a906020294674806686030afc07c82a909a211fc30d84b31ac6025c2d481b30d2a0c02154c61b047a152415440f9857e358c04b8005054e014c07c84b309a20c0411e863d003e006c2a4876110f610bc0b680728603358c20991b9236a019c00f801b237a1d8401f874b1f660b0e4ac89e1003b00744d34067882646d481191b922223ba47728d6309e2101c1be819f217e060c4c289871302263c2ee855f00ce1d3c45340f980a603e215fcd6309aa0afc0298488857f135411fc23f000d0aee27884ed0b420faa11fcd631e69086e006931c841b1a2c34489fa810713b4624808305b506fe4ae809d12d5062e268844682df05bc1b4836f230105be883836b222905861d487668293060c0b0413392de25d4343896281971db429e89748153032c10b80a8822f06a44d041138826269c4f589e1092a23b43cf40b5816a27e2087c0ed0ae603f4099846c81fb110c076c41501da15c407e81a303a2472a07ec63d01da171c2b8815d0bea109c0aa821b0036007c20a841301fa46c48de91b50366151402e8761237243ac625874b20f627ac4d0809d03522564888807f00de05e207ec0ed0b8e1222076c471003e) (q (ReplayFast.packedGroup 6 0x1862a8807301260182039c061003a1544286843f0851018600e855100f62ebc04d814500c2021400f8541087e1d840ae84cf0c7a01ca042c01d0aa201ec0f2809b0c86021400e863d0aa201ec00d8baf028a114c6fe864b00d9026e00e8551175e01ec00c800100fe18f4041848f0bf2026c0f2815f1bfa192c4218fbb2106458c81580a92289026e2a885490127143427640838a92111c90e84530bde073c276407f8a9200da00dc01d0c7a2ebc1da801d003618f42a8807b19d22ebc0098dfd11de114c6f4850d02ba022c03f864b0c8e024c321931d03ca4b44062837125c201e416f808321dd024e2a8801d00f6006c31e8dfd11de114c28686470c962ebc0ae808b1bd2006409889bb12c643bc0868093067226d2041c7610105024e325801d1bfa37a431e8baf0032128c0cd80b10572258a041c339054a27d44b9810d13b101fe1f39235015d01e61e1838d070901862888ce9033210a202ec01d00fe017433c867d13c5017600e89e50cf627e202cc011012500be1b682d28033026c0418061005e01642099139016a02dc2868511217e46e417680191a3a0174008902304de01fc1d2830908060a0200cc01d0031017603084130106016405b85112372142428680b5005e01e400e8d1d085a02e4059815d003e06642f9805d237902e603084130716016205bc059003a02e405b84308173018420990bf010602e4277809b22720b74073827905da1b5c8dc40b780c2026c2099139016a0164008902304de020c276801f237a13bc2c2802f00f218d417081ef103e4acc05b91b910c61d2c4fc86870e6102de030809b082644e405a80590022408c13782e103de207448280b9010613b400f91bd217e148414180b71f6600bc03c8681003a0be421480e9013e1b4403f84350e020a0437283f501a235840978132817302d4030809b082644e40418059050600748bc80b901da039c1828ce91a02006c008902304de244c185821122ba0c4418980d081db018404d8413227203ae17190be81cf0184017805900f21a0400e841313961a2434389c913a246cc6dd80cb88ba10a205cc09b010601840178059003a104c2868511060a0ddc00cc9c7139619dc33d8019139d02d60308413236902ce02c8083005e01e405984f109da1434284815d044a17ac10689e88167016404180790d121a1c05989ed09e213b428482248167018404180790d02129c2f584f08137018420991b500b200746fe806108260e2c030809b014a020c02c801d1bfa23bc2bc837081370184209808300b200740098d01237223bc2868dfd005e01e434091bd0ec21d2c4fc86890d0e27ac4ff84cb1b75020e030855c80ff00744d9809b1359018602c802f00c218f4325801d02c62ebc03f8dfd085a10a4008850d0a22458c8ea91d921923eec8a281cb042e0bb400c89a5134619dc4d3407f803a01640b1863d175e114c03f84ed084a13c400e805902c601ec0178079031a089410689ed0d0e27a2036d163219245147dd90ef042e020a030c64b00da016400e801b175e18f411d8dfd08aa114c477802f00f20a0c2868de902ba022c0768f9d2156438c09781330832075a017c0b300b2032c0028011001a164401784d700c201e4340828308264574146907b0186039c05f406180b200bc03c8681017100be05a8059019600340088591000a01e43408283003a03ac31e80c3088e10a403086b10ae215042a483f50806052c0e9802e81db0a2403c40eb816a133403c86810c7a1aba073c5f9094d032e02c801d085a016403c8681016a02e622b920280db01b403c40b580f202cc209828922b902ce32584130c7e46ca02cc41100f201641449156813f15e404f40a38c8a457203cc079082646dc31c80790345027e2b984ec813b099c0a4408b866617bc90e407f803a01ec2a085470a92039c158815c80f7142422a842880f318f4033c64323ad017e31e91d6806f022c095402fa10643bc05880a2804b190c8e7401d882a104c03c8025005e00dc00e84d108ae043c03d401d803a00dc012805f003e151c29b80670c7a4764311851101f1007601b802f004a01fc00d801c80bf017c01b407f80be01ee06584d1084211541a084ea803b1ae401b801f06ea007202fc05f0992111a02fc037004a00bc276850901960d1200ec6b9006e009402f80670c46134426a8cd10ec2278431e8959003a3eea033c0fd0049017e01b85490a6e00942e3842103a21d8426a863d10f605b41144037804a104c01b81fd2372017c00f801b016646d48de874b09de358c210876101da27dc4f584b309a6175c4fc811323661a0405a86610dd638d202fc4f1006f00dc209907b005e00942e0880f0b4646f402f91b900ce0aec27684d5084e46d4431874b13d6256404e89a102e2001a033c41300be170401281df09ce03b426a823f04463eca02fc4130b8200dc83d802519d214440dc826b03be0774811800d236a01ec89c805f1f6500be012802f0842019c276402f80ce13c4012806719d2027c01780b90bde167c20991bd006e203c8dc911120f63ba47728415217e46d4431874b13c227d44f589a1096e02740d4815912b2061c03f898e8173170408c9302813f00bc209802508fe408c26a84c90c36188c888803720f642fc0cf8183130a251c04e809f069a37bc4be4067882600bc012801f0036) (ReplayFast.packedGroup 6 0x2362001c00100050566000881a82ab000492a4151800249ca0a4c56f0721051e28881b319d210a42f48f60828b14a4457413d8a2233a40fe833d032104de00087a68267000492c41318626043208cc4491895044e10b811481df0b845c640b180022e22057c52913b5008688c863f004102960008e32804302bc08980a5224202c488880210a52003400380450df6326c0a140b1814a044c0068007008a000408c923e814b448405280b1223e446431e91110226004c84f8021137a12ea058c0ef221244640899103004204c41098d73105e223c05841318226440c0108f6905c2352c42c9229016302c400989dd026e34a2077c1130026008a052d1031f26448487f8217213e03bc0529118825f14b418b8dfb01db345c6c440a5800203b40529102822702bc089404180020102093c00b0045044e0899118823319ac321911c82274484010910b022618f488880210a521b2c076c66b01d904560008b76822713dc84f410f800211d474240b78002029610b88d911ae483c92d82091cbe07c2010c0af022a000405280b70016001c02280212242440c020c3130f361e9c599920f10ba34449304021a232029488b9109021e0084118861d0016008c27680410fae119404387af1a5e0462020c4f102260102087d1190c7602de88c863f2242440c31c8127021d02ce000887d16bd02960578115224243fc88180a50626000484f82e305a22ccc42c920f04160b4442b925b048a07ba052d11921fe448488180b3223e442405b80a5221600343eb8465213e0bb40978213046a2e2c18583d905b504be89080b3223e427c17680b70002001c01f806f1ffa18e4685911c814b440c89080b30149044e04f88808083010470488808167446405b8639223a44240869117004213b428584f10b7e0c2c18b82db05be437436682d7078a0b2418d815d0466119c05940b79f26085c0938209105e209c99d925b004202dc888911709da13cc3d5910b0a22044a093c021222e0c2c18b831321ba442427682db1892049a08ec0011d85045e0098296822b18fc88c4021a23218fc01091188227447c73b909e81db18e488e4021a20603b488580210c7244740869102804318ec000830b222e044c88482db05c20e74010911f22420c5c86e85450c72447408a801304d613cc2868f252236056c53e8eb52245045616d90ff0612128c1ac81151f2611940068040822b0b6c17080fd85123982076d10301fa03b2089c313062244842a590dc821f4474086c0011dfd03f60008021223e02dc8888521213e140431c911d0e52112c7c9800b0c3a001c13080450381035600080d481db440c87f8021014b029488f409593b610040f84021a22e18e488e80ed2216144404a80fd004243fa07ed117054e001c0088ffd1f26085c88d826f058103b6000863b224218e488e80b72222148407690ff01fa4424189810d1f26002c76382e1137a2cca086c44b0512069207ec6390c7603b487f911d0a4202dc88882fb004634947638005001e0c2c3128f930776112c82c840b034a084c1418f5d017e031c2678b7a81db44842908001223a02dc88880ed22120c4c88d8663189e0ffc46c862b111e483c374843d0d16082a076d11d016e44440768f9301fa0c2c1dd905914e2446c7fe826f023903f688e82db05be0b841b1911b043a09a4144928a81f304bc08a40ef80fa4422076c9db0896221c013909e81cf000470b40b980023a9205bc63d223102d60f2844681671ab433040b18c7a4442057c63b223102a616d815105b9029684f850105da19c488d409b80020702049d22525521302048c59b209d0216231840e80f70a2c000844080e7053c113833a80db152427540618f3a082201ec437007900e62f4803880bb000469d4059a60a05fa00fc66b003b000491f401b8872334c7704019a03649ac85e4001882200048cc84110826000431e91928003154400c801d0002104c31a801b003e13cc2888509237201b48da806100b21b1c3a591bd014a017412d883f24b607bc1b8913908ba37f202ec0610aa2006c20991b5003e14448dc84f300da016436386390e92006400e826104d219f402e9139136e0af435984d71bf9016600d8413236a01b400f90bf09e6006400e80010c6a240447e87e3244a041412d865103020984134902300b2024489c80531bfa0f9c780406d8036104c2a8801f0a2246e485f82e105ce0bb48bc913905b60b740098150803f006c00e841311de44e403991bd236a007c00c800104d24a24292401f803e0064000863505c20b741b1825f0aa2007c27784ed05ba09e41b182db0616006c20991b50b0a148403991bd00da46ec4208845120a11f437386650e021b648dc401f803e01ce00d8551014a13b200fc01b082646d48bc801d11de44e400f8413003646e417287052379007e00d8413003a23bc89c806d2376154431a81fd19d234042c2801f085200448da91bd217e15cc81182e304de07bc490882106261ccc8ae836d222218fc2ce80f880db18ec030c1a30037191c00e8551175e01ec04d80610a82006c0e8815d0852115c158401b88a6192c00e8dfd0aa201ec00d8baf0136051431e806c80c300742a8801b175e026c03d81450c7a33a432180610c9601cc22384ed084a01b47808f69249e0adc14d83f307920f0c16f830280e700644b180b121dd))))) (q (q (q (ReplayFast.packedGroup 6 0x9940f6438f896a0f5a132c265071e42f41589172871f012c1c782b109ee0e9e1f19186871f098c3b5434f94e240520dac63d204500ae026834b005606d40f6838b069e346c814438b9a36406a1a7cd1b09ee40b4333879107d507b668d8fe8836b0e3c47140ab86fe238c02b81c3260e0e9c994402b91c6005c1c5838f015618f4996802b11c60d3c170837f029a1c6c8d88ee9204613dc00480dd036a101c5a7821304ae07b2203d32d11c60d3c19280de836b0c2c8db866b036a2e2c1098b4e836b06d4255434b8042101c31e8021069642fc8bc8b2123690d2e31c863d004206b48db40d9842e0d2c1718b9f01b21be404a831108e616cc27d8532880f014431c821d1d5d1016276852113b51006123801c8233084c08c4345868a2db21ffc36723350a961b391b4848f0a94123815286930b941a443fb8c8646221f5c63b20650e2e31e90be84c7199c865408f89ee098c7b78c75110a208c238841d0716023a1e5c09b21990bf68b992712029033629483ea8157406c68d8fa4809b013484180ab009a033431c8771210e096c7578f83008a4a62136c35502e102ae02690830c7a41ec026c0ab009a008417e804f050e09b47828153105e3b041e5863b1f76346c81543cba066346c7e142fd85fa02aa1bbc04f05830b0476042fd809e04dc41788471d820ddc8da864723c5033602680210156033483882b520f60f2c8408d6f0a420bf47ec904b05c602541fccd1b1f050f2e6e78dcb0e36412c1bec2e309ee12d41f38ead1db90bf6158904a856b18f4841425787ce208a066c0ab009a008417e80cd050e013c09b884708d5033612b8287009e000c09b818d112220bc42387bb1d820ad41be91b5019a346c1e5437da39a034c8f14257809e04dc42e8847105e208c143837d03ee082c61381e9059e095a1f3d33b1162107c20e84e107ce138a17ec0ab05fa0b8c027826d026e208c14281ee87cf17542d6855f005b12f4016437d809e1daa17ecfe904da02aa0acc5a305fa0dfc1be87448157013401080ab20d2238c17090850ea209a40ac40ab81560f9a1f5c4f7028502ae0268021265a0c2c02780aa87cf0d5c8c343d1843a05ca122c64723b50136026824521050ee622580030df622142908d770f550916026904b048a085c02683b920d22e7c18983d8848b0134841804d20963e0c1e8906907ce01142dc824487cf0b8c11383d98c76422a1e8c04d07710f3e31e8fb287970ddc7de43ad9f7a2e547e042ad8c7246da055cef7032101361d6804d055a02ac8eb86411862476a156c63b015630c431c91e6809b0eb4166804d079646cc0c8920f0c8e0ab403343af84ce0a121d6c3ad009a062c9128377230d0e9609b83a4875b0ebc026818b244a0eb21d7c04d026e0eba1e5c63d009a0a1c0c59225056a46d21e2c77918321cfc2e18768877b026c7df43bb83ae19ac29843b980a242143a882bc876b163c2c484b70aca12621d9c4f721690ebe1d2863904390eb61bb91d48757356416e42ada30a386c8ed4265a3060ac48634245809a32ba10ac66b0551039e1228206815719ac0d8849304d219ac144804f036202ac0d080990322039c13283b911d608543e4868d055a3aca180c66702e503be47180ef2659044e333811284db012c133820d050e20bc423820b04ae0b3c0dc41c184ce0702055c04f050e02ac0c541bb84da0c020bac66b092604ec0ba81ba8127058c0498172846b0a240868c9504690ea6333826d03610e96417884709810e765c1835a84e7123c14182728717112413089391895089e189822680cb0a241c54043825a0194064804287270e3c1c94391911e22c472b8c9b1a51033610b8b57089603321c7c2e103650e2e335822886ef0a1c15a405d851219ac02e43758cce007215fc667057d0d9e33382bc85033dbc140882f098d0d7e0d081d6856f01441b482b6835b01440d6425b8cd60a2412d435d858208221adc05100390d5e333826903610c1e18382de86ab0d8c9408cb6869b003414b428d851a10321a5c44b16ae009c4434345826e211a137c31304dd077e14481de8333099c0cc434184ce026a19cc7151a320d6c16d430f862a05520d2cf0503490c264128172860f0c2c08a40ef861603ba182c6230b510c0e134830182e621245d142d7826e2eaa163d05f058e3e5a164d281030d0b1e53890028587491c0b642c1826e20ba15fc16d24b63be215ec26903310ade14482348003000428f42b18002140a154c00109410a960008eea853b0004536409980020262140c001247909be0008cb084bf00045cb425b8002325a121c001089d08fe00084a8847b00045b4423b80020eca0e3c001038d08de00088b8846b00049464233800234b2114c0010755089e0008b32835b00040d642258002342a111c0011f0908460008bc0841b000465941e58002341a0efc0011a0507760008cf683af00044cb4185800206120e9c00119e5074600086ce839f000469141b1800206c20e6c0011269072e0008a9480eb000403a41c1800210120dfc001183d06e600092388367000460d41a980022c7a0d2c00115f9068e0008a7c83430004904419f80020c3a0cdc00117410666000892e832300043cd418d80021e5a0c5c0012495061e000929a82e7000439741718002497a0b6c00111ad058e000922082bf000431b415b8002) (ReplayFast.packedGroup 6 0x29c041406d839e1524092807f0666382403640c780be073c32385490386015c98e832b18860d4c19a83f507920f0406380bf1c76127407a4069881e4874276829f1c0a111c0e483f7254204fc01a80690669104e0e18057263a0cac621813f00520cd41e480be83b7070c0ed4411881e073c2a4805f243a13b40a18e05074f070c19942718c8618f420783a704e205c4929802f22e109c60e7854919d209c2207c63d0c86103c33591d6881f073c2a48d6f04e510360129144839f191c0e7440b816e3dca200d0e10802438a204c0510c8602520e7c63d23b618f419e90ef0c86073c8eb435b804237141ad4247800e0114123440786320072200c0b71f2106167e281851f7d0fee28782f90dad0f76074841a85431db415043d782c605cc9128825125a2e8a1e7c1851cbe08921dec363076b3bb40b94281850244a21d3d1670cd245b21a1c36d06850e4e71e8273811e0072138c27105c609ca168c66d231908ee3339186840b19b48f741458962084c102882b105a4894929814504760b42115c22b09fd0e2e0258ff4871339dc858437d809640ca1afc6471c0d0d3e3259154869706b40104343a3da06fc8694233846647721a0c04f026d0cfe01291dc867b18f43259162866f192c894411b9c6a046c3be42b18c8e0ac202fc64300bd0bf61549014856b40d46e282a880bf017c1af82b485db386c95481d6858b087405842bf85a6494c0b8423386d6013c11942b18c7a476a147c9bd00390a0617190aa80f70dac03d427fa1c20094871427785be48ac0bd40f181e2100c1628d37117909ce173912a84e3428417290ae84cb0dac0a8425784260452129c82f108e0fb2037c459175e30dc00384d500de382a04cc1b1186a0262123cdc50039022e2a484ed243a3814031808a847f13cc13b423b84c209fa0eec00f004503ee16680fa80e70d44039419b858a0cda045c54901150526288833c828b19ac93f40bd8b9602f20a1c5e9067d02b62b980ac8233139c138402583ce0092089c3430291041e028823a81fb1ccc0c340fb85c60e22033c59d209d0176323914c809b14b418881dd033603ec0a1402580ba00948e58067009a432417180fd0b4635bc6f2810721de152c06991db02264662083c311173e085c15880d081fb019c171802500420f7409b8b8681c7038c05f40cda02229c47cf406780ce0332077c5a303da3792033c0ef004a056403340ef80ba00948e540e785c60b5a02ec0e700ba009402680ef236600ac06840ef81a2432410b807d0489039e012805d05624322068d02b14e23eea02ec0cd00ba041c012804d01a2039c471932d06fe2a1c170830b03662e2c8158213001203745a740e7804a019e1ee836723a9017602e8067004a4614012804d012e43bc938902b009603bc073802081df3c4c78781a9046a224445991d70c82476c29481451a52395c1da843c80bb0174066c0252309017603380cd00b9023e028802080bb0094026919921de40ac068805d23b628a41ee808f219101760688025009a14a402e91d7080e0f7414081190df50176335805d02320a3a066c025233243bc1c9804b23b6033486440d9857e466a033c02500ce461204dc04b06820fea033c04d00ce0344538809a81a300947dd821701de0f74140409b804a40aa033c0250096099c04d806681830d3c7d0406780ce46ca04ac21d003900961a580251bca05642d1804d00ae025494c81fd0c72034c06080d101b2085c5cf831104b643ca069d27103d903467c5825b2199030685a8fa12316462417680fc812b0d2c0128159009a35bc6f284f30a42168c11f824701a2034c17180951f4a085c5cf80c10622439a04ac521012a044c113c63b1f85044e1c7822681a742f43a68f8a81a3034c1718d6f01a22e3c1e740d1879e114406840d3a17e034c08942479bca13cc6b7852122e63e8431e874d22f108fe6f284f30b4629c40f6823f014a42741588ff4847f45cc1d390148183015c0e1931d093607b403b80bf04e603020f6c49b0b9606aa06cc0a51f21009606c804d0696015c012929903da00ac7c582b124e23dca0f6c34b009a07b40139271036907b602b92991f16001c171801103663dca06cc0d90049039e93880aa81b301341a580572532105c06c805b05fa238c996863901de0b841858fbf1f7a0a241348a2a81b3036401380ef202903667b986390096099c1de402b849a1002013c04b047d0096015802701ce465c0128fb9218e3c3478482e308a203648e640259f72085c86391b1172220749078e470049039e013802b06963ee40779182804f00ac0138fa5217a085c0739173173e0c4c31d91a081cf3e94077834a804f00ac1a581ed029a1c6c01380e7049a091c3b5424d842e0004129824d19d5039e7c58d691aca0df2013c26509ee095c10b844b004e345441380e70319095e13284f7029a1c6c7d08d691aca238c1708fbd04d2095c0f742659f1603bc85a41f185c2238a0f6c02b0696053438d81ed0c7a07c2089cf8b21a2432c189811283e33ecc85f8ee91dca085c27b8257172107b61a581ed22f23e8410b918704d2333440e920f0c86391c8c441ed8c7a238c170814d0e363ecc85f8ee91dca07c427b8256805700ac1a58265071600ac1a5826503da102417183d688130f5c125c38f1e7204dc0dc824b17550f5e68d901483db)) (q (ReplayFast.packedGroup 6 0x38a00dc1c3006e07240d59271003503c687b909d1f22439c29480f084eb1914004423f85c6089211ccfc9015e469203fc04b00fd077e13383b483b747145c090c08333012c0cc41d7834e12e208fc11f1bf5074e289842881f704740aa836b01f5073e2258fba82f305fc3198178839301e42d28619014100de30b86210aa600da018c5810062052a0ddc13b0c7a45120d6c1d321bd05de00c813a8283006489c413b801244e2053c0a7087103d61f980f4824b29c42a583a70f25041e23f82a281eb100c18f814081e700a419540f1889613dc5d940798bd216943108552801300248a44077889601d60ad922900f210ea031c50b0edd006e98e807700290026004806300364384078906309260a2c03a802101e644c41dd81592252453c324914d0a5e05da079c49303ad03c607880f32262056401081ad027503ce0798f9914e2402402581df2252073c0798f9914e240246f284f307c6451a079c44b04e903c68a781c92252451409f81ba811713bc93284f0803700240459063009e03cc898801b229e056496280f503b5006e11c914d0cd6006c0788363120e44a2079c08b20c60a2c249866b0012041c079408b811629c4804804b024a44c40e481da83db07b42774125824a008415b813b839244a2092c009011629c433580ef229e07248948289047d03d61948beb05be148409d408b80c63e64225808b01ea418a045c0630012022c894828122620d2c11c914d1f3219ac0ac81c3229e1db485280b32296049429081d885030a247cc844b0cd6041c010823f051a453a11fc10700420dac94f9269061645342a58c428117018c7cc844b001208fc0fb808a847f018c7cc844b001244c411f80530c92001c8a6828104eb09d4146cd6f1bca14842798728850344c4335914f06d61db413a80770b0a1cd448f89292452217c4ed826f05a901de0e180530956126c1d0807707060f0c05f423f847e09d64ce8020847f3e64324914d047e03bc8a7423f889619ac1b583471462067c290823e803f0a24934401b89260b62004d1490036007c025804f2012023c83180092639050618d82da8107070c091812b028200a426d855280d309d42c286170355018e04191348037452400d8083226a450c7cc8021011e112c7b786fb108e14a48a68649225201a411a91308037020c89a91431f32112c07a90630036438403188aa8037020c89a8f990896450c00d8f9908960a3200dc1c30a4214a41408c43229a44a4185832f0512248c247801a851b10ec446928100c61382140c5210a520cc48a64275838634cc6214271889602ea137c30b0985091626a81571dc1020e0419148841b150c15d413b86c604ea0fbc3290386310c7ac8da48107007c027804b0106418a0edc2352251075e66a80f38042013c03d80f317d9073e01083690cd60c3c324914c839318fc8a241c5a63a09ca0e0c04b026d06ee31d914c831b012c804417b855240220a2c667028905ae1648274828b012c0dd41439b7205ca09fc52f05410496092830b0dd2242c486888f2552131421e412583860b6c621812305ea367a07ac493009e0c32078c53111d6124c14640db8092061a063c7a1242207da062c04b1e7102ee27b8a30814f375c770409b865a310a045c08f00dd020e938900880f335fc518406f831a1bec92380da80bb2a341e98742809b377c00e403d809a00f4325915508120084005800700ae41a468d90150752461a026c04d007a44c420480211a36405401e809a809b0d3c01ec409009a00f400580210c8e346c98e805d009a029c0058409004200f498e8007008a190c10e808b04de421a01ec04d014e11640058dfd0f9e1024010864b00f200648b0864309e6346c98e806f0afa05ac01e813f0106122c38e8446814f1024010804d067a002c003804500ae002c3218647014e02ec703801c81770c4c16090870ee20a2424b84b12552388a053d071233a0bb48d0405da11640cc1d491e2809b013402e80a7001a10240108d1b000e402402b80c520c5029e02e804d001a0094123405d866e01342048021001a346c003805700ba192c6aa81c120cd0176325900e809b02ec02e80bb226a102401080a7016a006468d9009018a418c85284f70096080436d8313009a438420985210a7e138448a891d115a22cc170914b120a217c3738c590e021d648a740c5850e08344238651228d02ee05380bb056102f61548fe881770c4c05c863d067d02d600c83ee814f1024010864b2252346c8078267050207bc41281d71aa9022e14483130289020e323854d038a111c09585eb066a0f0405e817a807b003422c8513007a1354078407f84ce097203cc66b1aa901b633691ec80d3311c8a4406389ee429202fc667239900d617182be8033073c02f801903b600640e7854909da13c4207808a8033073c034854909e213b42df84f30c96103c02f864300c629c4041829f1c0a008471e8447039211240928035018a01e416e82e102da28c43ee801880d301a4036802080d301a432580c680db01a40a680a7016a004c036807f000d029e05a863d230a073c2a4863d19d2103c321864b04e2029c12240b580d21042053c0a723ba19a48eb40a786260d0c0a8406980be073c2a486470c96104c034408b8116050c7024083839e152402f931d0656050401880b480ff073c2a4805f0176) (q (ReplayFast.packedGroup 6 0xfd40b28d271e0209843f8808f010e0c9416f812b06c614842a2825d03fe210423f89e6810f1fc4047826104d6142400c8087085a1124236861b1c0a13c40458521064e10ec16f8a73111506060078dc500460604131809902e61fc40d4905c84c70604007802304c6433a0c0c00f04d602a417b82f307ca09446e282e109e64abc0b68099030221c4826927520a506066e280a905c209ac279815f0fc63c14022818084c7014c00780a905ee0bcc1f282511b8a0b8413584f302be1f8c0c0ceaf020a023c0c083a28457053c0f0822a84831d2c120829c84a7187404387d684a337140078099003a0b4c047420f86f20b7a01dc00b04621874763924f00761fdc1ac8b12807f002c118861d08ca493c3fb803e830f000c01e818683cb0c247574187830e40ac0f281870c72083a102c36905ad0796001800b018a00720c3c10f0006302c10e8c0b0096061c929800b026e20bc66f8641006903c60258fe88083152c0ec4003800608ec17e40038006004c0788041002604dc129837523be18e432091f681e3004c062c285263a023a001c00301770c240ef4003818a405405d80c50006012c00e864316d5000e809804b00060c048be40c581e203140c8c63d205503160258137105e2174321801d018a0d7a078c0bb204602ec078411f8cda434a05dc11f1ee6047c05d8c0b047e079431c81ce823f064405d8205202a112c1dc808f050a3fa46b780ef0a42047c7fa42058176112c0f2c04b05820bba0c8c1911ee637ac6054195853a14047544191817606440f880768323012c605866d05a238f4052864121f208140f2837706260644010830f0de9047e188811e818b0c4c9308251041502ee05d81950176302c7b940bb8176017c06240bb8176199c225826309ee107444282c1205904d61618134818b302c81440a7814e135477040bb889602ec0628fe8861f48a490784c516ad0b5e02882d6861b1f84935403b83f6493c3fb803a8613012c80d406186220182181c28507690a1e1438ed885db41ec16cca711f650346068908285a7006498e907a8593013c0258fd6858b07948f142c180961a4215fc2e11d8d0a8e1519068811b014c23f808c8567012c81442b1809640c2151c23b0131081e104820706160a0c1ea42a1a63a008214fd09306d641aa149c04b20590a360279084848b18a4122408b8032022a145c75f07f50a160278de680bb017411c401b803608e2071c0e320c50a061bf83aa84eb18e48a241d38ab2027e314809f0912074a136d0f50a22439a12acddf1e7108fe3358fbe84731914162863f2105083e335902e83e319b4333903e83d70b8c25a41df88d200720ebc645058906e6336836b01f9069638586d107d203a20d1c36302fb09841da4179809e06920bbc2e5037207bc12a830882df19b40b741438cda050a0b7c36b0605043e81180f199c60aa2071d2c701610176324805c81af023c75740d383be3fc2034c009227d0176322801b01e2017400c813b01a6461c8c481a324b601a48c340d387a2006c35c882510be19cc8f18c9f21e201fc01088e1219501fe6b78de50b46070c07785450a76034c48d406984d2038a02ec05d23c2462c8a581df219d01760b7805d0c7e461202ec645043a03c402e801b003201a400d807702c6489406b8021039a0da45b68fbd00fe29c414240d79bca13cc31f810e80bb191400d8019043a01748db80d7232501760af8173104a05dc00d85111bca01720bbc2b3233505be00d801903d503c632280f11c7a18fc8c2863f02dd043e03b91d5021e03420b7d1dd041e4752078c1770037192c00d405d811e3c1200dc645003500d633391e2803700d40f5821d0036017431f91d480bb0c04412826907ae07bc0f8808e806b191401a9183006a05bc8e681df218d00d6322805d006a006a071d31b216900d610e8179043a057c0a68ebf1d761c6c01a917307660f9a06bd271204608fc85f405d80ba44e4034d1b503be42fa02ec6450c920874139863f04ea01a4538821d0036476c29488dd02e205cc2c2884900ba477c816822500fe0b3c1aa405d80ba035a034c63f043a09d403491db24e203c446e815f062a161444780e301ae08e2071c363095643ba034c63f04ea006c10e817d05020c2c18a88dd00d2038a0bed1db0a5209b40aa405d86c6015c0be805d265503c646e815502e216141b187eb09564cac0eb80f08503478c0ef90d0842b14a4272420f86d6035a0f5c6450275035e13483011092096414180d683bf357c18041c986d619b403c419f80a20d120ccc66d033105be004913a81af05b40f58154810717ac06b40798096077a01ad27105f9006e325864900f246c43228079006a006c010806b06de46dc0cf91ba803700d400d80792272020c85f8e4b236e46ec875852d186613dc8c99271079e408a01ac0792379006e03c90bf003601e47259139006a45e200dc0791c9644e48e290c5239246041718173023a089442f8315204e0b4c8768a71003605ba0bcc08f0ed501e632283930c8a01e40bc403586d600d20bcc63f239501e6324863f1c7a015c03c8179253243bc8ed91991b0243220bcc0f301e246648648b3d1f7503ce9388de3034a475a071d0f3042a3fd203cc0790107015c0fb832901064c7203cc1c300ae006c071931d01060c841078179017e01e407940e38526) (ReplayFast.packedGroup 6 0x68422484bd20f621bc30a889f101a11ec5ba82eb0326040409682f1065605847d9402d8116010c0368b5100b63714016801d0f221b2c027808f23d614842959089013643d2016c0a91e5e3cac79c8c2f251e28c453780510a4e148c2d6802c815319b40ca829d185e4a3c3c88a310fba21c429385230b0e12f473484ad10c221bc974889f08f62dd43a582e90f61022e01f8085008611848c990bd233e13e41cb81730f221b2c7b581a12342148429590710136439a036c08b00da03c408f8f3880db02a403680bb237102a6021808b16a202a481a83e323c902a63368515053a29943658a310fba21c42c68587097a157c73484ad10de227c00e804b204640ac23d80b316ea0afc7b9408b810a11841848eaf2325010e01f8043001e022c027808f263a4202045c085011600fc12a408b807e465a043c2f3045d0216009824680eb0acc00e404d807e40a4111920f1a8a0822024c16b0041010e01f82b3009900fe0438043020a00fc1bf8de50b4635bc25f926d018500fe00c803f1c960122037c04b2045012600c808702be0704811403f80de004c13585090046021419c80a905e6010c082808724da143400c8201007e312407b864d00ea012415d845d085a134c330822d029e059419281288093004c98e80a905e609ac284850d020a139c2a2827702ba0de422e8049029d01d61008019010a01bc01f80f70c9a046c6e2801304d61424011833901520bcc1708043020a021c936850d09e601d4158811901b60aec22e8fc1085a134c330821325b208b40a7816506f20e8c1038057105e20ac14387bf0fc6489486781390ca243c203ac11b002609ac2848023067202a417982e100860414043850d09e601d402580db0576117421684d30cc2084c116814f02ca0de4103920f047a478c87891df027e022a06dc01301520bcc0218105010e09ac93685090032148406d855906c60de43d7814f085a08b42248f01055e10ea01fcdc500de004c0118043010e086c01f812a81ef18e46e2806f0026008c021931d02550216021806f002609ac0848121010a18ec0834085820a004c05482f301ee053c135850d02ce117c1068084820f010c00980a9010e09ac011841702120b84279810705623f041368243219d04667f78ff704863dea083c0750096022c12090cb1f7a090c87d40db8032046425f80c380ae09da03ad02d048240d2037c019040201d403780db1c7a193402182fb05ba0de408280870046001400c8201020e049c07a81ed0386053c07f85a101863d7425384cf25fe02fa083c2fb032e021c1428107210d049e17d82dd06f23494082807281b7010c03782fb1a4a01d4082863907b901be043806f00da02ee1588eae80eb010c08280bb1a4a0bec03a40bb80de18ec8ec407581d21bcc369406f80de371402180bb00ea002c98e8093210502ee04380ba80eb073c03a406f9b8a302c6e280870c72036c0058fe900de14040f2406f82b6483c7f4806f05c20b6c1858c01203e02cc7bc406f80de090480e80b31eed01ce039833b03f2100c13e410585ee0dca07fc1f3045a0dcc0a740db9b8a010c31c931d010e0a140b1815b0126489490783ed1fb901be81080b31ef90126356822d0cc1010e0108043011e004c13584f301520b84043801d0cce40b4865830d01b5010e010806f024e006402191b90032010c03790bf022203fc005804881ff021c00c9022808701bc09380ff219e021c0938051046a06248ec8ec704621874170804281ff01bc00580ff020a060c02490c900a2187413083ca830701440438235205d041600581050092060631c90c8820b18e4043902a81ff03fc108846903c503fe043901a8093036c3f08cc905c202a2021c2610306036c024818b0fc211243e1804301fd012602480db0df61f842908104818708b47ae87f725fe030a037c02100de014400c82352366006415641118032464a037c051030204441dc806e8313410431c903a80df01440c4863900dd062611a8fd3047e031a0c0c05102220ee47c58051010e140411a81811eea30447e441818c723efa088c05102220602082c18309da13c42798585020a233c0e3418186ea4692088c6390739041e1448d2505f60c2c16e8c0106c6184a063c137105e349417d830b05ba08241b18213198e0ed2043c0871a36031a07bc327041d031e043835b1a72031c07b800f015103de179822a818f03dc1ad4087818e05640638d39020e04440478019010e338c9578019074a41f2043c0c71a72041c0888087011e01be0e7806e810f023c04381de8223003c05482f30311041e06380f7801e008c07b40c7801e1fc41ad408da342467409f91a2810f021c046800f01520bcc17b826b0a12008c1f2810706f604440d78744811b021c00780a905e60bdc1358509004604440ac8f4b018e02340d7874506f6053c0f0818e818f021c0078023018e03de1bd82df079a0eaa063c087001e056401180a905ee0444179826b0a1203dc0a781e11e02084c35b82b9033611fc0d7837103fe07542f987450d460d8c10e80c72105021e0438253001e021c53880231b8a04ae0958099211104ae6e280a905c209ac279816d013221c436390930e96423a043cdc5001e02a417982f7010e078478082130fe20e14183408ba1a643e41218fc4810f08040c082511b8a003c13585090152)))) (q (q (ReplayFast.packedGroup 6 0x2e54078403d800609d40044033816200cc8348033007a02c483d403d80663abc0278285011e000c07180b707f100d60019142806700cc01a917322f205cc34880452532025201ac003226200ce0198035232607945388fa5042e036201dc00102b6084c9148b15189500de185815b022a48a490782130416312c1418449184900d601e8033806600d40399271004a00dc10d80d700d642fc0129023004202748de4037817a01d4012801d06fa023c0258f73006e085c0978ff4806f070c01b81ab0106169201ac03524e200ec03782a4807700ec10d80d6807700ec0258f73042e000201dc3670c76475201ad271000644e4001818d1d5d00ce02c8035006645cc6748521033a020401d8025028e11248bc8c890df500ce01a8059006600f40428a71010e021401e808d011e29c401f408d810a00f4012809100a60234873405380ce29c402980f50386076429085450a76052c0ae83e101c20c2c77083db017d02460428a71007a01c48d08fa5217a439c10b80ed01f10216042803c80c7019c02b8062810b0c241ff407194e2014c03381c303b2151429d815d01c20d92031c1ed03861684031815d01ca0d92019c071004a33a40fe85e90a4214440ce834d0006021413d8081011e16a40a3831d0c420a2c2e18449019e03d415e86d102961c04019889b070a1dfc0a782df052a0b2c18586a3019208642478fb50e463f3a042cce903fa17a4288819d0402193404285a9028e170c32a86d0810b1444033809f0bd205742ac8245019501c6001819d19d2148409d818d00e202040a384490df644e2038c2a70a2206741a681fd19d202440ac86391a1e1d6c39b873905be0b7431282f5013e06bc1b2849f0b2201c4351408199d207f42f4819d00ce02040e94035800600d4042912d22ea05cc4128099019a085c1c440998006304c8964085806a00ec0128099001a086c53880c50042405413380850fae11c40af83b50f8a0dbc91b90ba813300ec8bc809580563e82042ceaf22f500d6042803d012a29c41848025006a0af40cc91aa812b00f405b81731f5a3e245bf8fa8810b09cc938807304360074025840a80e749c403940818436015c0f681c3010616740ec84e70a76057412281bd085101ce001817a80b3016401280030c8204ea02cc64100b2000c8b98073010229c41848235235e066480f40818006190402c917300e63e9410b8001000601cc04380850101021e05b8fa2810b0a240a98fa4810302dc7d54073801244ca02fc5110349016632081c500220034001813b003a012c7b9825b205d010e2c28694807f02dc7578fa2807b000c89a403b800644c201ac003200a0af480e402da4520c3c13789da80471194118861d0fae020466c400f85ce14040b681bf01aa02cc3ee8113020500164519068800700140168023000a000c00781d1013500b60028003001e00b410e86670c820b14150402d83a20a82011c21d0ea2199c320837723c50016001800f000a08ec0e282a2800700140c38c890476000c01e8eaf22f1001601a80050c72087401688f3011e031a002c035005a18e410e80051d8e0bdc04c8035000a00b431c821d04e63b1c17b80871452010c115803a800b00b401a8639000a08741398639020a0212002c005006a023c31c8094800b00d40168639043a008c082932d11c60dfc514830b05c200fc0028013001e01640d3801d00960c240788bf91fea0c8c7b9403f806a18e410e828e804700fc0168035015618ec17d88f3011e017c10080231a4a0b7469c800f06f601cc07a814f045a02a2055c03f00be09cc0168d39006a02ac31c8084815718ec01a404386f60c9c16f4035806a3494185802d11e6023c1ae8213008602a67ae887f04c20ef40fa409984e60216996837f0f1e0a02024ca71209500d6021802d006a238c1394035808609cc016932d061600d400782f30402012410e82810c821dec0f0833b03f6037c1098751009e0d72024c02d265a0c2c01a804902b6483c60091d6809300b4996830b001e0bcc140877b03c2095c0fd4035806a09cc021c66723a900d6016804305e60bdc01a8643043a378c00e4035806a08746f18048806b4cb4185837f04020f14140877b067602ac142876b11d2338c01a88b3121a0852026c2a91ee5012611a9039181646fa021c03f239500b60168043023e01247ae82131a4a0c2c011800f01e20d72024c023001e03c417d81a305b9010e01681dd010a00b402182fb009a13dc0118d2505ba0c2c1e080991eba084c1a8804924ce088a024d035205603fc0478048813300b417d82dd06c6098404c804b1b8a0ed204cc02d05f6021402182dd1a4a0f041cf838504c20d8c011800503e20c0c81580991fea070c3e587f7017d0266011800b1ee622ac0da404d807e0acc04c8f5d0426013204cc03f05f60b741b18ddf02f9010e02181dd2035010e17d82dd06c605148cd402d813200b40078043246a2d446e2817314ca068484685930137234c0104099805a010c0428461233e00fc85e800f072e057c7b5931d068241c2045c593004100b601682b50cda01b61548190805b010c036800f01162d4401690bf023e28c4224844b21923e2c11880991896412a016c04300da022c5a8803f005a392c8dc8ee51dd246f402d8c2f251e06540b88173146214842ea855f0b26161c03587e110ee) (ReplayFast.packedGroup 6 0x9fa021c1cb009100e67ea80111f5d00ce047808480630c4c066402f800602d2009c013137a01fa008c0190a2200cc38d8ce9002200e4017805b006201248aa402f869a004467480330e36144400c802f0073000c00987cf0ae6017a017c19d002233a4019871b0a220dac01785450a7607f46b181570b0a16a4053828501c100be018803306d600bc01c8079010a0c647fa8f73042e018201cc03306d60044288818d052e010c070402f803201bc01781ad224d00c602d805c805f006407380791fcd004602d851111de01746748511085215cc0fe85e90b0a3404477805b0066006402385590022117401c85c300ce2b4436b8021011e00c417082ff07e20cd409181a7009a00bc1b68bac802333a40fe85e90a2210a42b98019008e1564019871b029202b409e839b1dc202d40248d010a22004414281fd0b0a06e4019404799d21444214844903fa161468080110a42016c0198019008e019c01c845d01da322402480e881db378c0dc404799d21444214857303fa17a4019871b0b52011c2e18a7881d31bec8a9409f8c9202d202fc05f0169011e019871b0a2200640fe8305008d016e04f851100b60be427680330e3603a436886f11a1d027e31f806d859a013202dc51109de1b5c13c82dc809b012405a40338a220064026803300b607f4276819d0bd2192418e855900ce027a02fc4d10c7e08842368e7f0c92141c0b486d080b700cc02682a70a221e4c94c811700da18fc09e4033806602d2026c5111bca030a019c019000600cc0128275027500ce019834d1f8900ce026805b00be00cc86991ef0112463202dc049042e144402d879321ae2e7c18890fc80b7016c86b403380320b3401940598092454a019c0590065003e02c800e81cb016409a40e180b203f206fc059076901e602c807881bb0164605407780b201da06dc0591461000602c800081b3016412f40d780b2078a06ac0590451033e02c81b0819b016408e40cb80b204ca060c05904b102f602c8154816f01640a8401d80b204cc0b6801d24b6092498d40b5816a02f48ab40b5816a18f48b140b580b200748ae80b7016902f605d8011017a458491a80c08193346c06140b58192458405a8f9c8193016403b8f9c818f01640b940b78632013c05b40c3811e01fa060d067009e04dc26e800522ce08dc8b240bd80fe02f4027927120cd02f602c831900323abc8ae40bb80b2101a05bca7120cd02d602c8271215502ce83380b1809e01fa055c05901f502a61e1838d0705028e022809a813b0b24042409b80b23ce2043c83d010e3e0204cc05902b5025602c87908127012c03f408b80b2057a028c08b029a0142045c08b039a038a048c0590555022e045906880930164024403b80b209a40cf803a811b016416680488117016416682390092419a043c44b20e50146028905b00060eda042c0591d5d0146028807e810708e4833808180060094071407f80b20072036c06d00b901f6077807100fd01b60fb823880b702248fe405980b2000c6e28025258d0166767864504390136001914e806b085c7e640058c721904026803500b601640c0800500da476c171807d1a96085c42e8391001a3eea036c06d00b5001602d80030c72451402d80590c8618e40128081000900d632291610c82474431c8085006901d60019133004a4652026c04d0c8218e403a8083004a47d402991f2810b00948fa80538cda0994029408380ea00d4026407580ea190431c91da80eb01d402686390102000c20640818cda477203ac04d02b6483c02483130ed63ac40a8404d810201d4320864522d63b3c02640818c86028a03ac64522c101ce0019151004a47ea036c00304e901ae001805b8c7219148b140598c861582029c66d00910136855839922ad0126029804900b60164058815f00d6013426c85b8809b01347c1406b850a3ce202dc053009200ec02d804d14e20d8202dc06d0075013610b871e809300ec0298059009a012468d82728093012400e8001042e3e92024c04900b6346c66884f3004a02c4532808b2119016e024801d016219d4000404d8076014c02c82a9009a406c154806b0c7a016a035c00d137a4c74321863d004a01ac1338065076a44941b791f880d705cc4248021205e1f5481a405b81623f6a026c04d042e05cc00088e880b302d401d405380a6000c0dd40538c8600ea024c011038900ee019800522f100ce019803b000a012405b809305d901260378f388077000c0029138806f013c83d4005806600dc002803b006e0aa401580c0807f085c2258ccd1a2a20742799229080900f610b844b216500ee0019131006f00cc01e8037007e057c4478093016e3abc0478001042601248258f8b01ba00ec625909d08923d04770404982be22c427b8e57146211240248c4b044e073a024c3d9210500fe05e815f1162007427b804b1bc6395c1f54037806600f40b6925b004a00fc8e990c7239a0efc1ab82691f7242040f782e103320b6c01b9028807f009403b8093007e016c0688eaf011e012402c863b1a36000c1008fc31f06014c200852f062e18e40c2404980923e2a02cc3ad14e242245ca828c807f01dc0b6925b004a080402c8269057a07bc04782850096378c01f82e100ce3dcc31d82dd05b60dcc3b383c106163c7c19d810d00c640ba02cd1e5033240b201fc2b10526)) (q (ReplayFast.packedGroup 6 0x1c012800480130124003c0b5000e002400d400783ce00160068013001a003c008800b0c7e0024002864b0006001c0588087212200240018cfd01b6223c84084f71efe02bc32490508017003c3258009001e0034008863f255e001c001800b1f8e40dc07291f080170044006800f000e4abc31f86490006022c00584f7078e3c12005c0db012a112c7e540078016028c0034011801e18fc8cc400f805e00360dd80090009000e004800d003602d40048003001a006c89c8fb3009a085c06c90be801b043c957803700fd000e8d9800f000618fc0594003801e012400180e3001a005406381eb0021005603a804320dd00460589048801f18fc026863f016a29c40019023227200940e491bc801b005c31f800f001a086c026802f004244e40758bf6801f008c071863f016a41ec1ab91b4801b0b64811400980aa003c0068009009200cc00880b1003a016a008c011001202c484440118162004402a800f002a0034019826900120204028907920be024c01f8fdf1a363e1a00ac00f00120154040800d00320054019907e802b01540068357001f0024027400d803e01ac004c00f0032024c811802901260054013826900aa0094024800d001e025c0048019005a00cc810803f00763df403182c6806709a4024836b02de02e41808001109200c610180c0805b024c00a802704d201540128049001e00b46a782b102dd00b60bb90428053024c02a8027004a012400a8003001e0044148870501a5009e0498055002a000c0078019200e0c040c68690802b0154001800f0032005480580dd2279005602a800f009200a41338027005a0b9400a4029801e40b2013c02900aa01240068025001e002400c8027006246ac7e891c300ce018c010403183920122016c049004a40f40e491fe805301540468011072a003c00183af23c200560248025069206cc038400fa55e007c05a80290072006400a86b90092003c0db80312375003e00780150d7249c401c8049001a0214004808f00fa468489a83130155003e00a8a71009202640068085001e023c0168f8a802b49c4029803302220214004808f002a467a019ca710052014c01c801f001200640198059007a0054010801906d202dc8dd403da18645048e380891f6d00ce01c8a71001200f400a8032807b01240258025013202ac01e83131fa9015600f80b480a7003402440398c820022014c06d003f1914004c0090052007c0248039016900a6004863f005100e631f80088053006401491c122be000c0248069004a076a014c019005202d40248131237500a631d8009801200648d94009801208e407980532331002605a80390006023402480090052009406580c703420a7a01cc039016a475c02980490052015402b807b20e5015e01291a680ab0044844804300e5014e0298055059a015c02e88d30185015e8ea8057001209a402a80b50052033c841405780a6000c957916f02f2419a02ac049016a024c0eb807701a1014e049902a809f031c0d0908480970264071800d010a06340478a71005a3e62020c0c701364aa425a824f043d00a600f80290006002401291db00a64772014c01f0096027c0018009004a00a4006879309e6152c02782b700a900a600686490a960b34092931d00ae070c621832b00820cbc01480bf01520a6c1fe930680ab006414480d5221a3ffc06d8a710215013e006801124e214240278093004a0b341c380cb2075013e10d80a08097027c0018009004a007c02582e3028647e2025d0d5003f007c02a8003001202140638001071e4aa442481e9009e18ec025404f8512300416780c0809700948f3805323d100e60178008803f18fc05a805f0096002400f801124e200e41b580cb0562021201cc0250569007e0258009004a468c025804f001218ec1b580cb00563eac00f803880bf013c02580090c7e0154058805f1f020ec4030800102a5017e01282cd0022422441c801d0056050c7c740558c7e02d2027c63f016a0154006804b001218fc1668025009e0ec402f851d0c764a7c185831320ee05d48d6405f80aa013c68d809c80ab29c402783090109013e0489298809718fc017400d809e192402a800d009e0b3402e804b00ca18fc18a92af00be02e4849405f809e019400680550c7e08ca02ac00d009e017c166805d0096019418a852f255e00640418381004201546f285a31ade15c42ac85f5014a05fa032c2cd009e017402592af0162422a025c06f00960192037c08500bd0196815863f009d017e02f807f003201bc957803680bf050402782cd03ce0172027c0b500be0036006804f1f22019401780b500564382032c065059a017495780931fe901ae07180030165013e00c90ea808f000403f400d803243ac00690f3009e0044166806b00ba011c1ef814321f1013e006804f00d643ca027c2cd00ba02d405380e30102013c874804320a9029e53880c707161a42006c019001a43aa032c0b120ad0036006817920ad013e04d804f071e0b8c822400d8d020b3453880a70016003402e800900ca0b8c112824b1fe5019684d80651fc1029e538931d018a3fd40108369040a0b8406f826104ce00240018bfd017501c61b5903e802b004498e807100c6005202cc01900b102961b180bc80cf38bc06b406180060a6202fc0a50091016e0409052806b009401a4047805e) (q (ReplayFast.packedGroup 2 0x24003800500060dac019807900fe001c002824d1eed000e00582b48003003c0018009000a001c05880c700fe0004015884900220dac0a1800d017100460058009000a3e1c9388f8f03d63ec2007c07f001e001400380010c7a00d2007c009000a001c03f836b018e00040a180b9109200360f480308017) (ReplayFast.packedGroup 1 0x40648004800300040014005800a001c0238009000a001c04980c71092217c03f800b00820e3c00682d48017011494c901a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35455 : (runProg 6 (evenMask 217) (s35455,get4 s35455 0) p35455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h52 h57 h67 h73 h74 h85 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s35455 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3447,(R Z6941 u118 118),(R u1 Z14 1)⟩,⟨Z936,Z4733,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5254,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z289,Z3637,(R (R Z7145 u37 37) u101 101),Z289⟩,⟨(R Z1147 u118 118),Z4863,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1968,Z5468,Z1968,Z1968⟩,⟨Z2787,Z6385,Z2787,Z2787⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3848,(R Z7406 u118 118),(R (R Z481 u2 2) u9 9)⟩,⟨Z1355,Z4996,Z1355,Z1355⟩,⟨Z2156,Z5724,Z2156,Z2156⟩,⟨Z3052,Z6592,Z3052,Z3052⟩⟩,⟨⟨Z671,Z4151,Z7704,Z671⟩,⟨(R Z1513 u85 85),Z5128,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2286 112),Z6038,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3261,Z6738,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3493,Z7000,(R (R Z162 u2 2) u3 3)⟩,⟨Z1017,Z4751,Z1017,Z1017⟩,⟨Z1749,Z5284,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z6252,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z314,Z3679,(R Z7202 u74 74),Z314⟩,⟨Z1199,Z4910,Z1199,Z1199⟩,⟨Z2021,Z5524,Z2021,Z2021⟩,⟨Z2833,(R Z6428 u52 52),Z2833,Z2833⟩⟩,⟨⟨Z557,Z3868,(R (R Z7466 u37 37) u101 101),Z557⟩,⟨Z1394,Z5020,Z1394,Z1394⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨Z3109,(R (R Z6617 u37 37) u101 101),Z3109,Z3109⟩⟩,⟨⟨(R Z720 u74 74),Z4247,(R (R Z7746 u37 37) u101 101),(R Z720 u74 74)⟩,⟨(R u96 Z1548 96),Z5164,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z6081 u118 118),Z2334,Z2334⟩,⟨Z3322,(R (R Z6831 u37 37) u101 101),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3519,Z7031,(R Z191 u67 67)⟩,⟨Z1041,Z4775,Z1041,Z1041⟩,⟨(R u115 Z1797 115),Z5342,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6293,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3733,(R Z7261 u74 74),(R Z348 u67 67)⟩,⟨(R u96 Z1241 96),Z4930,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z5564,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,(R (R Z6504 u37 37) u101 101),Z2965,Z2965⟩⟩,⟨⟨Z600,Z3885,Z7536,Z600⟩,⟨(R u32 Z1419 32),Z5062,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z5872,Z2226,Z2226⟩,⟨(R Z3154 u121 121),Z6648,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z749,Z4419,(R Z7787 u118 118),Z749⟩,⟨(R u96 Z1599 96),Z5203,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6126,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3372,(R (R Z6860 u37 37) u101 101),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z263,Z3564,Z7085,Z263⟩,⟨Z1095,Z4812,Z1095,Z1095⟩,⟨Z1858,Z5434,Z1858,Z1858⟩,⟨(R Z2680 u114 114),Z6348,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z383,Z3774,(R (R Z7312 u37 37) u101 101),Z383⟩,⟨Z1307,Z4961,Z1307,Z1307⟩,⟨(R (R Z2107 u9 9) u57 57),Z5658,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3009,Z6560,Z3009,Z3009⟩⟩,⟨⟨(R Z643 u9 9),Z4063,(R (R Z7605 u37 37) u101 101),(R Z643 u9 9)⟩,⟨(R u96 Z1458 96),Z5092,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z5990,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3205 u118 118),Z6692,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4583,(R (R (R Z7809 u37 37) u101 101) u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1633 32),Z5226,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),Z6158,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,(R Z6901 u74 74),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3455,(R (R Z6951 u37 37) u101 101),(R u65 Z62 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4737,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5259,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),(R (R Z6212 u52 52) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z293,Z3644,(R (R Z7149 u37 37) u101 101),Z293⟩,⟨(R u21 Z1161 21),Z4868,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5480,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2797,Z6397,Z2797,Z2797⟩⟩,⟨⟨Z518,Z3855,(R (R Z7436 u37 37) u101 101),Z518⟩,⟨(R Z1359 u74 74),Z5002,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨(R Z3078 u52 52),(R (R Z6601 u37 37) u101 101),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z679,Z4171,(R (R Z7708 u37 37) u101 101),Z679⟩,⟨(R Z1518 u85 85),Z5139,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2302,Z6048,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6754 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3500,(R (R Z7009 u37 37) u101 101),Z178⟩,⟨Z1025,Z4757,Z1025,Z1025⟩,⟨(R (R Z1759 u97 97) u114 114),Z5298,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R (R Z6262 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3686,(R (R Z7210 u74 74) u118 118),(R Z323 u3 3)⟩,⟨(R u32 Z1209 32),Z4915,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u101 101),Z5533,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2865 u52 52),Z6436,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z563 u67 67),Z3872,(R (R Z7493 u37 37) u101 101),(R Z563 u67 67)⟩,⟨Z1400,Z5042,Z1400,Z1400⟩,⟨Z2203,Z5816,Z2203,Z2203⟩,⟨Z3119,(R (R Z6624 u37 37) u101 101),Z3119,Z3119⟩⟩,⟨⟨Z735,Z4319,(R Z7759 u118 118),Z735⟩,⟨(R u96 Z1558 96),Z5183,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u101 101),Z6086,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3326,(R Z6843 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3525,(R Z7044 u74 74),(R u1 Z199 1)⟩,⟨(R u21 Z1050 21),Z4780,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1818,Z5375,Z1818,Z1818⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6306,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z353,Z3758,(R (R (R (R Z7266 u37 37) u52 52) u74 74) u101 101),Z353⟩,⟨(R u96 Z1247 96),Z4934,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z5576,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z6524,Z2984,Z2984⟩⟩,⟨⟨Z616,Z3983,(R (R Z7542 u37 37) u101 101),Z616⟩,⟨(R u32 Z1430 32),Z5067,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,(R Z5930 u52 52),Z2230,Z2230⟩,⟨Z3158,(R Z6660 u52 52),Z3158,Z3158⟩⟩,⟨⟨Z768,Z4439,Z7796,Z768⟩,⟨(R u96 Z1603 96),Z5212,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6133,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,(R (R Z6869 u52 52) u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3589,(R (R Z7120 u37 37) u101 101),(R Z272 u2 2)⟩,⟨(R u21 Z1102 21),Z4818,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1865,Z5438,Z1865,Z1865⟩,⟨(R u49 Z2692 49),Z6362,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z391,Z3823,Z7361,Z391⟩,⟨Z1323,Z4965,Z1323,Z1323⟩,⟨(R (R Z2130 u97 97) u121 121),Z5683,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6571 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z648,Z4083,(R (R Z7609 u37 37) u101 101),Z648⟩,⟨(R u21 Z1483 21),Z5097,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2255 48),(R (R Z5999 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u118 118),Z6704,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z894,Z4635,(R (R Z7814 u37 37) u101 101),Z894⟩,⟨(R u32 Z1638 32),Z5230,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R Z6172 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3425,(R (R (R Z6909 u37 37) u74 74) u101 101),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3462,Z6982,(R u65 Z68 65)⟩,⟨(R (R Z983 u67 67) u81 81),Z4742,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5263,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2467 48),(R Z6226 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z297,Z3651,(R Z7159 u52 52),Z297⟩,⟨Z1173,Z4889,Z1173,Z1173⟩,⟨Z1995,Z5494,Z1995,Z1995⟩,⟨(R u115 Z2818 115),Z6410,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3859,(R (R Z7453 u37 37) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨Z1374,Z5006,Z1374,Z1374⟩,⟨Z2170,Z5745,Z2170,Z2170⟩,⟨Z3092,(R (R (R Z6606 u37 37) u52 52) u101 101),Z3092,Z3092⟩⟩,⟨⟨Z694,Z4187,(R Z7724 u118 118),Z694⟩,⟨(R u32 Z1523 32),Z5144,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,Z6062,Z2311,Z2311⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6771 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z182,Z3506,(R (R Z7013 u37 37) u101 101),Z182⟩,⟨Z1031,Z4763,Z1031,Z1031⟩,⟨(R (R Z1763 u97 97) u114 114),Z5304,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2485 112),(R Z6272 u52 52),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z330,Z3704,(R Z7238 u74 74),Z330⟩,⟨(R u32 Z1218 32),Z4921,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2029 u101 101),Z5540,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2888 u118 118),Z6446,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z568,Z3877,(R (R Z7514 u37 37) u101 101),Z568⟩,⟨Z1406,Z5046,Z1406,Z1406⟩,⟨Z2211,Z5849,Z2211,Z2211⟩,⟨(R Z3126 u57 57),(R (R Z6628 u37 37) u101 101),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z739,Z4355,(R (R Z7769 u37 37) u101 101),Z739⟩,⟨(R u32 Z1573 32),Z5189,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R Z6104 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z6847,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3536,(R Z7051 u74 74),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1057 21),Z4800,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1844 u52 52),Z5418,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u115 Z2660 115),(R (R Z6317 u37 37) u101 101),(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z366,Z3762,(R (R (R Z7270 u37 37) u74 74) u101 101),Z366⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4942,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5585,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6536,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z621,Z4003,(R Z7554 u52 52),Z621⟩,⟨(R u96 Z1444 96),Z5071,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨Z3176,(R Z6670 u52 52),Z3176,Z3176⟩⟩,⟨⟨Z774,Z4467,(R (R Z7801 u37 37) u101 101),Z774⟩,⟨(R u96 Z1607 96),Z5216,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R (R Z6140 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,(R Z6877 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z281,Z3615,(R (R Z7129 u37 37) u101 101),Z281⟩,⟨Z1121,Z4839,Z1121,Z1121⟩,⟨Z1924,Z5442,Z1924,Z1924⟩,⟨Z2742,(R (R Z6370 u37 37) u101 101),Z2742,Z2742⟩⟩,⟨⟨Z403,Z3828,(R (R (R Z7372 u37 37) u101 101) u118 118),Z403⟩,⟨Z1333,Z4971,Z1333,Z1333⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5694,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3033 115),(R Z6578 u52 52),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z659,Z4111,(R Z7622 u52 52),Z659⟩,⟨Z1489,Z5106,Z1489,Z1489⟩,⟨(R u112 Z2269 112),Z6016,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3233,Z6712,Z3233,Z3233⟩⟩,⟨⟨Z920,Z4667,(R (R Z7818 u52 52) u118 118),Z920⟩,⟨(R u96 Z1643 96),Z5237,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R Z6178 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,(R Z6916 u74 74),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3467,Z6991,Z158⟩,⟨Z1001,Z4746,Z1001,Z1001⟩,⟨Z1723,Z5267,Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z6240,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z302,Z3660,Z7167,Z302⟩,⟨(R Z1195 u85 85),Z4905,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2001 u37 37),Z5506,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2823,(R (R Z6418 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3863,(R (R (R Z7462 u37 37) u52 52) u101 101),(R (R Z538 u3 3) u9 9)⟩,⟨Z1381,Z5015,Z1381,Z1381⟩,⟨(R Z2184 u74 74),Z5760,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3104,(R (R (R Z6612 u37 37) u101 101) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z706,Z4219,(R (R (R Z7742 u37 37) u52 52) u101 101),Z706⟩,⟨(R u32 Z1534 32),Z5148,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2319 u37 37),Z6066,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3318,(R (R Z6798 u37 37) u101 101),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z187,Z3512,(R Z7023 u52 52),Z187⟩,⟨Z1037,Z4770,Z1037,Z1037⟩,⟨(R (R Z1788 u3 3) u51 51),Z5312,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6282,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z340,Z3715,(R (R Z7243 u74 74) u118 118),Z340⟩,⟨(R u96 Z1232 96),Z4926,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z5560,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2946,Z6498,Z2946,Z2946⟩⟩,⟨⟨Z588,Z3881,(R (R Z7531 u37 37) u101 101),Z588⟩,⟨Z1410,Z5058,Z1410,Z1410⟩,⟨Z2218,Z5865,Z2218,Z2218⟩,⟨Z3141,(R Z6636 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z745,Z4391,(R (R Z7773 u37 37) u101 101),Z745⟩,⟨(R u32 Z1578 32),Z5197,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),Z6114,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,(R (R Z6856 u37 37) u101 101),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3555,(R (R Z7074 u37 37) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4807,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1848,Z5429,Z1848,Z1848⟩,⟨Z2671,Z6322,Z2671,Z2671⟩⟩,⟨⟨Z378,Z3767,(R (R Z7284 u74 74) u118 118),Z378⟩,⟨(R (R Z1302 u81 81) u121 121),Z4957,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),Z5624,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2998 u114 114),(R Z6548 u52 52),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z628,Z4043,(R Z7591 u52 52),Z628⟩,⟨(R u96 Z1451 96),Z5078,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R Z5964 u74 74),Z2240,Z2240⟩,⟨Z3190,(R Z6680 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4507,(R (R (R Z7805 u37 37) u52 52) u101 101),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5222,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R Z6149 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,(R (R Z6893 u37 37) u101 101),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z285,Z3619,Z7136,Z285⟩,⟨(R (R Z1143 u85 85) u118 118),Z4854,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1946 u37 37),Z5460,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2749,(R Z6378 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z472,Z3832,(R (R Z7376 u37 37) u101 101),Z472⟩,⟨Z1340,Z4981,Z1340,Z1340⟩,⟨Z2146,Z5706,Z2146,Z2146⟩,⟨(R u115 Z3043 115),(R Z6584 u118 118),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R Z666 u73 73),Z4127,(R (R Z7697 u37 37) u101 101),(R Z666 u73 73)⟩,⟨Z1504,Z5116,Z1504,Z1504⟩,⟨(R u112 Z2279 112),Z6029,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3248,Z6727,Z3248,Z3248⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4715,(R Z7839 u52 52),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5247,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R Z6193 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,Z6932,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3451,Z6945,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z941,Z4734,Z941,Z941⟩,⟨(R u96 Z1652 96),Z5255,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2459 48),(R Z6205 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z290,Z3639,(R (R (R Z7146 u37 37) u52 52) u101 101),Z290⟩,⟨Z1148,Z4865,Z1148,Z1148⟩,⟨(R (R Z1971 u101 101) u118 118),Z5469,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2789,Z6386,Z2789,Z2789⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3849,(R (R Z7415 u37 37) u101 101),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1356 u74 74),Z4998,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2157,Z5727,Z2157,Z2157⟩,⟨(R Z3073 u52 52),Z6596,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z676,Z4155,(R (R Z7705 u37 37) u101 101),Z676⟩,⟨(R Z1514 u85 85),Z5133,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2287 112),Z6042,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3262,(R (R Z6740 u37 37) u101 101),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3495,(R (R Z7001 u37 37) u101 101),(R (R Z163 u2 2) u3 3)⟩,⟨Z1018,Z4753,Z1018,Z1018⟩,⟨Z1751,Z5286,Z1751,Z1751⟩,⟨(R u112 Z2478 112),Z6254,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z320,Z3680,(R Z7206 u74 74),Z320⟩,⟨(R Z1200 u85 85),Z4911,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2022,Z5526,Z2022,Z2022⟩,⟨(R Z2837 u117 117),(R Z6429 u118 118),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3869,(R (R Z7467 u37 37) u101 101),(R (R Z559 u67 67) u73 73)⟩,⟨Z1395,Z5028,Z1395,Z1395⟩,⟨Z2191,Z5810,Z2191,Z2191⟩,⟨Z3113,(R (R Z6618 u37 37) u101 101),Z3113,Z3113⟩⟩,⟨⟨Z721,Z4279,(R (R Z7747 u37 37) u101 101),Z721⟩,⟨(R u96 Z1549 96),Z5167,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,(R Z6082 u118 118),Z2340,Z2340⟩,⟨Z3323,Z6839,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3521,Z7035,(R Z192 u67 67)⟩,⟨(R u21 Z1044 21),Z4777,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u115 Z1799 115),Z5362,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 (R u113 Z2613 113) 115),Z6294,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3735,(R Z7262 u74 74),(R Z349 u67 67)⟩,⟨(R u96 Z1242 96),Z4931,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z5565,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6512 u52 52),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z3886,(R (R Z7539 u37 37) u101 101),(R Z612 u74 74)⟩,⟨(R u32 Z1420 32),Z5063,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,Z5874,Z2227,Z2227⟩,⟨(R Z3155 u117 117),Z6649,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z761,Z4423,(R Z7790 u118 118),Z761⟩,⟨(R u96 Z1600 96),Z5208,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6129,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3375,(R (R Z6861 u37 37) u101 101),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z267,Z3566,(R (R Z7087 u37 37) u101 101),Z267⟩,⟨(R u21 Z1098 21),Z4814,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1859,Z5435,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z385,Z3813,(R (R Z7324 u37 37) u101 101),Z385⟩,⟨Z1315,Z4962,Z1315,Z1315⟩,⟨(R (R Z2108 u9 9) u57 57),Z5671,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3018,Z6566,Z3018,Z3018⟩⟩,⟨⟨(R Z644 u9 9),Z4067,(R (R (R Z7606 u37 37) u52 52) u101 101),(R Z644 u9 9)⟩,⟨Z1466,Z5093,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z5996,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3206 u118 118),Z6694,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4607,(R (R (R Z7810 u37 37) u101 101) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1634 32),Z5227,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2409 48),Z6160,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,(R Z6903 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3456,(R Z6954 u118 118),(R u65 Z64 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4738,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5260,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2464 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z294,Z3645,(R (R Z7150 u37 37) u101 101),Z294⟩,⟨(R u21 Z1164 21),Z4870,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1975 u101 101) u118 118),Z5483,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2807,Z6406,Z2807,Z2807⟩⟩,⟨⟨Z519,Z3856,(R (R Z7445 u37 37) u101 101),Z519⟩,⟨Z1360,Z5003,Z1360,Z1360⟩,⟨Z2165,Z5738,Z2165,Z2165⟩,⟨Z3080,(R (R Z6602 u37 37) u101 101),Z3080,Z3080⟩⟩,⟨⟨Z680,Z4175,(R (R Z7709 u37 37) u101 101),Z680⟩,⟨Z1519,Z5140,Z1519,Z1519⟩,⟨Z2305,Z6050,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3501,(R (R (R Z7010 u37 37) u52 52) u101 101),Z179⟩,⟨Z1027,Z4758,Z1027,Z1027⟩,⟨(R Z1760 u97 97),Z5299,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2482 112),Z6265,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3697,(R (R (R Z7219 u37 37) u74 74) u101 101),(R Z326 u3 3)⟩,⟨(R u32 Z1210 32),Z4916,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2026 u101 101),Z5534,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2866 u52 52),Z6438,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3873,Z7498,(R (R Z564 u67 67) u73 73)⟩,⟨Z1401,Z5043,Z1401,Z1401⟩,⟨Z2204,Z5824,Z2204,Z2204⟩,⟨Z3120,(R (R Z6625 u37 37) u101 101),Z3120,Z3120⟩⟩,⟨⟨Z736,Z4323,(R Z7762 u118 118),Z736⟩,⟨(R u96 Z1559 96),Z5184,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨Z3327,Z6844,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3527,(R (R (R Z7045 u37 37) u74 74) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1051 21),Z4782,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1822,Z5389,Z1822,Z1822⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6310,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z354,Z3759,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z354⟩,⟨Z1250,Z4935,Z1250,Z1250⟩,⟨(R u112 Z2061 112),Z5580,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,Z6526,Z2985,Z2985⟩⟩,⟨⟨(R Z617 u74 74),Z3991,(R (R Z7543 u37 37) u101 101),(R Z617 u74 74)⟩,⟨(R u32 Z1431 32),Z5068,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,(R Z5934 u118 118),Z2231,Z2231⟩,⟨Z3163,(R Z6664 u52 52),Z3163,Z3163⟩⟩,⟨⟨Z771,Z4455,(R (R (R Z7797 u37 37) u52 52) u101 101),Z771⟩,⟨(R u96 Z1604 96),Z5213,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),(R (R Z6137 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3385,(R Z6872 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z275,Z3596,(R Z7122 u52 52),Z275⟩,⟨(R u21 Z1103 21),Z4822,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1866,Z5439,Z1866,Z1866⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6365,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨Z392,Z3825,(R (R Z7362 u37 37) u101 101),Z392⟩,⟨Z1326,Z4968,Z1326,Z1326⟩,⟨(R (R Z2131 u73 73) u97 97),Z5686,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u115 Z3030 115),(R (R Z6572 u37 37) u101 101),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z652,Z4091,(R (R Z7610 u37 37) u101 101),Z652⟩,⟨(R u21 Z1484 21),Z5101,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2259 48),(R Z6006 u52 52),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,Z6706,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4643,(R (R Z7815 u37 37) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5231,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2429 112),(R Z6174 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,(R (R Z6911 u52 52) u74 74),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3463,Z6983,(R u65 Z71 65)⟩,⟨Z989,Z4743,Z989,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5264,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2469 48),Z6236,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z298,Z3654,(R Z7162 u52 52),Z298⟩,⟨Z1180,Z4900,Z1180,Z1180⟩,⟨Z1996,Z5499,Z1996,Z1996⟩,⟨(R u115 Z2819 115),Z6413,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3860,(R Z7455 u52 52),(R (R Z534 u3 3) u9 9)⟩,⟨Z1375,Z5007,Z1375,Z1375⟩,⟨Z2176,Z5746,Z2176,Z2176⟩,⟨Z3099,(R (R (R Z6607 u37 37) u52 52) u101 101),Z3099,Z3099⟩⟩,⟨⟨Z695,Z4195,(R (R Z7733 u37 37) u101 101),Z695⟩,⟨(R u32 Z1531 32),Z5145,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z6063,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6785 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3508,(R (R Z7014 u37 37) u101 101),Z184⟩,⟨Z1034,Z4767,Z1034,Z1034⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R Z6274 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z334,Z3706,(R Z7239 u74 74),Z334⟩,⟨(R u32 Z1219 32),Z4922,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,Z5541,Z2030,Z2030⟩,⟨(R Z2890 u118 118),Z6448,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z569,Z3878,Z7522,Z569⟩,⟨Z1407,Z5053,Z1407,Z1407⟩,⟨Z2212,Z5852,Z2212,Z2212⟩,⟨(R Z3130 u57 57),(R Z6629 u52 52),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z740,Z4363,(R (R (R Z7770 u37 37) u52 52) u101 101),Z740⟩,⟨(R u32 Z1574 32),Z5192,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),Z6105,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R (R Z6848 u37 37) u101 101),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3540,(R Z7052 u74 74),(R u65 Z221 65)⟩,⟨(R u21 Z1058 21),Z4802,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1845,Z5422,Z1845,Z1845⟩,⟨(R u115 Z2661 115),(R (R Z6318 u37 37) u101 101),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z372,Z3763,(R (R (R Z7271 u37 37) u74 74) u101 101),Z372⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4952,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5586,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6538 u37 37) u101 101),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z622,Z4011,Z7579,Z622⟩,⟨(R u96 Z1445 96),Z5072,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,Z5960,Z2236,Z2236⟩,⟨Z3181,(R Z6672 u52 52),Z3181,Z3181⟩⟩,⟨⟨Z775,Z4483,(R (R Z7802 u37 37) u101 101),Z775⟩,⟨(R u96 Z1608 96),Z5217,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z6142,Z2401,Z2401⟩,⟨Z3393,Z6878,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z282,Z3616,(R Z7131 u52 52),Z282⟩,⟨Z1133,Z4843,Z1133,Z1133⟩,⟨Z1936,Z5453,Z1936,Z1936⟩,⟨Z2743,(R (R Z6372 u37 37) u101 101),Z2743,Z2743⟩⟩,⟨⟨Z404,Z3829,(R (R Z7373 u37 37) u101 101),Z404⟩,⟨Z1335,Z4972,Z1335,Z1335⟩,⟨Z2136,Z5697,Z2136,Z2136⟩,⟨(R u115 Z3034 115),(R Z6580 u52 52),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z660,Z4115,(R (R Z7689 u37 37) u101 101),Z660⟩,⟨Z1498,Z5107,Z1498,Z1498⟩,⟨(R u112 Z2273 112),Z6020,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R (R Z6723 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z923,Z4671,(R Z7821 u52 52),Z923⟩,⟨(R u96 Z1644 96),Z5239,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z6180 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,Z6922,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3488,(R (R Z6993 u37 37) u101 101),Z159⟩,⟨Z1010,Z4747,Z1010,Z1010⟩,⟨(R (R Z1735 u2 2) u50 50),Z5272,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),Z6242,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3672,(R Z7175 u74 74),Z308⟩,⟨(R Z1196 u85 85),Z4906,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2002,Z5508,Z2002,Z2002⟩,⟨(R u115 Z2830 115),(R (R Z6420 u37 37) u101 101),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z544,Z3864,(R (R (R Z7463 u37 37) u101 101) u118 118),Z544⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨(R Z2185 u74 74),Z5785,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3105,(R (R Z6613 u37 37) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z707,Z4223,(R (R (R Z7743 u37 37) u101 101) u118 118),Z707⟩,⟨(R u32 Z1535 32),Z5152,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R (R Z6070 u37 37) u101 101),Z2327,Z2327⟩,⟨Z3319,(R Z6800 u52 52),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3514,(R Z7024 u52 52),(R Z188 u67 67)⟩,⟨Z1038,Z4771,Z1038,Z1038⟩,⟨(R (R Z1789 u3 3) u51 51),Z5314,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6284,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨Z341,Z3716,(R Z7247 u74 74),Z341⟩,⟨(R u96 Z1235 96),Z4927,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z5561,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,(R (R Z6501 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨Z590,Z3882,Z7532,Z590⟩,⟨Z1411,Z5059,Z1411,Z1411⟩,⟨Z2219,Z5868,Z2219,Z2219⟩,⟨Z3147,Z6640,Z3147,Z3147⟩⟩,⟨⟨Z746,Z4399,(R (R Z7774 u37 37) u101 101),Z746⟩,⟨(R u32 Z1579 32),Z5198,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),Z6116,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,(R (R (R Z6857 u37 37) u52 52) u101 101),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z247,Z3559,(R Z7076 u52 52),Z247⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4808,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1854,Z5431,Z1854,Z1854⟩,⟨Z2672,(R Z6328 u52 52),Z2672,Z2672⟩⟩,⟨⟨Z379,Z3769,(R Z7291 u74 74),Z379⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z4958,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2076 112),Z5638,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R Z6550 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z634,Z4051,Z7593,Z634⟩,⟨(R u96 Z1452 96),Z5083,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨Z3191,(R Z6684 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4511,(R (R (R Z7806 u37 37) u52 52) u101 101),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5223,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R Z6152 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R Z6895 u52 52),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z286,Z3620,(R (R Z7137 u37 37) u101 101),Z286⟩,⟨(R (R Z1144 u85 85) u118 118),Z4859,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1948 u37 37),Z5462,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2750,(R Z6380 u52 52),Z2750,Z2750⟩⟩,⟨⟨Z475,Z3842,(R (R Z7383 u52 52) u118 118),Z475⟩,⟨Z1342,Z4985,Z1342,Z1342⟩,⟨Z2151,Z5707,Z2151,Z2151⟩,⟨Z3044,Z6585,Z3044,Z3044⟩⟩,⟨⟨(R Z667 u73 73),Z4131,(R Z7699 u52 52),(R Z667 u73 73)⟩,⟨Z1505,Z5117,Z1505,Z1505⟩,⟨(R u112 Z2280 112),Z6030,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3252,Z6728,Z3252,Z3252⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4719,(R Z7841 u52 52),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5250,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R Z6194 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3443,Z6935,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z6949,(R u65 Z20 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4735,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5257,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2460 48),(R Z6208 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z291,Z3641,(R (R (R Z7147 u37 37) u101 101) u118 118),Z291⟩,⟨(R u21 Z1159 21),Z4866,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1972 u101 101),Z5470,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2795,Z6392,Z2795,Z2795⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3852,Z7434,(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1357 u74 74),Z4999,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2158,Z5730,Z2158,Z2158⟩,⟨Z3075,Z6598,Z3075,Z3075⟩⟩,⟨⟨Z677,Z4159,(R (R (R Z7706 u37 37) u52 52) u101 101),Z677⟩,⟨(R Z1516 u85 85),Z5137,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2295,Z6045,Z2295,Z2295⟩,⟨Z3264,(R Z6742 u52 52),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3496,(R Z7004 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨Z1021,Z4754,Z1021,Z1021⟩,⟨Z1753,Z5287,Z1753,Z1753⟩,⟨(R u112 Z2479 112),Z6257,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3683,(R (R (R Z7207 u37 37) u74 74) u101 101),(R Z321 u3 3)⟩,⟨(R u32 Z1203 32),Z4912,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2023,Z5529,Z2023,Z2023⟩,⟨(R Z2862 u52 52),(R Z6432 u118 118),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3870,(R Z7475 u52 52),(R (R Z560 u67 67) u73 73)⟩,⟨Z1398,Z5030,Z1398,Z1398⟩,⟨Z2192,Z5813,Z2192,Z2192⟩,⟨Z3114,(R (R Z6620 u37 37) u101 101),Z3114,Z3114⟩⟩,⟨⟨(R Z723 u74 74),Z4299,(R (R Z7754 u52 52) u118 118),(R Z723 u74 74)⟩,⟨(R u96 Z1556 96),Z5173,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u101 101),(R Z6084 u118 118),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3324,(R (R Z6840 u37 37) u101 101),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z194,Z3522,(R Z7037 u74 74),Z194⟩,⟨(R u21 Z1045 21),Z4778,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u115 Z1808 115),Z5363,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6298,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R Z351 u67 67),Z3739,(R Z7264 u74 74),(R Z351 u67 67)⟩,⟨(R u96 Z1244 96),Z4932,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z5573,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6516 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z3975,(R (R (R Z7540 u37 37) u52 52) u101 101),(R Z613 u74 74)⟩,⟨(R u32 Z1425 32),Z5064,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,Z5883,Z2228,Z2228⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z6656 u52 52) u118 118),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z763,Z4431,Z7793,Z763⟩,⟨(R u96 Z1601 96),Z5209,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6130,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3378,(R (R Z6862 u37 37) u101 101),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3572,Z7097,(R Z268 u2 2)⟩,⟨(R u21 Z1100 21),Z4816,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1860,Z5436,Z1860,Z1860⟩,⟨(R u49 Z2686 49),Z6357,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z386,Z3820,(R (R Z7345 u37 37) u101 101),Z386⟩,⟨Z1316,Z4963,Z1316,Z1316⟩,⟨(R (R Z2109 u9 9) u57 57),Z5679,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6569 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z646,Z4071,(R (R (R Z7607 u37 37) u101 101) u118 118),Z646⟩,⟨(R u21 Z1474 21),Z5094,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2253 48),(R (R Z5997 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3207,Z6696,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4615,(R (R (R Z7811 u37 37) u101 101) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1636 32),Z5228,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),Z6168,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3420,(R Z6907 u74 74),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3458,Z6956,(R u65 Z65 65)⟩,⟨Z967,Z4740,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5261,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),(R Z6221 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z295,Z3647,(R (R Z7151 u37 37) u101 101),Z295⟩,⟨Z1167,Z4875,Z1167,Z1167⟩,⟨(R Z1976 u118 118),Z5491,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2810 u51 51),Z6408,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z522,Z3857,(R Z7447 u52 52),Z522⟩,⟨Z1362,Z5004,Z1362,Z1362⟩,⟨Z2167,Z5743,Z2167,Z2167⟩,⟨Z3081,(R (R Z6603 u37 37) u101 101),Z3081,Z3081⟩⟩,⟨⟨Z689,Z4179,(R (R Z7711 u37 37) u101 101),Z689⟩,⟨(R u32 Z1520 32),Z5142,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2307,Z6058,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6758 u52 52) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z180,Z3503,(R (R (R Z7011 u37 37) u101 101) u118 118),Z180⟩,⟨Z1028,Z4760,Z1028,Z1028⟩,⟨(R (R Z1761 u97 97) u114 114),Z5302,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2483 112),(R Z6269 u52 52),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z328,Z3699,(R (R Z7221 u52 52) u74 74),Z328⟩,⟨(R u32 Z1215 32),Z4917,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2027 u101 101),Z5536,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2885,Z6440,Z2885,Z2885⟩⟩,⟨⟨Z565,Z3874,Z7512,Z565⟩,⟨Z1402,Z5044,Z1402,Z1402⟩,⟨Z2205,Z5827,Z2205,Z2205⟩,⟨Z3121,(R (R Z6626 u37 37) u101 101),Z3121,Z3121⟩⟩,⟨⟨Z737,Z4335,Z7764,Z737⟩,⟨(R u96 Z1560 96),Z5185,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z6094,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z6845,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3528,(R (R Z7048 u74 74) u118 118),(R u1 Z205 1)⟩,⟨(R u21 Z1052 21),Z4789,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1840,Z5414,Z1840,Z1840⟩,⟨(R u115 Z2626 115),Z6311,(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨Z356,Z3760,(R (R (R Z7268 u37 37) u74 74) u101 101),Z356⟩,⟨Z1254,Z4936,Z1254,Z1254⟩,⟨(R u112 Z2064 112),Z5582,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z6528,Z2988,Z2988⟩⟩,⟨⟨Z618,Z3995,(R (R Z7544 u37 37) u101 101),Z618⟩,⟨(R u32 Z1432 32),Z5069,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨Z3167,(R Z6666 u52 52),Z3167,Z3167⟩⟩,⟨⟨Z772,Z4459,(R (R (R Z7798 u37 37) u101 101) u118 118),Z772⟩,⟨(R u96 Z1605 96),Z5214,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),(R (R Z6138 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3386,(R Z6873 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z276,Z3613,Z7125,Z276⟩,⟨(R u21 Z1105 21),Z4825,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1869,Z5440,Z1869,Z1869⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6366,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z400,Z3826,Z7369,Z400⟩,⟨Z1327,Z4969,Z1327,Z1327⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5692,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3031,Z6576,Z3031,Z3031⟩⟩,⟨⟨Z653,Z4095,(R (R Z7611 u37 37) u101 101),Z653⟩,⟨Z1485,Z5104,Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R Z6008 u52 52),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3222,Z6708,Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4647,(R (R Z7816 u37 37) u101 101),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5234,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),(R Z6175 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3428,(R (R Z6912 u74 74) u118 118),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3464,(R (R Z6984 u37 37) u101 101),(R Z87 u74 74)⟩,⟨Z991,Z4744,Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5265,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2471 48),Z6237,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z299,Z3656,(R Z7163 u118 118),Z299⟩,⟨Z1184,Z4903,Z1184,Z1184⟩,⟨(R Z1998 u37 37),Z5501,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2821,Z6416,Z2821,Z2821⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3861,Z7460,(R (R Z536 u3 3) u9 9)⟩,⟨Z1376,Z5012,Z1376,Z1376⟩,⟨Z2179,Z5749,Z2179,Z2179⟩,⟨Z3101,(R (R (R Z6608 u37 37) u52 52) u101 101),Z3101,Z3101⟩⟩,⟨⟨Z697,Z4199,Z7740,Z697⟩,⟨(R u32 Z1532 32),Z5146,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2316 u37 37),Z6064,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6787 u52 52),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3509,(R (R Z7015 u37 37) u101 101),Z185⟩,⟨Z1035,Z4768,Z1035,Z1035⟩,⟨Z1770,Z5306,Z1770,Z1770⟩,⟨(R u49 Z2500 49),(R Z6276 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z335,Z3708,(R (R (R Z7240 u37 37) u74 74) u101 101),Z335⟩,⟨(R u32 Z1221 32),Z4923,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z5558,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2891,Z6494,Z2891,Z2891⟩⟩,⟨⟨Z581,Z3879,(R (R Z7523 u37 37) u101 101),Z581⟩,⟨Z1408,Z5056,Z1408,Z1408⟩,⟨Z2214,Z5859,Z2214,Z2214⟩,⟨(R Z3131 u57 57),(R Z6632 u52 52),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z741,Z4375,(R (R (R Z7771 u37 37) u101 101) u118 118),Z741⟩,⟨(R u32 Z1575 32),Z5193,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),Z6106,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R Z6851 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3542,Z7058,(R u65 Z225 65)⟩,⟨(R u21 Z1062 21),Z4803,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1846,Z5423,Z1846,Z1846⟩,⟨(R u115 Z2662 115),(R (R Z6319 u37 37) u101 101),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z375,Z3764,(R (R Z7279 u52 52) u74 74),Z375⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4953,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5597,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6541,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z626,Z4023,(R (R Z7580 u37 37) u101 101),Z626⟩,⟨(R u96 Z1446 96),Z5073,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,(R Z5962 u74 74),Z2237,Z2237⟩,⟨Z3182,(R Z6673 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z777,Z4487,(R (R (R (R Z7803 u37 37) u52 52) u101 101) u118 118),Z777⟩,⟨Z1624,Z5218,Z1624,Z1624⟩,⟨(R u48 Z2402 48),(R Z6146 u52 52),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z6881,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z283,Z3617,Z7133,Z283⟩,⟨Z1138,Z4848,Z1138,Z1138⟩,⟨Z1943,Z5454,Z1943,Z1943⟩,⟨Z2744,Z6373,Z2744,Z2744⟩⟩,⟨⟨Z405,Z3830,(R (R Z7374 u37 37) u101 101),Z405⟩,⟨Z1337,Z4973,Z1337,Z1337⟩,⟨Z2144,Z5701,Z2144,Z2144⟩,⟨Z3035,(R Z6581 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z664,Z4119,Z7694,Z664⟩,⟨Z1499,Z5110,Z1499,Z1499⟩,⟨(R u112 Z2274 112),Z6026,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R Z6725 u52 52),Z3235,Z3235⟩⟩,⟨⟨Z926,Z4687,(R Z7822 u52 52),Z926⟩,⟨(R u96 Z1645 96),Z5241,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z6182 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,(R (R Z6924 u37 37) u101 101),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3489,(R Z6996 u118 118),Z160⟩,⟨(R Z1014 u52 52),Z4749,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5277,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2475 112),Z6244,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z309,Z3674,(R (R (R Z7180 u37 37) u74 74) u101 101),Z309⟩,⟨(R Z1197 u85 85),Z4907,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2010,Z5511,Z2010,Z2010⟩,⟨(R u115 Z2831 115),Z6424,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z545,Z3866,(R (R Z7464 u37 37) u101 101),Z545⟩,⟨Z1388,Z5017,Z1388,Z1388⟩,⟨(R Z2186 u74 74),Z5788,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3107,(R (R Z6614 u37 37) u101 101),Z3107,Z3107⟩⟩,⟨⟨(R Z718 u74 74),Z4235,(R (R Z7744 u37 37) u101 101),(R Z718 u74 74)⟩,⟨(R u96 Z1546 96),Z5157,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,(R (R Z6072 u37 37) u101 101),Z2328,Z2328⟩,⟨Z3320,(R (R Z6810 u37 37) u101 101),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3515,(R Z7028 u118 118),(R Z189 u67 67)⟩,⟨Z1039,Z4773,Z1039,Z1039⟩,⟨(R (R Z1791 u3 3) u51 51),Z5322,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6288,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨Z346,Z3719,(R (R (R Z7249 u37 37) u74 74) u101 101),Z346⟩,⟨(R u96 Z1236 96),Z4928,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z5562,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,(R (R Z6502 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨Z591,Z3883,(R Z7534 u118 118),Z591⟩,⟨Z1412,Z5060,Z1412,Z1412⟩,⟨Z2223,Z5870,Z2223,Z2223⟩,⟨(R (R Z3152 u117 117) u121 121),Z6641,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z747,Z4411,(R (R Z7775 u37 37) u101 101),Z747⟩,⟨(R u32 Z1580 32),Z5200,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z6118,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R (R (R Z6858 u37 37) u101 101) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z261,Z3560,Z7079,Z261⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4809,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1856,Z5432,Z1856,Z1856⟩,⟨Z2673,Z6334,Z2673,Z2673⟩⟩,⟨⟨Z380,Z3771,(R (R Z7299 u37 37) u101 101),Z380⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z4959,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2083,Z5649,Z2083,Z2083⟩,⟨Z3005,(R Z6552 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R Z639 u9 9),Z4055,(R (R Z7597 u37 37) u101 101),(R Z639 u9 9)⟩,⟨(R u96 Z1456 96),Z5089,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z5974,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3194,(R Z6686 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4535,(R (R (R Z7807 u37 37) u52 52) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1630 32),Z5224,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2406 48),Z6154,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3412,Z6897,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z287,Z3632,(R Z7139 u52 52),Z287⟩,⟨(R (R Z1145 u85 85) u118 118),Z4861,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1950,Z5464,Z1950,Z1950⟩,⟨Z2754,(R Z6381 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z478,Z3845,(R Z7387 u52 52),Z478⟩,⟨Z1348,Z4992,Z1348,Z1348⟩,⟨Z2153,Z5712,Z2153,Z2153⟩,⟨(R u115 Z3045 115),Z6586,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R Z669 u73 73),Z4135,(R Z7700 u118 118),(R Z669 u73 73)⟩,⟨Z1508,Z5122,Z1508,Z1508⟩,⟨(R u112 Z2281 112),(R Z6034 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3258,Z6730,Z3258,Z3258⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4723,(R Z7842 u52 52),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5252,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z6196 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3445,(R (R Z6938 u37 37) u101 101),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3454,Z6950,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4736,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5258,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),(R (R Z6210 u52 52) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z292,Z3642,(R (R Z7148 u37 37) u101 101),Z292⟩,⟨(R u21 Z1160 21),Z4867,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1973 u101 101) u118 118),Z5473,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z2796,Z6394,Z2796,Z2796⟩⟩,⟨⟨Z512,Z3854,Z7435,Z512⟩,⟨(R Z1358 u74 74),Z5001,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2162,Z5731,Z2162,Z2162⟩,⟨(R Z3077 u52 52),Z6600,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z678,Z4167,(R (R (R Z7707 u37 37) u101 101) u118 118),Z678⟩,⟨(R Z1517 u85 85),Z5138,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2301,Z6046,Z2301,Z2301⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6747,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3498,Z7008,(R (R Z165 u2 2) u3 3)⟩,⟨Z1022,Z4755,Z1022,Z1022⟩,⟨Z1756,Z5293,Z1756,Z1756⟩,⟨(R u112 Z2480 112),(R (R Z6261 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3684,(R (R Z7209 u52 52) u74 74),(R Z322 u3 3)⟩,⟨(R u32 Z1206 32),Z4913,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2024 u101 101),Z5531,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2864,Z6434,Z2864,Z2864⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3871,Z7492,(R (R Z562 u67 67) u73 73)⟩,⟨Z1399,Z5031,Z1399,Z1399⟩,⟨Z2200,Z5815,Z2200,Z2200⟩,⟨Z3115,(R (R Z6622 u37 37) u101 101),Z3115,Z3115⟩⟩,⟨⟨Z724,Z4307,(R Z7758 u52 52),Z724⟩,⟨(R u96 Z1557 96),Z5178,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u101 101),Z6085,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3325,(R Z6842 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3524,(R Z7042 u74 74),(R u1 Z195 1)⟩,⟨(R u21 Z1046 21),Z4779,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5368,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6300,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨(R Z352 u67 67),Z3756,(R (R (R Z7265 u37 37) u74 74) u101 101),(R Z352 u67 67)⟩,⟨(R u96 Z1245 96),Z4933,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z5574,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6520,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z3979,(R (R (R Z7541 u37 37) u101 101) u118 118),(R Z614 u74 74)⟩,⟨(R u32 Z1426 32),Z5065,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,(R Z5887 u74 74),Z2229,Z2229⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z6658 u52 52),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z765,Z4435,Z7794,Z765⟩,⟨(R u96 Z1602 96),Z5211,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6132,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3380,(R Z6863 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3578,(R (R Z7099 u37 37) u101 101),(R Z270 u2 2)⟩,⟨(R u21 Z1101 21),Z4817,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1863,Z5437,Z1863,Z1863⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6361,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z389,Z3821,(R (R Z7354 u37 37) u101 101),Z389⟩,⟨Z1317,Z4964,Z1317,Z1317⟩,⟨Z2110,Z5681,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6570 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z647,Z4075,(R (R Z7608 u37 37) u101 101),Z647⟩,⟨(R u21 Z1480 21),Z5095,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2254 48),(R (R Z5998 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3208 u118 118),Z6702,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z883,Z4619,(R (R Z7813 u37 37) u101 101),Z883⟩,⟨(R u32 Z1637 32),Z5229,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2411 48),(R Z6170 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3424,(R Z6908 u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3460,(R (R Z6963 u37 37) u101 101),(R u65 Z67 65)⟩,⟨(R u115 Z980 115),Z4741,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1658 96),Z5262,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R Z6224 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z296,Z3649,(R (R Z7158 u52 52) u118 118),Z296⟩,⟨Z1168,Z4877,Z1168,Z1168⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R Z2813 u51 51),Z6409,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z531,Z3858,Z7452,Z531⟩,⟨Z1371,Z5005,Z1371,Z1371⟩,⟨Z2168,Z5744,Z2168,Z2168⟩,⟨Z3086,(R (R (R Z6605 u37 37) u52 52) u101 101),Z3086,Z3086⟩⟩,⟨⟨Z692,Z4183,(R Z7723 u118 118),Z692⟩,⟨(R u32 Z1522 32),Z5143,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2308,Z6061,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6763 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z181,Z3505,(R (R Z7012 u37 37) u101 101),Z181⟩,⟨Z1029,Z4762,Z1029,Z1029⟩,⟨(R (R Z1762 u97 97) u114 114),Z5303,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2484 112),(R Z6270 u52 52),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z329,Z3703,(R Z7224 u74 74),Z329⟩,⟨(R u32 Z1216 32),Z4920,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2028,Z5537,Z2028,Z2028⟩,⟨(R Z2887 u118 118),Z6444,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z567,Z3875,Z7513,Z567⟩,⟨Z1405,Z5045,Z1405,Z1405⟩,⟨Z2209,Z5837,Z2209,Z2209⟩,⟨Z3125,(R (R Z6627 u37 37) u101 101),Z3125,Z3125⟩⟩,⟨⟨Z738,Z4343,Z7765,Z738⟩,⟨(R u96 Z1561 96),Z5186,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z6102 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z6846,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3531,(R Z7050 u74 74),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1056 21),Z4799,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z1843 u52 52),Z5417,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u115 Z2659 115),Z6313,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z365,Z3761,(R (R (R Z7269 u37 37) u74 74) u101 101),Z365⟩,⟨Z1255,Z4941,Z1255,Z1255⟩,⟨(R u112 Z2065 112),Z5583,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,Z6534,Z2991,Z2991⟩⟩,⟨⟨Z620,Z3999,(R (R Z7545 u37 37) u101 101),Z620⟩,⟨(R u96 Z1440 96),Z5070,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2234,Z5956,Z2234,Z2234⟩,⟨Z3175,(R Z6668 u52 52),Z3175,Z3175⟩⟩,⟨⟨Z773,Z4463,(R (R Z7799 u37 37) u101 101),Z773⟩,⟨(R u96 Z1606 96),Z5215,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),(R (R Z6139 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,(R Z6876 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z277,Z3614,Z7128,Z277⟩,⟨Z1114,Z4828,Z1114,Z1114⟩,⟨Z1870,Z5441,Z1870,Z1870⟩,⟨Z2736,Z6368,Z2736,Z2736⟩⟩,⟨⟨Z401,Z3827,(R (R (R Z7371 u37 37) u52 52) u101 101),Z401⟩,⟨Z1329,Z4970,Z1329,Z1329⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5693,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3032,(R Z6577 u52 52),Z3032,Z3032⟩⟩,⟨⟨Z658,Z4107,(R Z7619 u52 52),Z658⟩,⟨(R u21 Z1486 21),Z5105,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2261 48),(R Z6012 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3228,Z6710,Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4663,(R (R Z7817 u37 37) u101 101),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5236,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R Z6176 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,(R Z6914 u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3465,Z6989,Z141⟩,⟨Z992,Z4745,Z992,Z992⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u112 Z2472 112),Z6238,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z300,Z3658,(R Z7166 u118 118),Z300⟩,⟨Z1193,Z4904,Z1193,Z1193⟩,⟨(R Z1999 u37 37),Z5505,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2822,(R (R Z6417 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨(R Z537 u3 3),Z3862,(R (R Z7461 u37 37) u101 101),(R Z537 u3 3)⟩,⟨Z1380,Z5014,Z1380,Z1380⟩,⟨Z2183,Z5752,Z2183,Z2183⟩,⟨Z3103,(R (R (R Z6610 u37 37) u101 101) u118 118),Z3103,Z3103⟩⟩,⟨⟨Z705,Z4211,(R (R Z7741 u37 37) u101 101),Z705⟩,⟨(R u32 Z1533 32),Z5147,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2318,Z6065,Z2318,Z2318⟩,⟨Z3317,Z6792,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z186,Z3510,(R Z7016 u52 52),Z186⟩,⟨Z1036,Z4769,Z1036,Z1036⟩,⟨(R Z1786 u51 51),Z5309,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6280,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z336,Z3710,(R (R Z7242 u52 52) u74 74),Z336⟩,⟨(R u96 Z1229 96),Z4924,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5559,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2892 u118 118),Z6497,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z587,Z3880,(R Z7525 u52 52),Z587⟩,⟨Z1409,Z5057,Z1409,Z1409⟩,⟨Z2217,Z5862,Z2217,Z2217⟩,⟨Z3134,(R Z6633 u118 118),Z3134,Z3134⟩⟩,⟨⟨Z742,Z4387,(R (R Z7772 u37 37) u101 101),Z742⟩,⟨(R u32 Z1576 32),Z5194,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z6110,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z6853,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3553,(R (R Z7060 u37 37) u101 101),(R u65 Z231 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4805,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1847,Z5427,Z1847,Z1847⟩,⟨(R u115 Z2664 115),(R (R Z6320 u37 37) u101 101),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z377,Z3765,(R (R Z7282 u52 52) u74 74),Z377⟩,⟨Z1281,Z4956,Z1281,Z1281⟩,⟨(R u112 Z2073 112),Z5603,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6546 u52 52),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z627,Z4039,(R (R Z7589 u37 37) u101 101),Z627⟩,⟨(R u96 Z1450 96),Z5077,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,(R Z5963 u74 74),Z2238,Z2238⟩,⟨Z3184,(R Z6676 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4503,(R (R (R Z7804 u37 37) u52 52) u101 101),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),Z5220,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),(R Z6148 u52 52),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z6891,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z284,Z3618,Z7135,Z284⟩,⟨(R Z1142 u85 85),Z4853,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1945 u37 37),Z5459,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2748,Z6376,Z2748,Z2748⟩⟩,⟨⟨Z471,Z3831,(R (R Z7375 u37 37) u101 101),Z471⟩,⟨Z1338,Z4980,Z1338,Z1338⟩,⟨Z2145,Z5704,Z2145,Z2145⟩,⟨(R u115 Z3042 115),(R Z6582 u118 118),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z665 u73 73),Z4123,Z7696,(R Z665 u73 73)⟩,⟨Z1502,Z5114,Z1502,Z1502⟩,⟨(R u112 Z2275 112),Z6028,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R Z6726 u118 118),Z3236,Z3236⟩⟩,⟨⟨(R Z930 u81 81),Z4703,(R (R Z7835 u52 52) u118 118),(R Z930 u81 81)⟩,⟨(R u96 Z1646 96),Z5242,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R Z6184 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,Z6929,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3491,Z6997,Z161⟩,⟨(R Z1015 u52 52),Z4750,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5280,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2476 112),Z6250,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z310,Z3675,(R (R (R Z7194 u37 37) u74 74) u101 101),Z310⟩,⟨(R Z1198 u85 85),Z4908,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2013,Z5513,Z2013,Z2013⟩,⟨(R u115 Z2832 115),(R Z6426 u52 52),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z548,Z3867,(R (R Z7465 u37 37) u101 101),Z548⟩,⟨Z1389,Z5019,Z1389,Z1389⟩,⟨(R Z2188 u74 74),Z5795,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3108,(R (R Z6616 u37 37) u101 101),Z3108,Z3108⟩⟩,⟨⟨(R Z719 u74 74),Z4243,(R (R Z7745 u37 37) u101 101),(R Z719 u74 74)⟩,⟨(R u96 Z1547 96),Z5160,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R Z6080 u52 52),Z2333,Z2333⟩,⟨Z3321,Z6829,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3517,(R Z7030 u118 118),(R Z190 u67 67)⟩,⟨Z1040,Z4774,Z1040,Z1040⟩,⟨Z1796,Z5323,Z1796,Z1796⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6290,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3724,(R (R (R Z7257 u37 37) u74 74) u101 101),(R Z347 u67 67)⟩,⟨(R u96 Z1238 96),Z4929,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z5563,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,(R (R Z6503 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨Z599,Z3884,Z7535,Z599⟩,⟨(R u32 Z1414 32),Z5061,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2224,Z5871,Z2224,Z2224⟩,⟨(R (R Z3153 u117 117) u121 121),Z6646,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z748,Z4415,(R Z7783 u52 52),Z748⟩,⟨(R u32 Z1582 32),Z5202,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6120,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,(R (R Z6859 u37 37) u101 101),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z262,Z3561,Z7081,Z262⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4810,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1857,Z5433,Z1857,Z1857⟩,⟨Z2674,Z6340,Z2674,Z2674⟩⟩,⟨⟨Z382,Z3773,Z7311,Z382⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z4960,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2084,Z5652,Z2084,Z2084⟩,⟨Z3006,Z6557,Z3006,Z3006⟩⟩,⟨⟨(R Z640 u9 9),Z4059,Z7601,(R Z640 u9 9)⟩,⟨(R u96 Z1457 96),Z5091,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z5980,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3203,(R Z6688 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4547,(R (R (R Z7808 u37 37) u101 101) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1632 32),Z5225,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z6156,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z288,Z3633,Z7144,Z288⟩,⟨(R (R Z1146 u85 85) u118 118),Z4862,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1963,Z5467,Z1963,Z1963⟩,⟨(R Z2759 u50 50),(R Z6384 u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3847,(R (R Z7403 u37 37) u101 101),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1354 u74 74),Z4994,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2155,Z5720,Z2155,Z2155⟩,⟨(R Z3048 u121 121),Z6588,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z4147,Z7702,(R Z670 u73 73)⟩,⟨Z1511,Z5127,Z1511,Z1511⟩,⟨(R u112 Z2285 112),(R Z6036 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3260,(R Z6731 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4731,(R Z7847 u118 118),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5253,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z6201 u37 37) u74 74) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3446,(R Z6940 u52 52),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35455 ok35455)
