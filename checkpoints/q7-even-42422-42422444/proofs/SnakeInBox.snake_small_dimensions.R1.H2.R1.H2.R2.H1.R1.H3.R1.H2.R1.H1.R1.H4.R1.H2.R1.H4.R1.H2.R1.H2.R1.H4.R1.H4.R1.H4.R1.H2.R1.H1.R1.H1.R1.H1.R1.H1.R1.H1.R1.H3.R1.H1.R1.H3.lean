import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s21014 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 918836583665786938) (lf 141841429446666) (lf 141841429446666)) (node (lf 16174686381) (lf 14094180434) (lf 16174686381) (lf 16174686381)) (lf 64327672045637) (lf 3416479)) (node (node (lf 82209907429036952849072140) (lf 9371864807339775852568) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 9395404812) (lf 12416639145) (lf 12416639145)) (lf 14832853203) (lf 3359031)) (node (node (lf 15944730714125) (lf 8043591158634331406380) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056817) (lf 950292) (lf 1056817) (lf 1056817)) (lf 1712289) (lf 3244397)) (node (node (lf 100067236446375) (lf 141296640524300) (lf 100067236446375) (lf 100067236446375)) (node (lf 1695949) (lf 891803993469665318) (lf 1695949) (lf 1695949)) (lf 139654621749430) (lf 1116978477548199964))) (node (node (node (lf 92919001391241) (lf 1080977167783411747) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339638579237) (lf 141302814310504) (lf 31339638579237) (lf 31339638579237)) (lf 65426781003799) (lf 3326229)) (node (node (lf 46732801155093) (lf 8043618171436002656284) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091610) (lf 8560181039900245147660) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14832853205) (lf 3293509)) (node (node (lf 34636696870935) (lf 9371864819434403758126) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 10067230742) (lf 2105505) (lf 2105505)) (lf 136355549880520) (lf 3277175)) (node (node (lf 128104984289445) (lf 10805673996) (lf 128104984289445) (lf 128104984289445)) (node (lf 990906280989720716) (lf 135253084520516) (lf 990906280989720716) (lf 990906280989720716)) (lf 69827377979483) (lf 963857187447791646))) (node (node (node (lf 95118293082253) (lf 1135026961187029059) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 10067443734) (lf 1499191) (lf 1499191)) (lf 9076798002144061571222) (lf 3473693)) (node (node (lf 118209782161559) (lf 8043591150937750011934) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 108861181181966) (lf 12685107373) (lf 12685107373)) (lf 6376054815) (lf 3162451)) (node (node (lf 1318945) (lf 9372026953419035902006) (lf 1318945) (lf 1318945)) (node (lf 12027664488512367419458) (lf 10335666202) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 69826438094895) (lf 3539325)) (node (node (lf 97318390243469) (lf 1056788) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 15570206824) (lf 5436465169) (lf 5436465169)) (lf 140754468700348) (lf 918828887084392492))) (node (node (node (lf 43433863667727) (lf 6641602564839673528336) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617327796375) (lf 13288669254) (lf 100617327796375) (lf 100617327796375)) (lf 14564384969) (lf 3326247)) (node (node (lf 50031738724379) (lf 9372080983420424912926) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 891790799330131982) (lf 8523341879) (lf 8523341879)) (lf 761945) (lf 3375457)) (node (node (lf 1315079681447600162) (lf 9371927886321861476428) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 119310502125765) (lf 11006738468) (lf 119310502125765) (lf 119310502125765)) (lf 1675407239156768820) (lf 1134986279256612880)) (node (node (lf 1450033) (lf 17248321572) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 107759925051460) (lf 16174948497) (lf 16174948497)) (lf 1056881) (lf 1080959575597105187)))) (node (node (node (node (lf 1630345) (lf 981886979388497978) (lf 1630345) (lf 1630345)) (node (lf 1466419) (lf 1319022) (lf 1466419) (lf 1466419)) (lf 119311307530437) (lf 3547567)) (node (node (lf 97316511015053) (lf 6641539521041959993372) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 693631315811188748) (lf 12416622745) (lf 12416622745)) (lf 14698569883) (lf 3522875)) (node (node (lf 51129237069837) (lf 9371756731943835041836) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 108859436351508) (lf 1564849) (lf 1564849)) (lf 66528037642313) (lf 3375473)) (node (node (lf 57727112241189) (lf 1114145) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 127555295051826) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 774706001822973982))) (node (node (node (lf 900812294652559497) (lf 1144027563506122787) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 64324987412501) (lf 10805526638) (lf 64324987412501) (lf 64324987412501)) (lf 103367511432038939215052822) (lf 3326231)) (node (node (lf 1243039680132481045) (lf 9298140883638609985564) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 855787295844221082) (lf 78073110364174) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832804045) (lf 3227975)) (node (node (lf 52231030431771) (lf 9372080992216517935150) (lf 52231030431771) (lf 52231030431771)) (node (lf 680003) (lf 8560181045397803286550) (lf 680003) (lf 680003)) (lf 1117024664621220008) (lf 3408249)) (node (node (lf 6789194545579406164104) (lf 1157507577135939598) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322920488879407095878) (lf 13288439878) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 1702429936701104218) (lf 1134993975837745182))) (node (node (node (lf 94568470151309) (lf 1135039055815114819) (lf 94568470151309) (lf 94568470151309)) (node (lf 65424633258023) (lf 82472499888150) (lf 65424633258023) (lf 65424633258023)) (lf 1777753) (lf 3408159)) (node (node (lf 31337759301653) (lf 7600896314765679738910) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 9530359822) (lf 12685058205) (lf 12685058205)) (lf 14967070935) (lf 3293523)) (node (node (lf 270353) (lf 9371864826031473524794) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 882790196608270362) (lf 118211393167559) (lf 118211393167559)) (lf 1974385) (lf 3441023)) (node (node (lf 103365905588364) (lf 10066599958) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965257) (lf 16509747308) (lf 7583965257) (lf 7583965257)) (lf 115457138711704186634616894) (lf 1135001672419213347))) (node (node (node (lf 13892722831) (lf 9372026932528314974224) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 1114222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711885013) (lf 3522857)) (node (node (lf 10404368998033204142090) (lf 9371846801737359360040) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325111) (lf 1107963581846962190) (lf 12819325111) (lf 12819325111)) (lf 1827033) (lf 3490145)) (node (node (lf 11544101029) (lf 9298239990318203011150) (lf 11544101029) (lf 11544101029)) (node (lf 128106595147913) (lf 11006853156) (lf 128106595147913) (lf 128106595147913)) (lf 69827109511255) (lf 918817891967852568)) (node (node (lf 7583703087) (lf 17248337958) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846519874) (lf 108859034009670) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 2105585) (lf 1144009971319816227)))) (node (node (node (node (lf 1368215) (lf 1144016568389754938) (lf 1368215) (lf 1368215)) (node (lf 1378133375436873762) (lf 2105460) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 118761551708356) (lf 3408145)) (node (node (lf 114908697043081) (lf 8043492070646436053020) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 107761535320076) (lf 16711622809) (lf 16711622809)) (lf 6241869901) (lf 3440961)) (node (node (lf 121506572230797) (lf 9371900847131911159852) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548465) (lf 90170020102166) (lf 1548465) (lf 1548465)) (lf 1621361844068098120) (lf 3482023)) (node (node (lf 10920940896786848227364) (lf 141301338144850) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 12249124504285802504204) (lf 135251876560946) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 113643749955257345633878072) (lf 837756396606275614))) (node (node (node (lf 1155085) (lf 1117009263874179107) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 882783601417551886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441748119) (lf 3490073)) (node (node (lf 47830836387863) (lf 8043537107742221467678) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 84671925010446) (lf 1548349) (lf 1548349)) (lf 14832738461) (lf 3375433)) (node (node (lf 86441664369572614550798358) (lf 9372026952319524274228) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 91269800181786) (lf 117111747322053) (lf 117111747322053)) (lf 62129722466349) (lf 3506553)) (node (node (lf 8560118009301034107016) (lf 1157533965415399438) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14966972615) (lf 13288554566) (lf 14966972615) (lf 14966972615)) (lf 2072701) (lf 900812289283219496))) (node (node (node (lf 918828892453732493) (lf 1135043453861691459) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93696104730989123407855638) (lf 945846090828759076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973401625) (lf 3522847)) (node (node (lf 828750302635278472) (lf 8043681222930297585694) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091037) (lf 801718806782558222) (lf 16980091037) (lf 16980091037)) (lf 14967038159) (lf 3424599)) (node (node (lf 1319057) (lf 9150566947541339553850) (lf 1319057) (lf 1319057)) (node (lf 117661570236615) (lf 891797396802551834) (lf 117661570236615) (lf 117661570236615)) (lf 132506789224625) (lf 711647910458277904)) (node (node (lf 61026049777679) (lf 1157552657650221078) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 999534) (lf 14027448521) (lf 14027448521)) (lf 140754603131070) (lf 900815587817930787))) (node (node (node (lf 11745353871) (lf 9297861658262689251352) (lf 11745353871) (lf 11745353871)) (node (lf 3825655833) (lf 97865662627890) (lf 3825655833) (lf 3825655833)) (lf 16711884953) (lf 3457327)) (node (node (lf 120409073885339) (lf 6641611587432091074604) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 11140382740) (lf 12819292335) (lf 12819292335)) (lf 1810649) (lf 3195235)) (node (node (lf 10846928735012546469922) (lf 9372081013107238862932) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 128106595131529) (lf 115459861659686) (lf 128106595131529) (lf 128106595131529)) (lf 1684415537923154006) (lf 1116976278524944408)) (node (node (lf 7583703081) (lf 13153894433) (lf 7583703081) (lf 7583703081)) (node (lf 14631469267) (lf 108859839332422) (lf 14631469267) (lf 14631469267)) (lf 3219847) (lf 837769590745808950)))) (node (node (node (node (lf 10268844169) (lf 1080976068271767587) (lf 10268844169) (lf 10268844169)) (node (lf 12215287987) (lf 2105466) (lf 12215287987) (lf 12215287987)) (lf 65426915254355) (lf 3522833)) (node (node (lf 7674638256168252850312) (lf 6641602571436743295004) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67623924949019) (lf 9396125708) (lf 67623924949019) (lf 67623924949019)) (lf 6241820701) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 6863008546213539004462) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 108861718052886) (lf 1515681) (lf 1515681)) (lf 136905372803273) (lf 3277173)) (node (node (lf 128104447402149) (lf 17248092276) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758931085) (lf 127556503011396) (lf 13758931085) (lf 13758931085)) (lf 1153058410315186360) (lf 927828389891694622))) (node (node (node (lf 42333143965709) (lf 1144031961552699427) (lf 42333143965709) (lf 42333143965709)) (node (lf 103366442524850) (lf 1107963582786486286) (lf 103366442524850) (lf 103366442524850)) (lf 135804116164807) (lf 3277083)) (node (node (lf 1252047977422454807) (lf 6862972508620426952734) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094009373) (lf 7748380186566983991310) (lf 4094009373) (lf 4094009373)) (lf 6376087631) (lf 3391821)) (node (node (lf 8191075032088930599054) (lf 9371846809433940754486) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14228750533) (lf 107762474844186) (lf 14228750533) (lf 14228750533)) (lf 1639378441399271468) (lf 3244411)) (node (node (lf 59926403915789) (lf 141297310679060) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 14093811794) (lf 1712209) (lf 1712209)) (lf 114852675792886373586534460) (lf 783720897659125804))) (node (node (node (lf 43433863553039) (lf 5756068777307456864272) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 945847190340386854) (lf 135802102669479) (lf 135802102669479)) (lf 8120901705) (lf 3211559)) (node (node (lf 1269787) (lf 9150566932148176764958) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 9076680867865308987406) (lf 4228341791) (lf 4228341791)) (lf 14966972575) (lf 3391835)) (node (node (lf 1351717) (lf 9372026955618059157562) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 107763145932836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68727597867093) (lf 837748700024881168)) (node (node (lf 96768768655502) (lf 10805788698) (lf 96768768655502) (lf 96768768655502)) (node (lf 16174948557) (lf 891820485607211076) (lf 16174948557) (lf 16174948557)) (lf 2105473) (lf 927837185984978990))) (node (node (node (lf 1187857) (lf 7822194189957278826520) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 115457848606802) (lf 3825541145) (lf 3825541145)) (lf 67626072694811) (lf 3309875)) (node (node (lf 981886983952629915) (lf 7527082324569524437036) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 14093533204) (lf 17114325151) (lf 17114325151)) (lf 1777873) (lf 3342691)) (node (node (lf 100617059377319) (lf 9372026973210245202010) (lf 100617059377319) (lf 100617059377319)) (node (lf 7969930299079227113608) (lf 11141021734) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140204444672183) (lf 783712101566103580)) (node (node (lf 11879702673) (lf 13288874054) (lf 11879702673) (lf 11879702673)) (node (lf 51132995625029) (lf 115456909148242) (lf 51132995625029) (lf 51132995625029)) (lf 3293443) (lf 963870381587218467))))) (node (node (node (node (node (lf 1171593) (lf 927843783054745658) (lf 1171593) (lf 1171593)) (node (lf 11879653521) (lf 17248698450) (lf 11879653521) (lf 11879653521)) (lf 64327672045589) (lf 3449251)) (node (node (lf 10035389090458612408334) (lf 9372026936926361485336) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639129) (lf 76974001389580) (lf 12416639129) (lf 12416639129)) (lf 121510733439131) (lf 3408183)) (node (node (lf 33537051025429) (lf 8855247897879028072492) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 16509747220) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9445732885817342951584) (lf 3211631)) (node (node (lf 1384489) (lf 141296774742030) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 107764085456946) (lf 1794253) (lf 1794253)) (lf 136356019486902) (lf 1134992876326379548))) (node (node (node (lf 110511187435657) (lf 1080977167783411779) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661834789) (lf 141302814376040) (lf 33538661834789) (lf 33538661834789)) (lf 65426780905495) (lf 3162391)) (node (node (lf 46732801187861) (lf 9297996768450533867548) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 891789699281633292) (lf 103916399648923) (lf 103916399648923)) (lf 14832853197) (lf 3342661)) (node (node (lf 52228882915351) (lf 9298086850338686091310) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 10067279894) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136355549880488) (lf 3309943)) (node (node (lf 101716168319113) (lf 9396297740) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 13154336836) (lf 1695823) (lf 1695823)) (lf 69827377979451) (lf 1080950779504255006))) (node (node (node (lf 112710479126669) (lf 1144034160575987779) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772796967) (lf 882787999464062998) (lf 31339772796967) (lf 31339772796967)) (lf 9076770979996205891734) (lf 3490077)) (node (node (lf 14429708439) (lf 6863008537417445982238) (lf 14429708439) (lf 14429708439)) (node (lf 12685107357) (lf 115458251046926) (lf 12685107357) (lf 12685107357)) (lf 8523604047) (lf 3195219)) (node (node (lf 270367) (lf 9372062982216054931510) (lf 270367) (lf 270367)) (node (lf 1468216364308684866) (lf 10335715354) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1648386740367253582) (lf 3359103)) (node (node (lf 103915460010125) (lf 2105364) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 135255500439656) (lf 5436448841) (lf 5436448841)) (lf 2089087) (lf 927836086473351212))) (node (node (node (lf 9961593105864873598986) (lf 9371765723749927010320) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135801968418983) (lf 14093975634) (lf 135801968418983) (lf 135801968418983)) (lf 16711885015) (lf 3375401)) (node (node (lf 32437673615371) (lf 6641602578033813061672) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228243487) (lf 891790799732785166) (lf 4228243487) (lf 4228243487)) (lf 1056857) (lf 3408225)) (node (node (lf 99517413531813) (lf 9372026965513663807564) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 11006754852) (lf 128106595147973) (lf 128106595147973)) (lf 1675405039931916340) (lf 1143993478645571600)) (node (node (lf 3288719405) (lf 11140382753) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 107760327753796) (lf 1728595) (lf 1728595)) (lf 2105599) (lf 1080959575597277230)))) (node (node (node (node (lf 1237135) (lf 1080966172667043898) (lf 1237135) (lf 1237135)) (node (lf 32439284441139) (lf 1056878) (lf 32439284441139) (lf 32439284441139)) (lf 121510330785989) (lf 3383707)) (node (node (lf 114908697059469) (lf 6862900449926877265948) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 90169349013516) (lf 16711622837) (lf 16711622837)) (lf 999920078253867162) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 9371765739143089799212) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 108859839004692) (lf 1564833) (lf 1564833)) (lf 66528037642281) (lf 3408241)) (node (node (lf 10920724719606218145828) (lf 1319048) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 59928820162629) (lf 11946262578) (lf 59928820162629) (lf 59928820162629)) (lf 66528440393833) (lf 783713199668355102))) (node (node (node (lf 1006739467) (lf 1144027563506122819) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 9396355084) (lf 31339638464533) (lf 31339638464533)) (lf 103367511432038389123694614) (lf 3408153)) (node (node (lf 1243039680132513813) (lf 9371927859933582409756) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 104466222637210) (lf 82472901722126) (lf 104466222637210) (lf 104466222637210)) (lf 16980353237) (lf 3260743)) (node (node (lf 34636696838159) (lf 9371765743541136310324) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 891795197779296278) (lf 1613893) (lf 1613893)) (lf 1117024664621220008) (lf 3424633)) (node (node (lf 8560081976655523119240) (lf 9529729038) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322848423588720590862) (lf 13288456262) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1702429936701104186) (lf 1134993975838007326))) (node (node (node (lf 112160656195725) (lf 1144046255204073507) (lf 112160656195725) (lf 112160656195725)) (node (lf 65424633258007) (lf 10335879194) (lf 65424633258007) (lf 65424633258007)) (lf 5973401685) (lf 3440927)) (node (node (lf 84628054252200188107210772) (lf 8043618172535514284062) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 9530408974) (lf 16980091061) (lf 16980091061)) (lf 14967070927) (lf 3342675)) (node (node (lf 1319071) (lf 8043708259921224646714) (lf 1319071) (lf 1319071)) (node (lf 13893181639) (lf 882790196742488090) (lf 13893181639) (lf 13893181639)) (lf 62129856946281) (lf 3506559)) (node (node (lf 103365704188044) (lf 10805755926) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436416017) (lf 999532) (lf 5436416017) (lf 5436416017)) (lf 115457138711704186097745982) (lf 1135001672419401772))) (node (node (node (lf 96217938927759) (lf 9372080975723843518480) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076626847213796245654) (lf 1114228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368537) (lf 3391789)) (node (node (lf 10404369013426501148682) (lf 9371864816135868874792) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325103) (lf 10066509844) (lf 12819325103) (lf 12819325103)) (lf 1827025) (lf 3514795)) (node (node (lf 12080971941) (lf 9372026966613175435342) (lf 12080971941) (lf 12080971941)) (node (lf 128107132035269) (lf 97867675353126) (lf 128107132035269) (lf 128107132035269)) (lf 69827109511223) (lf 927825091357073432)) (node (node (lf 3288702993) (lf 11945787425) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 108859839316038) (lf 120410953392339) (lf 120410953392339)) (lf 3162371) (lf 1144009971319988270)))) (node (node (node (node (lf 1630359) (lf 927851479636181059) (lf 1630359) (lf 1630359)) (node (lf 102816619602099) (lf 17248993398) (lf 102816619602099) (lf 102816619602099)) (lf 120960574963908) (lf 3440913)) (node (node (lf 114910844559497) (lf 8855148809891132719132) (lf 114910844559497) (lf 114910844559497)) (node (lf 1531963) (lf 108861046964236) (lf 1531963) (lf 1531963)) (lf 8389369947) (lf 3473729)) (node (node (lf 846764701413228684) (lf 9298140892434703007788) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548449) (lf 91269531746326) (lf 1548449) (lf 1548449)) (lf 1621361844068098088) (lf 3506545)) (node (node (lf 97318121824421) (lf 141302814539880) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432133) (lf 11946377266) (lf 14027432133) (lf 14027432133)) (lf 136905775456473) (lf 900806791724818462))) (node (node (node (lf 15944059559947) (lf 1144030862041055299) (lf 15944059559947) (lf 15944059559947)) (node (lf 93091568025198314593222676) (lf 891790800672309262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 122609976631495) (lf 3522841)) (node (node (lf 47832447000599) (lf 6641602572536254922782) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124085) (lf 7305604285601620901902) (lf 4094124085) (lf 4094124085)) (lf 16980353181) (lf 3424585)) (node (node (lf 86441664369572614550798350) (lf 9372080995515052818484) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924391109) (lf 6567788572444494970906) (lf 116561924391109) (lf 116561924391109)) (lf 68726792233005) (lf 3539321)) (node (node (lf 1417261) (lf 1157552657113350158) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 127557442535506) (lf 13893165199) (lf 13893165199)) (lf 68727732084845) (lf 954855485616750627))) (node (node (node (lf 1171471) (lf 1144050653250650147) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 11141185574) (lf 101717107957927) (lf 101717107957927)) (lf 5973385289) (lf 3178789)) (node (node (lf 972878685320454294) (lf 9371864810638310735902) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564735) (lf 7305793436785970806798) (lf 1564735) (lf 1564735)) (lf 17114587351) (lf 3490135)) (node (node (lf 303139) (lf 9298140900131284402234) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 91270471270436) (lf 1646665) (lf 1646665)) (lf 140753663492304) (lf 774698305241579536)) (node (node (lf 11142328850567662002190) (lf 1157560354231730198) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948559) (lf 16509747316) (lf 16174948559) (lf 16174948559)) (lf 1153061708849987774) (lf 900815587818102830))) (node (node (node (lf 13892837519) (lf 9371648634557661675544) (lf 13892837519) (lf 13892837519)) (node (lf 8120639543) (lf 891820487486259268) (lf 8120639543) (lf 8120639543)) (lf 1794139) (lf 3162419)) (node (node (lf 120409073901723) (lf 6715425585324827770924) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 11945787412) (lf 12819292319) (lf 12819292319)) (lf 1810641) (lf 3228003)) (node (node (lf 1324083581899038754) (lf 9372026971011221946454) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128107132035209) (lf 127554489745446) (lf 128107132035209) (lf 128107132035209)) (lf 1684412239320891446) (lf 1143997876692082712)) (node (node (lf 7583703057) (lf 13154656324) (lf 7583703057) (lf 7583703057)) (node (lf 14631485651) (lf 1044950570459005010) (lf 14631485651) (lf 14631485651)) (lf 3227907) (lf 918834384642424867)))) (node (node (node (node (lf 11342585993) (lf 1135019264605519907) (lf 11342585993) (lf 11342585993)) (node (lf 12483723443) (lf 1157552659529269298) (lf 12483723443) (lf 12483723443)) (lf 65426915254295) (lf 3178773)) (node (node (lf 7674638256168252833928) (lf 6862999529118679597084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11584834534455804051482) (lf 9396191244) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8389369933) (lf 3178821)) (node (node (lf 990895282853224588) (lf 8043618181331607306286) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 115458787917846) (lf 2105529) (lf 2105529)) (lf 136905372803241) (lf 3309941)) (node (node (lf 128105521160359) (lf 10805641338) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832738445) (lf 13154222148) (lf 14832738445) (lf 14832738445)) (lf 1153058410315055288) (lf 927828389891956766))) (node (node (node (lf 42334217707533) (lf 1144031961552699459) (lf 42334217707533) (lf 42334217707533)) (node (lf 101167217918116) (lf 1114132) (lf 101167217918116) (lf 101167217918116)) (lf 118211661586583) (lf 3375389)) (node (node (lf 10256777044239291973655) (lf 8043564129339985739806) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107757) (lf 747675611254013966) (lf 8389107757) (lf 8389107757)) (lf 8523604059) (lf 3440975)) (node (node (lf 8191210140627843104918) (lf 9371864823832450269238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 108861986488346) (lf 1630279) (lf 1630279)) (lf 69826572574799) (lf 3277179)) (node (node (lf 11068316686594672459788) (lf 141297579147284) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465229) (lf 135254024044626) (lf 5436465229) (lf 5436465229)) (lf 17181941980) (lf 810742495423397932))) (node (node (node (lf 25840603750411) (lf 5829873768000938803216) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642841255) (lf 1107976776926019622) (lf 105015642841255) (lf 105015642841255)) (lf 5973286937) (lf 3227943)) (node (node (lf 32437673631771) (lf 9298140884738121613342) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 882783600478027790) (lf 8523341883) (lf 8523341883)) (lf 17114587295) (lf 3490139)) (node (node (lf 29140078370853) (lf 9371864833728054919240) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321030) (lf 108862657576996) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 68727597867061) (lf 927820693310300176)) (node (node (lf 104465417232526) (lf 17248239642) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027432081) (lf 891820486144081988) (lf 14027432081) (lf 14027432081)) (lf 1056895) (lf 954858784151855150))) (node (node (node (lf 26939175854093) (lf 9371729699350954491928) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 115457848623186) (lf 8120639529) (lf 8120639529)) (lf 12765696389844770185298) (lf 3326259)) (node (node (lf 119859250954395) (lf 7600869300864496861228) (lf 119859250954395) (lf 119859250954395)) (node (lf 9371806279240076607646) (lf 15570108436) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2105561) (lf 3178857)) (node (node (lf 11745435815) (lf 9372063014101892137072) (lf 11745435815) (lf 11745435815)) (node (lf 8560262142083443769480) (lf 135251071254566) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905775308983) (lf 837755297094647836)) (node (node (lf 16174686383) (lf 13288611910) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 1108000965242306642) (lf 64327135158341) (lf 64327135158341)) (lf 3318163) (lf 1116992771199516707))))) (node (node (node (node (node (lf 1237129) (lf 963872580610506787) (lf 1237129) (lf 1237129)) (node (lf 16174686377) (lf 17248878696) (lf 16174686377) (lf 16174686377)) (lf 64327135043605) (lf 3482023)) (node (node (lf 10035389090458612408332) (lf 9372080980121890029592) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16711622839) (lf 82472767504396) (lf 16711622839) (lf 16711622839)) (lf 14967070931) (lf 3391803)) (node (node (lf 51129237069845) (lf 9150395803058917769260) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 999444) (lf 1564861) (lf 1564861)) (lf 23757078562) (lf 3244399)) (node (node (lf 26940786663461) (lf 17248092180) (lf 26940786663461) (lf 26940786663461)) (node (lf 1794255) (lf 108863597101106) (lf 1794255) (lf 1794255)) (lf 1144050661371592886) (lf 1144000075715338268))) (node (node (node (lf 110512261177481) (lf 1117005965339246659) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140480991253) (lf 17247928428) (lf 29140480991253) (lf 29140480991253)) (lf 103366625961301253300994070) (lf 3211543)) (node (node (lf 1243022086335823893) (lf 9371783744745506291740) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 105015911276699) (lf 9529622542) (lf 105015911276699) (lf 105015911276699)) (lf 16980353243) (lf 3162439)) (node (node (lf 34636696870927) (lf 9298239972726016966702) (lf 34636696870927) (lf 34636696870927)) (node (lf 565315) (lf 135249997512726) (lf 565315) (lf 565315)) (lf 131957033337000) (lf 3342711)) (node (node (lf 128104447385737) (lf 17248124940) (lf 128104447385737) (lf 128104447385737)) (node (lf 61029271330887) (lf 115462009143366) (lf 61029271330887) (lf 61029271330887)) (lf 68727731871803) (lf 1116979577059827742))) (node (node (node (lf 112711552868493) (lf 1117024657037197379) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 82472499773462) (lf 34638307680295) (lf 34638307680295)) (lf 9076798002144061472918) (lf 3522845)) (node (node (lf 118209782210711) (lf 8043600158137004769310) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091067) (lf 127552879132686) (lf 16980091067) (lf 16980091067)) (lf 6375989279) (lf 3227987)) (node (node (lf 270365) (lf 9372080996614564446262) (lf 270365) (lf 270365)) (node (lf 1468220762355195970) (lf 135250265948186) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1648379043718479918) (lf 3383707)) (node (node (lf 103365905588388) (lf 17247862804) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965261) (lf 901228) (lf 7583965261) (lf 7583965261)) (lf 69827243729007) (lf 981879282807103532))) (node (node (node (lf 10671497359) (lf 8043618164838932889616) (lf 10671497359) (lf 10671497359)) (node (lf 135801968418967) (lf 15570370664) (lf 135801968418967) (lf 135801968418967)) (lf 14564384921) (lf 3424553)) (node (node (lf 50031738740763) (lf 9371765736944066543656) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 1044913186124136462) (lf 8523341871) (lf 8523341871)) (lf 106390194915959185433296928) (lf 3440993)) (node (node (lf 98967590600869) (lf 9372062994310682837068) (lf 98967590600869) (lf 98967590600869)) (node (lf 110514274869385) (lf 11006804004) (lf 110514274869385) (lf 110514274869385)) (lf 1675407238955171892) (lf 711652306357305368)) (node (node (lf 3288719401) (lf 11141390374) (lf 3288719401) (lf 3288719401)) (node (lf 1522263958689046594) (lf 1044943972583931974) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 2105597) (lf 1116988373153112110)))) (node (node (node (node (lf 1368207) (lf 1116994970222805027) (lf 1368207) (lf 1368207)) (node (lf 1378131176279400482) (lf 2105454) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 990910679573217476) (lf 3244301)) (node (node (lf 114908697059465) (lf 7526983236581629083676) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524441) (lf 91268860657676) (lf 12416524441) (lf 12416524441)) (lf 1810525) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 8043618180232095678508) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 84672461881366) (lf 2105535) (lf 2105535)) (lf 62129453998121) (lf 3441009)) (node (node (lf 10920940892388331929636) (lf 1114241) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928551661581) (lf 11946278962) (lf 59928551661581) (lf 59928551661581)) (lf 113643749955258445950812216) (lf 783713201077731358))) (node (node (node (lf 1812045835) (lf 963886874261880867) (lf 1812045835) (lf 1812045835)) (node (lf 33538661720085) (lf 78074452541454) (lf 33538661720085) (lf 33538661720085)) (lf 119311441748167) (lf 3424537)) (node (node (lf 1237015) (lf 9372026939125384740892) (lf 1237015) (lf 1237015)) (node (lf 103366643826842) (lf 675618017215954958) (lf 103366643826842) (lf 103366643826842)) (lf 14832803997) (lf 3293511)) (node (node (lf 52228882882575) (lf 8043618184630142189620) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463588810818) (lf 6125057707475405668378) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 68727060930637) (lf 3449251)) (node (node (lf 8560118005452542083208) (lf 10805690382) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448519) (lf 13288505414) (lf 14027448519) (lf 14027448519)) (lf 1702428837122097210) (lf 1144001175226703902))) (node (node (node (lf 112161729937549) (lf 1144046255204073539) (lf 112161729937549) (lf 112161729937549)) (node (lf 65424633159703) (lf 801725405194502170) (lf 65424633159703) (lf 65424633159703)) (lf 5973401673) (lf 3473695)) (node (node (lf 10330573028833030774806) (lf 9297996769550045495326) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12684992669) (lf 135249460641806) (lf 12684992669) (lf 12684992669)) (lf 17114587355) (lf 3391829)) (node (node (lf 1319069) (lf 8043744288718243676218) (lf 1319069) (lf 1319069)) (node (lf 14430052551) (lf 882790197145141274) (lf 14430052551) (lf 14430052551)) (lf 111225898279995991730552880) (lf 3539327)) (node (node (lf 846773498580074636) (lf 10067386390) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 950382) (lf 7583965201) (lf 7583965201)) (lf 115457138711701987074490430) (lf 1144008871808360492))) (node (node (node (lf 113810124972175) (lf 5829873772398985314328) (lf 113810124972175) (lf 113810124972175)) (node (lf 9076653869361651826838) (lf 16509894774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16711885001) (lf 3457325)) (node (node (lf 102815008792731) (lf 9372026945722454507560) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 10334978068) (lf 12819325087) (lf 12819325087)) (lf 2105567) (lf 3539297)) (node (node (lf 12081004709) (lf 9372081009808703979598) (lf 12081004709) (lf 12081004709)) (node (lf 114912455598217) (lf 107763280150566) (lf 114912455598217) (lf 114912455598217)) (lf 66528440148023) (lf 954846689523687448)) (node (node (lf 7583703085) (lf 11946696754) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461395) (lf 108859436679238) (lf 119861130461395) (lf 119861130461395)) (lf 3187075) (lf 963869282075574307)))) (node (node (node (node (lf 1630375) (lf 1080973869248479299) (lf 1630375) (lf 1630375)) (node (lf 102266796671155) (lf 999457) (lf 102266796671155) (lf 102266796671155)) (lf 120960776315076) (lf 3457297)) (node (node (lf 7674566190327676371080) (lf 9297870667660967264284) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67624059232307) (lf 115458116829196) (lf 67624059232307) (lf 67624059232307)) (lf 6241869853) (lf 3506497)) (node (node (lf 990879889489084556) (lf 9372026947921477763116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105533) (lf 97866601611286) (lf 2105533) (lf 2105533)) (lf 1621357445551554600) (lf 3539313)) (node (node (lf 101716168335525) (lf 17248092268) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432077) (lf 108864805060676) (lf 14027432077) (lf 14027432077)) (lf 136905775456441) (lf 900806791725080606))) (node (node (node (lf 42334217674763) (lf 1117010363385823267) (lf 42334217674763) (lf 42334217674763)) (node (lf 101716973740197) (lf 1044913188003184654) (lf 101716973740197) (lf 101716973740197)) (lf 135804653068499) (lf 3162395)) (node (node (lf 47832447049751) (lf 6862963501421172195358) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 90169483231246) (lf 4094124061) (lf 4094124061)) (lf 1826911) (lf 3457353)) (node (node (lf 86441664369572614550765582) (lf 8043618185729653817398) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13691846853) (lf 9076545766473557393434) (lf 13691846853) (lf 13691846853)) (lf 1639378441600868396) (lf 3187075)) (node (node (lf 59926672416805) (lf 141296774529038) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972559) (lf 14093746258) (lf 14966972559) (lf 14966972559)) (lf 114852675792889672658288700) (lf 1080956277062393896))) (node (node (node (lf 25840603766799) (lf 1144052852273938467) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957911) (lf 882796795557085222) (lf 101717107957911) (lf 101717107957911)) (lf 8120901717) (lf 3309861)) (node (node (lf 7969822190145161576584) (lf 8043744273325080887326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341815) (lf 882783599672721422) (lf 4228341815) (lf 4228341815)) (lf 14967038111) (lf 3539287)) (node (node (lf 319523) (lf 9371927876426256826426) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 7231871364596804927524) (lf 48933166964805) (lf 48933166964805)) (lf 140753663295664) (lf 783705503086960656)) (node (node (lf 855780697969049742) (lf 88520753365014) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 999540) (lf 14027448465) (lf 14027448465)) (lf 140754602934462) (lf 918829986596020270))) (node (node (node (lf 13892968591) (lf 8043492068447412797464) (lf 13892968591) (lf 13892968591)) (node (lf 3825639449) (lf 945864782526431302) (lf 3825639449) (lf 3825639449)) (lf 67626206978131) (lf 3195187)) (node (node (lf 102265185861787) (lf 6862999537914772619308) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325175) (lf 13153894420) (lf 17114325175) (lf 17114325175)) (lf 2105565) (lf 3260771)) (node (node (lf 1324087979945549858) (lf 9372081014206750490710) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128107668906121) (lf 11140956198) (lf 128107668906121) (lf 128107668906121)) (lf 1684415537855774774) (lf 711654505380560924)) (node (node (lf 11879702701) (lf 17248583748) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 115456909082706) (lf 1744981) (lf 1744981)) (lf 3260675) (lf 927841584031490102)))) (node (node (node (node (lf 13490069641) (lf 963883575726948419) (lf 13490069641) (lf 13490069641)) (node (lf 12483739827) (lf 141300398391364) (lf 12483739827) (lf 12483739827)) (lf 65426781003847) (lf 3195157)) (node (node (lf 29139004497941) (lf 8043591149838238384156) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091634) (lf 135249326424076) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 6241755165) (lf 3227973)) (node (node (lf 1302559) (lf 9297996778346138517550) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 127553416003606) (lf 1450145) (lf 1450145)) (lf 132506789159081) (lf 3211639)) (node (node (lf 128104447402121) (lf 1157507577001721868) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 13154238532) (lf 114912724033677) (lf 114912724033677)) (lf 9445854497302006923448) (lf 954849988058570782))) (node (node (node (lf 42334217805837) (lf 1080983764853276739) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366241173668) (lf 97865662087188) (lf 103366241173668) (lf 103366241173668)) (lf 135804116164759) (lf 3391773)) (node (node (lf 1252047979033116695) (lf 9371729702649489375262) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107741) (lf 97866064740366) (lf 8389107741) (lf 8389107741)) (lf 6376054863) (lf 3457359)) (node (node (lf 8191210140627843104910) (lf 9371873831031705026614) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 127553684439066) (lf 47834058006599) (lf 47834058006599)) (lf 69826572574767) (lf 3391869)) (node (node (lf 11068532865974057410572) (lf 270356) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465225) (lf 14093860946) (lf 5436465225) (lf 5436465225)) (lf 17181941948) (lf 837764093187670060))) (node (node (node (lf 43432789794827) (lf 6862900443329807499280) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015642841239) (lf 11946491954) (lf 105015642841239) (lf 105015642841239)) (lf 8120901657) (lf 3260711)) (node (node (lf 50029859676187) (lf 9371927861033094037534) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 8560181040999756775438) (lf 4228309039) (lf 4228309039)) (lf 9371950412022486253726) (lf 3539291)) (node (node (lf 1315075283132653602) (lf 9372026963314640552008) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 12101532535098593321028) (lf 115459727441956) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 66528305913909) (lf 927820693310562320)) (node (node (lf 855780697969049742) (lf 891797397272313882) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948553) (lf 891820486546735172) (lf 16174948553) (lf 16174948553)) (lf 1056893) (lf 963865983540813870))) (node (node (node (lf 44531361898509) (lf 9371765728147973521432) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 78074720927756) (lf 8120639513) (lf 8120639513)) (lf 104576584825608357357961242) (lf 3391797)) (node (node (lf 119859250970779) (lf 7822230229749414133804) (lf 119859250970779) (lf 119859250970779)) (node (lf 516153) (lf 884756) (lf 516153) (lf 516153)) (lf 1777825) (lf 3211625)) (node (node (lf 12282306727) (lf 9372081028500401651824) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443753096) (lf 11141070886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140204310192311) (lf 918820090991370268)) (node (node (lf 11879686313) (lf 17248600134) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 135248118464622) (lf 46734814781461) (lf 46734814781461)) (lf 3326211) (lf 1144014369366392867))))) (node (node (node (node (node (lf 1368201) (lf 963872580610580538) (lf 1368201) (lf 1368201)) (node (lf 16174686353) (lf 2105452) (lf 16174686353) (lf 16174686353)) (lf 102762974726248130400518164) (lf 3514795)) (node (node (lf 79724190736521) (lf 6346391615862070296604) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 84671790792716) (lf 12416622761) (lf 12416622761)) (lf 122610245066907) (lf 3506491)) (node (node (lf 33537051025421) (lf 9297969755648862617644) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 108858899480596) (lf 1564857) (lf 1564857)) (lf 1908841) (lf 3285391)) (node (node (lf 31338833174565) (lf 141298385354790) (lf 31338833174565) (lf 31338833174565)) (node (lf 14631420108) (lf 115460666966066) (lf 14631420108) (lf 14631420108)) (lf 139654554370230) (lf 756691601501478942))) (node (node (node (lf 110512261243017) (lf 1135020364117164099) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412517) (lf 10805526636) (lf 64324987412517) (lf 64324987412517)) (lf 103367511432038939215151126) (lf 3277079)) (node (node (lf 1243039678521868309) (lf 9371864809538799108124) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 104466222637234) (lf 801718802353127438) (lf 104466222637234) (lf 104466222637234)) (lf 14832853149) (lf 3211591)) (node (node (lf 52228882915343) (lf 9372026949020989390894) (lf 52228882915343) (lf 52228882915343)) (node (lf 581699) (lf 10067329046) (lf 581699) (lf 581699)) (lf 136355079848104) (lf 3375481)) (node (node (lf 128104984289417) (lf 141296640294924) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028197523471) (lf 127556637229126) (lf 61028197523471) (lf 61028197523471)) (lf 69827243499579) (lf 1116979577060089886))) (node (node (node (lf 112711552966797) (lf 1135039055815114787) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 1107967980832997398) (lf 30239992635415) (lf 30239992635415)) (lf 9076798001593970114710) (lf 3359007)) (node (node (lf 963870386419859607) (lf 9371765731446508404766) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058221) (lf 9530343438) (lf 12685058221) (lf 12685058221)) (lf 8523603999) (lf 3277139)) (node (node (lf 270361) (lf 8043681238323460374586) (lf 270361) (lf 270361)) (node (lf 1468220762757849154) (lf 10335764506) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1648386740299874350) (lf 3408255)) (node (node (lf 96768634421388) (lf 17247928340) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436448785) (lf 950380) (lf 5436448785) (lf 5436448785)) (lf 69827243728991) (lf 1080958476085461027))) (node (node (node (lf 11745239183) (lf 9371864802941729341456) (lf 11745239183) (lf 11745239183)) (node (lf 135802505322663) (lf 1114220) (lf 135802505322663) (lf 135802505322663)) (lf 14564368585) (lf 3457321)) (node (node (lf 10404224882845128286218) (lf 8043618178033072422952) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341855) (lf 1044913187063660558) (lf 8523341855) (lf 8523341855)) (lf 1827037) (lf 3473761)) (node (node (lf 98967590600869) (lf 9372081008709192351820) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107132035271) (lf 135250937036836) (lf 128107132035271) (lf 128107132035271)) (lf 2023543) (lf 783709902542848024)) (node (node (lf 3288719377) (lf 11141128230) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157712302146) (lf 1044943973389238342) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 2105593) (lf 1135002771931029550)))) (node (node (node (node (lf 1630351) (lf 1135009369000796218) (lf 1630351) (lf 1630351)) (node (lf 1378133375302656034) (lf 950305) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 120960776315090) (lf 3244303)) (node (node (lf 97316510998665) (lf 7600770212876601507868) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622825) (lf 97865930522636) (lf 16711622825) (lf 16711622825)) (lf 6241869909) (lf 3408193)) (node (node (lf 85837127663781805736230924) (lf 9371864818334892130348) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 9076491721079005593622) (lf 1548473) (lf 1548473)) (lf 66527500509225) (lf 3457393)) (node (node (lf 10920940896786848227366) (lf 141300532838470) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12249052440094493409292) (lf 11946328114) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 113643749955258445145505848) (lf 819741997224189982))) (node (node (node (lf 1812062219) (lf 1080980466318344227) (lf 1812062219) (lf 1812062219)) (node (lf 64324987297813) (lf 9530572814) (lf 64324987297813) (lf 64324987297813)) (lf 135804250415315) (lf 3473689)) (node (node (lf 30238650343447) (lf 9372080982320913285148) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155454618) (lf 675618017618608142) (lf 104466155454618) (lf 104466155454618)) (lf 16980353229) (lf 3342663)) (node (node (lf 52231030431767) (lf 9371864822732938641460) (lf 52231030431767) (lf 52231030431767)) (node (lf 1459212463857246274) (lf 90170288537626) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 68727060930605) (lf 3473785)) (node (node (lf 8560118009301034123400) (lf 17248141326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448463) (lf 135253218738246) (lf 14027448463) (lf 14027448463)) (lf 1702429936633724986) (lf 1144001175226966046))) (node (node (node (lf 112161730035853) (lf 1135043453861691427) (lf 112161730035853) (lf 112161730035853)) (node (lf 93696104730989123407855654) (lf 11006967844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8120901719) (lf 3490079)) (node (node (lf 10330573028833030774804) (lf 9371783745845017919518) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091053) (lf 9530458126) (lf 16980091053) (lf 16980091053)) (lf 14967070879) (lf 3359063)) (node (node (lf 1319065) (lf 8855419042361449857082) (lf 1319065) (lf 1319065)) (node (lf 14430101703) (lf 8560181047596826542106) (lf 14430101703) (lf 14430101703)) (lf 111225898279994892218925104) (lf 711647908310794256)) (node (node (lf 26941189316623) (lf 17248206870) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 16509747310) (lf 14027448525) (lf 14027448525)) (lf 140754603131102) (lf 837765192699297838))) (node (node (node (lf 113811198713999) (lf 8043483061248158040088) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076653868811560468630) (lf 1114234) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14564270233) (lf 3359023)) (node (node (lf 120407194837147) (lf 9372080988917983051816) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 11006148628) (lf 17114325179) (lf 17114325179)) (lf 1826977) (lf 3162467)) (node (node (lf 1368103) (lf 9372026969911710318676) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 108862791794726) (lf 128107668906181) (lf 128107668906181)) (lf 69826975031351) (lf 963853888912646168)) (node (node (lf 3288670225) (lf 17248436274) (lf 3288670225) (lf 3288670225)) (node (lf 14363033811) (lf 1107994367904038982) (lf 14363033811) (lf 14363033811)) (lf 3195139) (lf 1116991671687872547)))) (node (node (node (node (lf 891803995751956616) (lf 1117002666804314179) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 102266796671155) (lf 1319034) (lf 102266796671155) (lf 102266796671155)) (lf 1761367) (lf 3490065)) (node (node (lf 7674638256168252850316) (lf 9371657643955939688476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450035) (lf 127552744914956) (lf 67624193450035) (lf 67624193450035)) (lf 6241820749) (lf 3522881)) (node (node (lf 990895282853224602) (lf 9372080991117006307372) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515697) (lf 107762206408726) (lf 1515697) (lf 1515697)) (lf 1621361843598065704) (lf 3178869)) (node (node (lf 92919941079177) (lf 17248092270) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 115461874925636) (lf 14832738501) (lf 14832738501)) (lf 1153058410315186392) (lf 918821190502735902))) (node (node (node (lf 24740957921293) (lf 1135024762163740707) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996995749) (lf 78074453327886) (lf 103915996995749) (lf 103915996995749)) (lf 122609976631447) (lf 3244315)) (node (node (lf 1252030385236410391) (lf 8043555122140730982430) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107765) (lf 91268994875406) (lf 8389107765) (lf 8389107765)) (lf 6376087639) (lf 3539273)) (node (node (lf 7010483411371519295630) (lf 9371783759039157452854) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14228717765) (lf 97866870046746) (lf 14228717765) (lf 14228717765)) (lf 1639371844329504812) (lf 3219847)) (node (node (lf 59927477723173) (lf 88520216494094) (lf 59927477723173) (lf 59927477723173)) (node (lf 999913480378695822) (lf 14093762642) (lf 999913480378695822) (lf 999913480378695822)) (lf 114852675792889672121417788) (lf 1116985074618228776))) (node (node (node (lf 43432789811215) (lf 1144052852273938499) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669491) (lf 891803994811842598) (lf 135802102669491) (lf 135802102669491)) (lf 5973385241) (lf 3326245)) (node (node (lf 972878685320454280) (lf 8855419026968287068190) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341807) (lf 882783600075374606) (lf 4228341807) (lf 4228341807)) (lf 17114587343) (lf 3359067)) (node (node (lf 417827) (lf 9298239979323086733370) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 97867541135396) (lf 57729259987013) (lf 57729259987013)) (lf 1153054011328954544) (lf 783705504496336912)) (node (node (lf 104465417232550) (lf 10335035418) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027432137) (lf 16509780086) (lf 14027432137) (lf 14027432137)) (lf 1153061708849987774) (lf 927837185984806947))) (node (node (node (lf 927837191354318991) (lf 6641602569237720039448) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639541) (lf 108860778856518) (lf 8120639541) (lf 8120639541)) (lf 67626341195859) (lf 3277107)) (node (node (lf 119857371906203) (lf 7379508371979579588652) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325167) (lf 13288128532) (lf 17114325167) (lf 17114325167)) (lf 1810593) (lf 3309923)) (node (node (lf 1324087980348203042) (lf 9298239996915272777818) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8560262142083443769540) (lf 11140972582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140204444672215) (lf 774704902311346204)) (node (node (lf 11879702697) (lf 13288128545) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 115456909099090) (lf 48933972369477) (lf 48933972369477)) (lf 3285391) (lf 954863182198259747)))) (node (node (node (node (lf 13490266249) (lf 981897974504865859) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 108862456561734) (lf 1482805) (lf 1482805)) (lf 47834326425623) (lf 3293461)) (node (node (lf 46731190542357) (lf 9371765730346996776988) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 9396240396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389369885) (lf 3260741)) (node (node (lf 17044242358287) (lf 9371783754641110941742) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 10067214358) (lf 2105521) (lf 2105521)) (lf 136904835670185) (lf 3252619)) (node (node (lf 97318121808009) (lf 9395511308) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 13154287684) (lf 121509793800333) (lf 121509793800333)) (lf 1153058409375531192) (lf 963857187447529502))) (node (node (node (lf 9887797112474236461066) (lf 1117012562409111587) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 103366442524836) (lf 693636815114158102) (lf 103366442524836) (lf 103366442524836)) (lf 8191327264458147414166) (lf 3440925)) (node (node (lf 100615985504407) (lf 6862999530218191224862) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 107761669537806) (lf 12685107381) (lf 12685107381)) (lf 8523604055) (lf 3539279)) (node (node (lf 8191210140627843072142) (lf 9371900852629469298742) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12027664488512367419458) (lf 10335649818) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 62129856700463) (lf 3416479)) (node (node (lf 90673421238059478307602444) (lf 1318932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965263) (lf 15570157672) (lf 7583965263) (lf 7583965263)) (lf 140754468700348) (lf 918828887084204067))) (node (node (node (lf 43433863536651) (lf 8043492064049366286352) (lf 43433863536651) (lf 43433863536651)) (node (lf 135802505322675) (lf 13154451524) (lf 135802505322675) (lf 135802505322675)) (lf 14564384981) (lf 3309863)) (node (node (lf 50029725442059) (lf 9372026940224896368670) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228309023) (lf 891790798793261070) (lf 4228309023) (lf 4228309023)) (lf 778329) (lf 3318163)) (node (node (lf 1315079681179164706) (lf 9372081006510169096264) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 114912455614661) (lf 127554355527716) (lf 114912455614661) (lf 114912455614661)) (lf 1675407239156768852) (lf 1080943082922860560)) (node (node (lf 104465350049934) (lf 141297579933722) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027399313) (lf 107759522381892) (lf 14027399313) (lf 14027399313)) (lf 1056889) (lf 981880382318731310))) (node (node (node (lf 10035244966473436872716) (lf 8043618169236979400728) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639157) (lf 7305550241306580729868) (lf 12416639157) (lf 12416639157)) (lf 12765696389844770185242) (lf 3424565)) (node (node (lf 1286173) (lf 7896017206044386557996) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 901140) (lf 516145) (lf 516145)) (lf 2105553) (lf 3178861)) (node (node (lf 12282355879) (lf 9372081032898448162936) (lf 12282355879) (lf 12282355879)) (node (lf 14698537165) (lf 7231925408891845099558) (lf 14698537165) (lf 14698537165)) (lf 139654621749462) (lf 927827290380328988)) (node (node (lf 11879686289) (lf 14093533217) (lf 11879686289) (lf 11879686289)) (lf 64327135158293) (lf 3350935) (lf 1144014369366499382))))))
set_option maxRecDepth 524288 in
private def p21014 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2884472c52f0392243a377c6ef0a09227e2f385e312ca17944b3831b062a156c11f892e90fb18f439f862a8e1f1814387486381ae2202386c31b062a08fa0e2c31f062a0712334c0ff036614bc01b8051134d14ae38886b48363003c222412f863e0c6c62140478bd2179c2f285e30bb213ec27a89451282250c0d88939079211642848c83008e242c0f6852f0a9e1c3430186b3025e0d721c8c159047d011e2f185e91282179c4a181b1127214242f2894506360c541c8855b1256011c49d852d144208fc0f8c5e90bce058c295412f86561052023c5e30bce250c640887d04fa051c0d8893908b217a44a083c903e200c40238045113e218c0f98c910c22184c30a86010c06181431e862d0d261b9c09780cc83e3178c2f389430bca25141c8855b1256320443e827d0bd225040d889390a1211641e484ff09ea0c7c18a83a1039a0cac0ac816306ba239435b81f10322182433443918bc6179c4a18c8110fa09f42f48941036224e42848459079217944a285d909fe13d451285910a5a1cbc49d86050d6a0d741c8832b074124f60d28168918f058c0e243918062178c2f489410bce250c0d889390a1211641e485d904fa164439586030722051c309889f0082218c0f98084872300c42f185e91282179c4a181b11272142422c85e5128a176464783910a5a218c022893a872317942f18945057a127c2f48941079a07cc0a485e71286176419085910e521cac30086030c7a184c372810d0102139406c812700a631dc46341b18bc6179c4a185e9128217944a2831f063624f4283850b11ca0e444ca81b10a5e242c0b1892b0ab626621c8c5e30bd225042f38943127a142c47285e5128a325c013802510fa218c0a383cd127e24ec24d852d187e00c404286110c021ae41c84c3f8bc617a44a085e5128a14b44d38039187d24fe2f185e91282179c4a1893d0a1623940128863004e21f464d8c9709fe13d449f83a10662320a61fcc3f113d24fe2f185e912820f342f3894308ba051c2f289450062021430886130c2a180430186050c7a19ac31686930dce0334097889f008e242c29782bb037904be05685e50bc625142ec84ed06420c3424f82bd09ca0434181812f01b204ec463493d927e24f464a8c92927f178c2f3894309f60c8418d827d1936322a49ec5e30bce250c49f85e5128a15644cc85e30bce250c49f84550bca25142ac85d90b221cac30186130bd2250449e852d127614bc48584ff09ea325c64883a106e2288a648c031008a218c0a48c90927b178c2f389430bd225042f289450bb22654510836906e2325c49e870d0c061cac64d8c99127e156422a8590993b305c3524c9b84f609f4472802710f932664ca8a2106e2324a49ec5e30bd225042ec84ff09ea13b42a783c5077e0f3449d893d10c60e8404383b6992f07c40f988e5004a218a64ac5e30bd225042f28945066224ec296899506e22882649c4fb09ea1052648c3cd010916e615b85b8991f0af424f85910b721ca4646c73f0e79322e06b887c99131954350c6df0d41321e2908a22990717942f189450bce320c4a146338c1218ca34dc5050d36321639a86ee990724fc2ac8a10990313ec190831b01a6001406b4c3f89ea0c8418a811a8d8f0fa42fac0010d8e1c1c2fa41778cb205da330c661187e0d1263fc31f061a004400581d498fb08bc0b04c7b8bc6135c28141a983fa058c0d44c6d87ae31b263cc4ed076d31de18684ed027931d60a6811698e713942e487430dc131c60a682c305d20c8a637c1f5039131b6198837898d7119c20745578bd20f742ab4c698bd2155a633c4a109460ce2632c68f0605318e2a5854498c318243764c5f8c061caa62ec4e50c7a1cfc3714c5b82f60752374c6070dd213923a1c7450e85189639b862498b306bc00a837a8c6f1c7c31b4c578a3e167a62ac14f18a613ec191467f821e08cc31f872d0cfd03460a780d0826f052c09b49e993de27b419149c393ca27a419149bf937e270c1914c53829e0352628c14b05da04da2e6c5db097e1732627c5db09861732626c5db0b99312e39f863c8e171cfc38547398e3e1ce2367c36306a11b263a286ce8bf71b242b285fb0e351bfe39a86fe989319640b946f18de21412623c65d0c4f1c1c31349698bd217942f1896d0a7a25a24d7c1d1135d1ab636f86ac988b17cc31b4c43800606ba2ffc5ff0cc131063308347187f17fc3574c3b865230ea2f8c1550be205da33bc6ad0dbe197a2fbc6770bee30f62fa800098770d1c1f486a78d4e1cdc3614c39805a17b6197869b0bda17ae2f58000984f055461346578bfe195a61bc39906710f9e19483e6981f000460781608c371cd430d4c2d82aa30b261ac6df0d911bd637a8504986714141f386f58dea30c638386c68cb3141432c87370de130be36486df0cf130b60e88176985706240ba4c1f82aa092433ac505183e08422f8c6590be219d41084c29820202aa613c2490421309637a850498471cd43294c21845214141078c1f8dea307638386768be71c7c2f94c1b803a026260cc5f30001305e39a869a982b179c2f184390afd304e0bb8c0d981a1962608c5050dee17e62fd85f90001303e32987350bd530362f885ef8bde0002605c6f118131cdc3534c078de61412602c43b07e5300e39b8658980305544f44bff82aa05da106c1570419) (ReplayFast.packedGroup 6 0xdf42948a0480e317a42f3818f00e2007c29085e90bc601c40018869031e007c4ae83cb001213fc63c83a50b7101c60c785e30bd221a4640888306ee01c40398983131e17a42f184ff09da0edc4cb83a712d501ce2f485e7001a14840974071831e181c2f185e910d2179c4bd8c81110609f422e81470bca25f42ec84f506420c6c18a88e50a0e126c029800b001a01cc4b583c100fe249c03888df098a01d417f81eb122a06a4498855b013a16444568727022e182c06c867c80eb178c2f385e912f63204441827d08ba051c01885d906360c3404086130576180c16f807480ff178c2f385e912f63204441827d08ba051c01885d906360c340f380810c260aec30182dd00eb1cac023858f0ace09b2039c49b001a014c0c788e50a0e178c2f48c81110621a40a3803100e601d446f892705c6079c03f82bb8bc6179c2f4897b04fa11740a385e512fa176418d86130c2a180c302872b0d261644181855b057624c40d489148937178c2f48c81110621a40c7837709f613fc1bc888118f20e960c785e30bd221a42f3897b1902220c22e8147006217944be85d912d6229c493805903ce26d44d88081074a185430283990dce010424d84e4914f0c7c1868c5a86ef17a42f185e709da0c8418f831b061a004c0078015027e06bc46f88a70a4225cc1a580b112d6015c4d4418f8bc617a44348c811106051c01888ed03de0ddc0e2818f0c06184c042807f0782014c4b5834b1101063e0f785e30bce17a44bd827d08ba051c2ec84ff09f618b4332872b019a02b4487837b0a0e063c2c7816f0ace234a487c5e90bc613b4190830d0696003c4b58983027e015c46f43778bc617a443488ed03de320444185e712f609f422e8147006217944be85d909fe13ec27a84ed06420c6c18a830d000600140048007005204fc46f890f010a184c301862d0e56033446980b1015e159c4b980470b1e163421f82690a0e15642ad837712de24c419883eb0426012c07e8116921f17a42f384ff09f60f1c02083990a460dda303c5e30bd221a42f3897b1902220c13e845d028e176427f84fb1256243c1e383c1079601044b5895d0696033c4c28631000a001c30389b90e620e64469892106ed24ae2f185e9063e0c340f381ef124e23b40bd898500060752490c5670a0e163a487c5e30bd221a42f3897b1902220c13e845d0062242e0a380cf010a23ae316872d0c2523a627f84fb063e0c6c0d7837b0389234e2f485e309f613b418d830d088a09b44b980b3008d229e2f485e309fe0c8418f834f001225ac04c8869113f015c4c148818bc617a427f831f0642026443484fb07960f1c4ae804107320de2340c7450d0121f6190831b09f6034a433cc5d0219218e20f89728e3b1cc4385c6eb0c6116e64fa89fd06ae2812087c2bd021d153e2ad85b886fb17a42f1837d0a12153a1bec5e90bc60df44ae468f8cd21b8233fc6050c2919f632381328cd31d143234611819e21f408742338e6e1c720dfc5e90bca178c0df823312f9153e28788ec86fb142c474433f8bca178c2f3897f0bd225f427f84fb06fa0ade4af8509132509de2f385e50bc625fc2b68974846714c448b41bf8bd2178c0df4231863e0c6c18a830d000e004462a41c58bd2179c29485e312f623b44ae850f132506fe29685331229010602085e30bd2258c2f28967037e14bc0e2890e83db0dc419a41bf8082227c512412b8c121862077c31f0082178c2f289670bd2258c18a81cd121e14bc50340ed867e01e660585048083179c2f189650bd2258c02088eb0a1628142f385e90a460106334803102b2178c2f389650bca259c2f489630bb201044ad83c90a1201e44878163125e156c643407983da14bc15d81bf0a9e1c2c33540418cd200c40ac85e30bca259c2f4896300820094433814903e60f3404286110c0219ac03c892f02c6243c29782bb037d01e62f18041004e220401288670bce25942f289670ab603b2020c5e30bce25942f289670bd2258c020855b125e058c07740418cd200c40ac85e70bc625942f2896709f60c8418d807910ce0104453804f093e0af40b1892f04ee04ac04e88628257051433f40418cd2178c2f289670bd2258c02080ef921e14bc4ca40798cd201e40778163009903be2f184fb06420c6c497886301db179c2f1896504ee17944b382b70bd2258c0f9814902b2176427a8321062a1174095809d114e045c34786010cfa1cf411880ed06061a44301872b046503b610485e30bca259c2ec890b11a603b4077894912c20a5c24985b49217178c18d830d05c60b7c490804702f631fc134468f8bce178c4b282770bb21ca4119c5910a0e2392095c5e70bc6259422e82770bca259c15b85e912c60f340f981490cd200c40ac85d909da0c8418682330cfa1804308862b0d1e0204065830300a602b4095813f11a519a618f8315039219a2472c4ff09f60c7c18d801f18b119a62f185e712ca17a44b186690a12256c28588eb1216219c2f2896709ea0c8418a890f0a5e269c01b88e4921713fc190831f004a026a472c11b114d19a648585e30bce17a427a8321062a046c45385230bc62394497890b0bca259c2f4896309fe0c8418f8163034a243c04d866910cd23962f385e312ca17944b3855b144a178c2f289670bd2258c18f831511c9242e18a831f0bc617a44b185e512ce)) (q (ReplayFast.packedGroup 6 0xc4c9401f874a17942f185e712fe011c27f84fb0a12142c4af88ef003e0dea1d2c00f02590dde2f485e7037f0d8c29040a18bca178c19084fb09ea0c6c18a823f01ae06fc20a8933110a271c0508970856f09ec0c841dd8bc61794190831b09f6035c44285e712fe011c15b899903ba261217fc39900950ade22e83cd03e60524284808506ba186434c86b68463178c2f28967008e14c45128a1d138a07762f285e309f613d41958405056d06fe2f285e30bce25fc27d84f506360c5411f8415126615744b8412d8bca178c2f3897f008e0c8427f84ed061a06fc4af850904620024002813f11c2077451189b313a204b417f8885003221ac02b83b712d90bfe0a185e50bc6179c4bf8459008e14241e485d909f613d4276827d016225d422285670b1e1cac39787310e5a1c4437586e50d6a18c4272835d019e100c19582b7882a25c20eec5e50bc613b41868231000e002427f831f05fe21ac1db81dd056d08c62f285e3064213fc276831f061a02644358231002a004c09f88e1130601540ee8928846308c42f185e509fe0c7c190809910d606fc2f485e709da0c3429483b718b60ade2f285e312da011c494853f080d08c62f185e5008e179c4bf82b7037f0ddc2f185e5046221ac4b681bf074a31fc203c5e50bc625b4494805913690e962f285e312da0e94118886b064213b4186813f113e23821d2c1bf008e0efc2f185e5046221ac0f981490bce25fc2ec832109da0c34002801f027e23bc470850b00ae1534041871306fb1bac30b4231864213fc18f8c1a837f17942f180470bce13ec276831f061a14fc49481dd046205fc0088015110a25142c081be86ef13fc276834b076d0bfe2f485e7064213fc18f8099003a006c29442bb83e60f3404042a98bce178c2bf41bf888a06fa13bc1b3009d043e2c281be8083043c02041e786ca0cd20dfc5e50bc609dc0df8974838b1bac32141bf8166274a033c06711562294072889680cf019c46780dd12a906ee19883a08363276c50c829913dd063e304865080cf038406d88dc808f17a42f184f506420c540338047023622b2087c1bf134d03be22a814504fa027c1be404781de06ec2f485e3008e25e4244818f015a17a42f184fb09da0c8418d830d0006002409f843f11be25cc05881e681df17a42f181bb031e011c4bc8489036217a42f1810f01de25ba087c5e30bce17a44bd831f061a0c5418d818f015a3154441827d08ba051404f82ff021d03be2f185e909fe0c7c1908067013621a40c780ad09f62604487803918da03ba0d8c5e30bd20c7c1868315063602b462a888309fe0c84033809b10d213ec27681c506ee264421f8863131d011e23981bb01fe03ec23981bb01b2063c05680ff0bd2178c27d84ed06420c6c18682bb01ee04fc06982a9110602744988213008e02cc4b985e70bc613ec276858103610aee18a830d054d0aa60c780ad0bd2178c27d83210636034c1d288828377063c05685e90bc613b4190830d0276237c0dd897901ba0aec44180af008e0e9404e893113be17942f185e912fa0c5418685a512b2084c15443a58bc6179c2f4897b04fa11742f2897d057a127c1c7c14506fb042c31e82ff8c0218ac06741bb831e02b42f185e909f60c8418d81e70376178c2f4830d09da063c05683210276237c27a80b112e60bfc4b783eb09150bfe04f89ba8577063c056887c8377178c2f4830d09da063c05683210276237c06d81bb12b1079e069888283770c5418682aa831f019c4d281bb0bc617a40338315063e063c0e68915037227820ddc5e30bd2063c0f386010e7a17944be849f0bce25ec2ec854f0e1a24c20c7c18f0576079c30086cd0bca178c2f4897d093e019c2f3897b09fe13d418f831503760e84195833112de156422a8407013e220c01381c902d106ee0208067063e0c5417f81bb134d0bfe03385e90bc60c7c18a803d071d06ee0e481be831f178c2f482ff06fa06ec498809d031d0e3e0e4891486fb0aec2f485e30bce25ec1be8529000a27420ddc2bb02b2079c300866b0bc617a40b18915000617942f185e912fa0af403384ff06420c7c04b8869006e07ac0dd42ff863e0c6c18a830d137d0aee2f485e303ce1804087896f130a0aec2f185e906420c6c27d80d71106027449884ff063e019c04d8869038a0e940b180371229043e2f185e909fe0c7c1908067013621a4366863d0bca25f424f81450bce25ec27a855908aa0e3c087840700720cac17f438f8bd2178c27d83210636027c1c743a580ce26021c7c0d711050aee2f185e909fe0c7c1908067013621a40f386010d7217944be849f05760cac198804100720f1c1c742bb8bc617a427f831f0642019c04d886909f613d41bc82bb00720bfe1d080ee8577004c4ce41e78bc617a40a285e712f618ac640888308ba09f4066418f9902220a097c5e70bc6098c2c041178e22199a03fc1470c2101d618180cd0d2201ce396862c80e31a44181406780e201cc00589cf0bc617a40388c81110601cc03288df00d225ac2628067124e0b8c0078003001a23a4283800b00a6179c4bd827d08ba051c01885e512fa176427a832106360c5418688d3015e159c023858f04d21c9c394860b0c02191c31e813301b2045c456849f01b6043c4ac809d042624c2039c5e30bce17a44bd84ff06420c7c04c801d0036) (q (ReplayFast.packedGroup 6 0x19fc3264933831205ca498c19702d124be117815e91a7234c107492b848224a610f8218924f060c39648dd91ba2832487c153121d1b4e369834692431ab41a14917801a075a48ac1d102e5244e01785f8921f1a6c19648ef8a422812476c53b124923a63048c2491cb055460348e1848e170246fc31f06360c5418689af1385237650c85c51425234e61783e6919f32741a148af895a0b0c08c48ad859a0722455c1fb0aa9229e00a81d8804f009c14680d6914b119c22f83508a6f152c3868536913f162c289489786a61492442c41d068d220e21083e491030fd423983f090fb105c435c3f507dd21a61fa856490c70c4418b823890ab092c1084745858e07d4191473f8492083239ec58b0ac1155e2ab8205066a1cee1ec8c688e6f11ac069473584021552396c21f02d51c1e124817503061c1a32ec6090cb91c1e383816a8df3108437c472b883a0d122abc557040a1ca610081688e4f11cc1f3440787b6101a390c2cb0b7d09be142859a84d709bc183826a8e3f0a3c2cd471986ba14ac330471786a60cd2388c36306691c3637f86ee8e131ab41a34707843e0832382c3d90aa91c0e1e985548a2b152c28a470181ee053408885028dfb0ffc1f246fb86e20cda37cc24d01791bde13e862c8deb09345ff46f38c9e0c0a354c6a90e451a1e32786868d271a4c330407980f20d12376c3f506711bae19b833508be12a428146e78a4a148414786e588c6166a371c3530dc30fd419b46df86ae0d1236dc58b0ac51b6635485048daf0d14369c6a707c91b4633c820c8d9b198435ec52b06b51ae61ed80988d6f199c339439f873e0ce234ec69d0cde14e235ac2c103911ace374874a8d5330d41f246998d12139224dc157184103be24c80ee88af115c24d40d5828e03520eec5dd03b91a5e2f38c56865f0c9419745918bbe16422c7c5df0b1d04360a2810c8217051408545c98bb617222e5c5db0b950cb6192832c8b1b177c2c6415d82a605721a0c32706810d16193834482bf054c0af408582920212040c1490101033e0a380ce8197051c06540cd828e03322dac5dd0b691a2634c86888c8b1a6432246958dd61b6a345c6eb0da5193e375864e80031a2c000467b8d1619ea314c68b0c51188634586208c3f1b7c30f46938e221af2338c7110ce119b6388866c8d231cb4368468f8e5a1aca346c73f0db11a1639f86848cfb1d1436b46758e0e1c6231cc7070c7119be38f87008c1b1c7c306466b8e6e1bf2333c7350e2d199639a86fa8a0b1bdc28244e58dda1392330c6e709c9194e37284e48ca31b8c27245fd8dc21392181c6950605124e3498302800317f4000447b8bba12ec2d0849308f50f9619483e487d30ca41f44131828604c2099c1430265020e0a48082841f055c107417582aa05d20b8c15502e105ce0aa8172868f0c9c1a34135828604d2201c5e3080508c62f2823086ef17941bb440782a2101a154c151055101060a780408c8f0b0463742bb82920aea321c15318f918f62338c6c83530a1c0d444f589ea25a204dc151013502560a880948133054404c409782a2025a08ac14d0229044e0a681128233053408c413f829604fa09dc14b027515562f485548aa717a42a940d7829e035a069c14f01a5167e2f3859e8b3b179c2ce459b8bce166a2ccc5e70b31165e2f385968273052c09c413d829604f22eac5e30ba9174e2f185d28ba3178c2e845cf8bc6173a2dfc5e50b7d16f62f285bc8b7717942dd43a582a20e92060c14f018118c639686648c5b0c0c2728c610d2d18ae34683028c330c0c34c869683bf055461541d983b20c240ef406383a20e9c031461783a61c2430ac7450cdd05de19381550c2a05dc1a34615864e055403c417789ea05da2ecc5e70bc616042bf8241082e1762301c1530c051846211834680c700bc031460f8b1615ca305c327068e15cc35586098e0e1c820b0c15302c1181e383873a8c0b16cc00f421182ae08421a1c3270685180e0b08505190a194a023c5e90bca011c4bb85a3129d18062eb86a888f711ec2e486db0dd61d2a2f9c5b30a0a16b439c86f28bb30c9c6208bfe8baf1c7c38245c182ae19d22dcc32702aa05da2dbc6f507d1161632c81748ab317142a3454f8e6e1c0a2a6c6f90a0913fe2d385a5003d13ee48685a3122513d62a0853f008d13b60aa8c4880c7047c03180010be6183a24dc145013e09e4067440783fe025a201c4cd0bad0e961f0820701310dde16885c0867f0f5c2518502864317842a642a987be025a118c4ab0b7d046e0a6811a83e307fc0e441dd857a16da060c0c105060102096c46109a20f44281410f89ca1a3c09a40d588a202c406540a180023114073404188ca034a00fc041025a000c2f285e309f6007c27a841512e20c8418d80d7110a0284457809f130902862f185e509f6007c27a841512e2179c4bf89990aba24cc050812d006213fc007833f06f2257c0f881dd122e21ac0218230808304b400185e50bc60c8427f831f062a026c43580d50392178c2f28967122e00ec02040d589fe007c27a83a0803f178c2f2831b025a002c001800d003e0ddc42a88570bd2179c18680d5048209b429185210552060c1a98417131e261c330817481ab178c2f28321063604b400584fb00060354442801f06ee179c4a2810f0bce178c27d84ed0b02111200fc12d003e) (ReplayFast.packedGroup 6 0x16fc0a8814b029a140403381b102ee219409780ed03d607cc27d8735129d03b60a688a109ee0c4c2df8953093e0af40a588cb098e0b9c0a7887f02a221942ed81410a020c7413a83030c321d343998c4d0ace147c4a78c690a0e03b44a88519128e0f2c22d862c81db053445084f7062616fc4a9849f0296232c263814f10fe054443288090bb61a5c0a0856908ba2534374859107960f042d9894701da252c1a48a1e8a3f050430c8715029e21fc0a8886509fa0c641e688eb0c5a141c22e859d12a109d60a588cb098e053c43f815110ca176c27e814104f209f413a88e712a224b4379894f079a2614283851f0642251c389845b0dd11bce280831d0a37146c634412f89ee0c4c2df814b029a019c0d881771142254c15e88cb098e0b9c0a888650bb6140418e8555129e14f40f983cd025e053c43f815110ca052c4658141063a0c2c0eb81db00a61bcc49a817911ce09e4041867f09251bce05782710de604d20d8c14b029a169c2d181b082ef052c0a685a102ee233237ec41d0df9264e2538c749323129c16640e98c6e03a203cc32706ae01e24c7c28908d6035a062c0c509aa04ea4c3c44d097a13924c2c28b0b3d260e017800093030554000497f89b6174a492c4a3066e0f5c492497d89120fca4bdc21b04fe08724bcc399070d25de204833692eb0ff41f3469b864a1a6a4b9c4af0b7525c660385d718c525b61948c328d0f0b6415086870265259e1b1852492c306e40ae4917922e0dfc4b78967001625b448b83a312c211cc61d841f139525be0a8814d009525b64b68967001e27e24b6c151029a245c1bf804a92d727e44b4c0091315245e0a8814d0706245c0258966922f05440a5831d0616245c03b4967934200ac4d6496586a6060c293496192c226b44b1c0031315258601789d909122802386c5b30e19257e08581310cd218ea4aec07300e1255e26382e7026517de2fb821080df0f5403741cb88f20fa20e3c1c70622072a475c1f3079a0c82223c27d08ba033447580828887111c27484429277136c09f484b9276087462882ed027a10dc425493b85e6228c48fc13d1097133c1f941c38382070c1564231859608c2414c41f07c91fa60ff81688faf055c3f48799800e2972331c6810cc51d6e17c84db02791d5625285be8e9f1d543cc891f0e9d1d563eb875500c21d6a3ebc055123e1f5a410c199051605aa3f4c15702aa2daa037c1f900de025a3f0c7e910521f842a08820905314f429d87d68fd320a4425853f0fd1214e2368469066d1a6617b8852853b0b6c34c829c924b1324157846108be0cda46fc4c911bd247e02c80570f1524762d98564908f12c408d481b895a046a143c16d050e05a20d1c1a302d5206622f84448f93162c3fd47c782d20b1c0b547bf833205a2298c53110321efc297881a8a631f1c298852d0f911f1e3e38533108d246e2c0858711df118c2cf47f389ae17523cbc2c300911da63cb87f3015e1da2429c4d70ba51fee3fd88350ade214a013c46f004d23b61ab832c91bf118418d48dd858603c463a4361872e0d8415748a385e6031426a813e908307f416082ac8eeb101419647458332149a380c11f02021dd2375c11f0ec91a5e18e815506160c6418989c3000e262a302c389065d17ce1ee85528be3135409c45e9817a0d1c31486ae8bcf0bb426780f302750b361668c748bcb15ec13745e388c616722ecc43d07dd16de1478696817f02fc069457d89a60bd42be85d28a070b3c2df44ff88e2034a27ac4710b3d0d0625184a907e10cfe027804b03fe026200fc01f0e890c8e00f86ea863f007c380431b803e0cfa096c01f02590c5600f8c70855f007c28142ad803e0c8a11ec2ad060a0aba11dc23d061e08ea186c1d10be106c645488da82ef03744514171805617e200fc01f140d04be48e891f0b42246a023c56507ce30d438d401f941a286449d8a19008e13fc2f485e70bca178c18f831b062a0c3400f88dd0afe160420b824102e214f427a8957054e04bc4e188df076605dc4fe4171803e23742f485e70bca0c7c18681b103ae05c449283a30a960d0447741b1803e06c446e43418bc6179c2bf831f06360c5418681d7138605c42ec834913f906c650c804709fe17a42f385e50bc60c541868581025e0904153891d12ae203c0bc854b0a46170450d417189ea23b2023c605008e179c2f1831f06360c54186857f0b0204bc20b82411802270c0bb89fd182a16dc50140479432179c2f1831f06360c5418682a7142216cc00f88dd13d215fc2c081570be606c4420841702ae28642a685050bfe1ab461a8171008e12241f48a0282e3090420b801f0bd2179c18f831b062a0c342a5853d0a762814291852103060d4c0b88341138627f40bc834911d921062f283291082122450145f38b66179440785f292b70cb4644815e92b30e8c1a14955873207b24a4c18302d522de1928c10916b131c1738c728d371a6c1974887910e22dc07088b48a2f060c28b469b82a61a6a2c2c1550b0925162c5854b1089250e192854c9153254c06d88a891d3308c0af457191d215c2491cc25183a08322dbc3290b6d23b600f85e90bca23b4491494182aa19646164605943223743028a1090cf0fd419640ed8ad203b201ec145057200f4433493f8262063c272493b8b6628422b8c5c50ae11c3638685389273)))) (q (q (ReplayFast.packedGroup 6 0x232e1fd8828918f0e3461c48c58372190a2fac157064e17d2353c8750d4e20a2339c61b0ce523061008c68917f0ffc41448bb844e089458048b587f623b2458cb7503722a320d7c1af02c9018e19380629153197c5ff44f5880a08bc27a48a1844a057a44ec02f1821226e1938912912b170c2a34893864e260a28ac1890a2922461fd822709e914760c4892e820f0fec08340e381c602f215dc2bb0a39223e0c48a58911b11e44b6488b84c6160a444c41f068d221e1fd83fd160117d62fa882890ff0d5c1968c9d10eb107c1a24865809201342588c7490bf0e2434d474195760fec55c46b980921ae4027471586ae28d2389c2bf04391c2e1f883f308be105237bc263030116b62d985ac8de730bc1f246d9946e001455646c782b615821cdc6af06890e561ca839a859b0b3402641098d8e042444480e11181042607281088d8f226c49680dd117d1ade1618c748cab139c27484148c6713cc27c84148c63133c09c46158506034a309c3ef0c260fca2dbc5b715520894568461389421052308c3a50a5117ee17b85d48bcb12942dd45b7844e08bc55345b58d6e1592083c22707ca041c3608c23182e0584299832e851f0a3c2cf457984c6086228fc41d06f9147632a815e8a0718540e944ff919e0cb227dc32d193a0d12209c46907dd104620984f1082113d60a98325184a153434d86750cae1594299816089c70adc2a644df801228ba263c18906ae256a259c5c30b0d0e6e1cd82ae888f0a6423c88d284ef03fc13b40ed828e03b21c8c15712450df619486d880eb051c03a437782ae1b1a01ec49d00790d861de89868643055c4c142fd86be0d82173c15318490b561928c188577054c2fc4177879e05da15bc327130106b619386108247117409141ab835a0c5c0d540bf850602fa092c2ef0249031617980c4856b11a44c2427985f225fa138c2f9127507ae23685b683d30a4427a41dd88c617920eac29109fd07361778402836312bc281419189660dda0bcc2bf047d05de27984f907a2103c199414f8bae196a097c265043104a60f48320824f07dc178817903a9049626685d4824709f42c7407588ba09f403a412182f2075a084c0db1139041e11385fb07c904163338564820710e41f940ed88ba1bda06fc5c50ae901c6057895e80cf052c0a680f913b2053403880df01ca052c070851f112603b418984f70b7e22540f58067144e28a4296853b111a0e0444740df80e2052c0a681031116037c3c886971821040e07684c680e304bc280831d00e215544a74071829e04bc43f807112a2117413e8177029a22840a888650296232c0a081f3079a04240828103020e242a084c14f10fe0544432814b119604940908446820b048c1e681f30c5a0c0c082810906fa1c2c15d811f0195048e0f98129024e048c181837d0e1606c2038c177025e053c43f814d11420544432814b119603b427e831902820c4c27b807104f209c447389350de615e44a78067079a16fc2cd85b71152159c4a3849f08b622d20bbc12f0296232c0a6831309ee177416a4071825e0b9c17e8177029e21fc0a688a102a221940a588cb01da13f418c8141062613dc18e830318ca01c41be82b5191a18c44a382b711ce16fc2cf88a90a0e146424f81dd0322253c0ac83cd0a5e0214486803103990ade09782e705fa05dc15b42e78296232c0a682e705be019c2bc893485fb053409788a10296232c18984f7057a0b562df88a8856f053c43f814d1142054443284fd02820c0c15a85b7128d0ad6385837d08b621d20bbc15110ca07bc0f988e70de6253a097c0ed02a2052c0a0814d025e13ec06d82b510be05dc26f84e308a2116c22e88d511a2236415b82d500ce0bf41c8861903de07cc458851d11ad0e4627e814b04f216dc45842fd89fa0c643a685c90ace166a16ac4fd063215dc2cd42b78296053416a82db118a15e40334177829613ec06d815110be0ad40978319028205341898177116207bc13c82fd00ce147c46b85e1079a16d416a88c50af2236428586331216021404e8613118218c41c882b68c6709e40f7814b029a0c4c18e8031006e040444380cf039a18bc0ac8117056d16d613c81ef060618cc1be871485fb04bc13c81510296036c42f81ef056a0504280831d0bb60b6c319830302020df404283cd0e8105de0a584fb01b6054442f812f01da05040a6831309ee1c4c2da82fd04e209f446288d90de6235c1e6857900ce22442b3857b11aa12fc2e4874b0dd216fc0bb489189fa09ba2bcc4fd0af209ba2dac4fb01b6052c2da82d705aa22ec4628179063a0c2c0eb45b589f6036c0a8814b10be140418e85b503e61d062aa88d68b6b13ec06d871302a2052c42f82b5025e13f40a08071060601cc1be887511a216d42db88d88b6b13ec06d814b025e054442f81410e260ad4038807306060df443a88d10a3a235c30c8741062613dc2df84fb056a036c076814b029a0c4c18e817711b607742da855b0a5e230446388868a3b140418e851d18d121d61e580cf0e2b04040424713829617842ef88d70de62362319c1ef12ba033a28fc501063a155227dc0ed029a052c44884c79336000c00289b7023e275213ac6d50c6603320f5c4ef06161752076c4ef0616175407641b185760404065417781b6127c46d412f829605340a7887501b621ba076c4f70626) (ReplayFast.packedGroup 6 0x8dc156825b043a0bb4175816309f214c422f83f1000e0e14456453182c613e434b886d0fae08dc156825b043a0bac17682ef10e6228c1f98007070a003404c874f158a2b343e48aca82c71a5c43687d7046e0ab412d821d05d60bb4177898707e60fbc30984a10eaa23bc1c286330302058c2ab853091df1a5c15784cb11dd14c63f085311789261e3eb869710da08dc156825b043a0bb400882eb002a21cc451844509d61344477c007115b003404c874f145d228e43687d70d2e098c2bc8581043a08dc17782ac90e7178c2bc82b511de0fba437c2eb0301178e2ce85e30825151e1d385468f4b162c3d244038ba6100c26983f290db1f5c1298219046a216e0a98859800e293a40dc46508d60fba38ec58b10691ade177821c8d1b16044d7846388c6261231ac54b1769188e2c587708afb21040b6437394c60554164c00716e109a622f84ab055d083619a8410840f1244328868d08fd050610d826882330ba4136404380860462079c57f04d903c61f082068033006406240e783fa22b2052c4ad081d006600c89ff048226f44c386230c36029c1ff8a0e803300644f580a5137a08a450740a5848200644f589bd028e051410680a4816f0b2408d4019937a090400c821f0e3a187431281470286001405b89c8818b00144e4408d8592206a00cc1450286086c149801913ae030407386350c36023435b84a710dd030601780bb800626aa046c9bd003202ec062808c817726f40a38145028621b4060808d87de0fd405340198436051c0a281490286285405d808d01e621b400c885a811b051c0a281410292050c1f983f10afa030422f885910da0dcc45184d50956023415740bb937a086c00289c9028e050c12080f107e60fc420b83f50176188c438c61b014d21be25683f086e7051c0a2886f10e2168443941a7865217e2049c093034e0dcc01447ad823e1e3c3d2856b0f5926c61f98437086a09b23fec23504ae0862063c98f018d18ce1c986328ff71fec2b4856d0ff926be13185868b4720dc41c85a3100926a6179821c896312b463a4119896204624d3c31118e9081e10380968edf1dbc3fc80af0f3d2696236859680d3012c1ea8069067d15de4a8857706d2294a4cec4a108be1324157472d8e5a0cda4cdc22515e11cb619c88df07e118de1cc833487f32e740e88b6c87ef05540158636856707445c642978e6a1492110c155129a1412071c0e3064a1962071c0e302de0554396841f119e2d9420f8247064a05542a683910de20acc2e0837d0c5217fc1118221044a302414b83f907ee02f44c38bff02ea0d1c1a281e5077a13144e0862c9333000c51d4997844a28ea031c15500c5253619385f892930f744554925924a0ce2496c02b15951cb639688db96de232e0048a52912f2d6c446c009149d1cb6396800f0012055c1928a2f11b629a2396c72d0e83000c530472d82ae0c9456088db175503ae0048a6881c703ac20f815700f2038a083c02f1589038e0718107000e29922fac00f156d138e0ab892c86d306941b48526888f0f7439a410781c6041c003819914d60fec2238a6e820f03ac20f84e314d6299c0838a4e89c7001c071c0eb083e1cb427183fb119617d436186cb01c6294a271c32516f2107c0ab84e28e5b1cb407540e38c4a19ec12380e28e5b1cb420f83fb119617d436186cb005e189433d80e3048e08460018ab681c7038c108472d883e0c945bc800302ae091c4a48aca8d0f06940b540eb8d0e0ff4582868701d60054075829908f20fec0ab8325001a18e457040eb864a0a64470847907f60f8c5c0800f0e8200bc07546878d0e055c1928bb1001e25342a6468782ae2232223c72d088d15262a486868e7f318c30083428e0f1aac3578c1d0bfe1c1a105c41d04151a1e6048c030686225c0b942b3848e055c20f8c250a0a30442e083910c4e1ab415980bd1112131402e86868de706245ad420b8de60f9436186cb180619ec105873e924f162429340a7828a029a105c21f0416249a053c147014d1bce20e86f3184d26560b5816d032a070a4c3c143028e02da4c0c3d912b917762ed85dd0b5525fe26985fa8df318a42ff86f892bf149c4aec2050aa9256e20e83e489c7138c1238c250b82189c0714953805a2a5a101c2030131254626985ce929f055458948978306225a2a4c5490a8919ce1248c2c8c6f303461645f780562a12106c67304190dde0ab85f685ab0a645e540eb82ae0c9416a8c3d06ee18dc60e80ea929b0c8456746c98d9210a24a5c4d30ba924d61258934929300bc08f8949187918e6017811f0c7230f23f9c7f30afd1be637c86f500b600024a4c6270179037e612860901bd251e256833e927708a448e4927929205d232cc1570cb2091c1c8892702e922760aa889c926b2c3c1238b34925b091c60949238cce1b6a476c153031223b2489c1891141231e19288c6921b0afc11c45f7848e17da433c35310cd242e114839091db303448a48d782a6235a473c153116d03fe07f80aa8bdb0c941c6802b0bd9021e043804a81d703ac05a82108c7318e407546a98d52183a46dc65911b3091c61646938d260ea246bc3251139235614c8bb08fe7160c17ac2f50fe50f9e1ff83e691a70a142cf48d18bc2177c28948cf87f60df238ec145028e0292091c1230e3a0332466c3fb080a2be244ac8950b0d)) (q (ReplayFast.packedGroup 6 0x5aa106c195046a05aa0ffc1cd04c20834233845f08d61d1400a8583000e00440148a6d01260be41ba8b23163207fc58e4375805210843b7420d84c200a41f1840f09e612a41068015000e07343eb837306f509860e687d70d2e0984127821484c307343eb8697046e0ab40c9816904b7007c0c041cd80521f5c120826104c6096c59281cd16462c741ba841d002a2c6212dc7d704c600a412d8421083e00545d7425b800e07343eb8263048229ac536837514c9073642d825b033207342914375850600a41ff86a884b71f5c131826104820a0c01481530b12096c5b38b11084215cc3918c3507ca0ffc5b2425b8fae098c12985990b3606642368525039b05ac3eb825b04a61a5c11b81cc86e706643e4428382aa2bc40038a3a83ff107438e41cd8e520ab20b1c82d002a110a089c8530b39024e3fd855680531f5c0aa815302c62d4c014823516f2086414287fd16f6024c5b9858b0226213c5ba85b316f9044e01487d702aa054c0b18b53046a086414282830ffa2dec0498b7316f2162c3b887ef03221e0404e8af08053100c1ba815502a6058c5a987d706e6253c0898219043a087c11b8b7913862bc431981cd16da101401483f107de1fdc3b685e709f602bc2f1402982c605545bc8af116da10140498b7306e61954014835308ce0cb4309869f09f619d436d8b7a8053058c0aa809316e6054c5a98a53033e000c0148ab7027e07e40048b6f06ae13fa0e6c15502c61f5c0a98b5306e6086411b821d039a0fcc1f78c67081207fc34b82af090e0aaa0e6c15502c62bc45bc821f01262dcc1b98697082e0734396840b08121da41a9833114a6079c1b68b6f055e0d1421a86a512462dea089c16306ea05540a98b530fae0dcc34b826d0e02044c1f983f1136210bc1fa84fb16da102c3b282af046e270c0ffc74f02aa0db4529411382aa058c1ba826d15e20dcc34b811307d624945b684fb080a2de2089c15502c60dd43808af1129e054c5a987d706e61a5c1f784a10dd610243b2823713861da4529836d033e0abc0b484870996133c0ff81c3003e01dc089476982aa058c0a98b530e9f1d3c529476582aa054c0b18b5306ea1f5c34b824f04351d3e0cf87e900511bae3eb837307de12840aa816306ea1c04578894f02a62d4c309865508ce1bac11b82131386294c0cf8003005204fc04780b701ea044a375c163129e1f5c10d85e706e605540b18b7909121f5c10d809302aa054c0b18b530e9e0c4416086eb02ca310c55b474f8fae086c1ba82aa89f705540b1809316e60dcc20b843916de0d5c27d47018c660dca375c15502c61f5c16282a316fa2cc408f8b750b661ea21bac37306ea206c319800501ad0dd60aa816306ea198e4a78623800a294a1bac15502c61fe41ba460b85da26a2089c15502c62a3455b83730fae2cc442581130e010dd61ba816302aa2adc04987d706e62de43058b311096047c2f1825f043a1e3c17780b30f3e10bc2cf85808bc705540b1809316e60dcc5bd85e30f49182e3eb8373054a0874179848901f90dd60aa816301262dcc3eb837306ea0a9410e825f16f22dec2f1862286eb058c0aa8ab706e61f5c598884b0dd5024e0aa816314a61f5c1b98093043a09040aa815302c62d4c10d8237046a1a5c0d2893d001200140018b6f129e18cc55b8375005207fc156825f16f6108c33189270c15198e0aa83a716ed13fe3c987d100c213fa1bac16302aa00245b7837316f22bc41a9837506e2184c5b68417039a13ea319c81b01a5024e0b18093129e100e002815502c6294a0e6c16306e61a5c0aa83f5080a1cb45b6409386e60734049841707e6100c2bec1250b0d100e0e687d702aa054c0b18b530ffa1a5c12f8213049f15f40b541cd8fae0dcc049841707de0fcc0aa815302c62d4c5bd81cd049e08d410986330ff5024e0aa815302c62d4c3eb83730126159c12782350426100c1f983ef039a155c319c4690b35100e0aa81630fae054c5a9824f042608dc11a8567015a0dcc34b86e50082100c52983690c660ab415282ed16621eb4436463382aa054c5a9893d034207fc0fa802906ea000c2228ab709a213543a7440385de100a127c567015a05540a9816316a61f5c10c82e904da0636140816a812705540a9816316a61f5c04982130d0e294a049c15502a6058c5a983730fae086411b8b7901260fcc3aa8b7d106e16cc5ba409382c605543eb837302a62d4c5bd87fd0a0e02b40208633031a10d421780930ff204fa049c16302aa1f5c0a98b5316f61ff4529816302aa054c5a987d706e6086411b89c30d2e024c49e82af03860d045ba8a8d0ed207b41c68b6c831b05540b187d702a62bc40ab82d3054a0bb41758b3110da047c3b2878f0f161e1c06481e5031a198c127486d82aa058c41ccab70ff3000c529463382aa058c0a98b53033b0694529416382a6058c3198199033a293a389c2630e2615e2319c85b0fae1fe4436869702d21f1c0b582ad003e080437b81810a4a18cc29147f984b61f26437821c8c6711b4137416386e6216c00387d702c6064c31981f50dee00441008309002a1f223f0c4cd07e51f2653484030fc20e142b5463382c6064c0b4456b87e60fc422f84d10889155e41a87f90ad620e2298c4450c25058e0b187d70432086c34b886d05d20ab4160817d02c9058e43687d70d2e) (q (ReplayFast.packedGroup 6 0x27644f9832501d217ac189830b055626b40338473022d03a607489f281eb047c2e287ae81d305340a8804b05260a9c0a5814d01ea0fdc4f2832513b20a4c089821d04c6019c10d821f122e11cc2f5831906260c7418589bf13420404277800f135a047c07481fa89df14dc27e84ef088a0fbc1fa859c87ef25bc149821d04820c944b189a1135a0fdc504411380ce13bc0a5814d09ee044a153c31306160a9c0a5814d01ea0c4c18582a713da019c48b84730bd60c64189831d061627cc50b89d9064a0a6408b8377135a00344e145ef8cae063201fc03f0c1a07ea2f6c4890ab517ae29b89ca8bcf300c0aa45e3805a02ca280c02f034d024e28084f701260e822d1c6ab0c12183a2cecc290c36084a2ccc0b30cbd00062398329000115de05988a88ae70a4c10e457198120552049c151029a024c025400180020fa22b6c0b30da1156e0a5814d01ed0e6e193839a8aaf0d8c19b400180021b2a1cdc001073515360cc81808a73183c304818a8a6f00144c54171894215fa014c02902e1069e01481a68a3f00a428f45058052233a27fc0290df1037e01480de89f700a445b449f8052250a245c029118d110e01485ec87cb00a44c1437d8052303a1bdc02911350dd60148892863f00a44a64079805201e217cc0290e190af60148c10853b00a44b64283805225c2138c02906f90986014857084b700a429b424f805217ba109c0290bd507ee0148c1883c300a461e418d805215320c5c029184905de01486ee82c700a46034157805214120aac0290de100060148000814300a40504153874e0d1a08bc0290c71044e07a848a816700a42fc409389fa13bc0a583130a020c2c1c18067063e0aaa014c15502a61f5c0b18b53012600a411a818c8053024c120815502c600a40598b7b022e044c1fa817716de10741f286d30d86302411983450ae615d41a98459077a130c19a8389095207ec0b1815516f2170c01483e50d82199c30d86c50cde024c4f189e705061f5c0ab8b750316087c10987210156159440285a3057a127c14e418b82aa054c0b18b5302da1fb40d9855b0a7105de08b84fb02aa054c0b18b53022e02cc5bd802907c62de40c5858b16e60d8c0fd852706a214840d081770aa9062e0aa8163022e02cc5bd8029031607ec17c88348317058c0aa8113022e024c141802907c61f5c2338c6b06ca035c63384ad09561dc441f8781109e02743f78213101a16945be4113822e058c0aa80b316f60a0c014833706a6062c5b7836316e6044c5bc83ff06f5062e0aa8163050600a420e83450d5630c437e8b78822f02cc1ba800904b502ce05981630fae024c132825f02aa054c5a98697049e0502059c1630fae024c132825f02aa054c5a98237138602cc46d80290506058c0aa815316a62de41ff894f0d4e0d4c19b87370e9d02ce059816302aa024c3eb825f02a62d4c11b89c303c200a41418b7907fe09944a7856707c62db4208883104b6067c3d9827b0316045c004872f16de1a9c43f83550b1d096e0b1815514a502ce014828302c605543eb8b7907fe087c0498265129e16242b1871b186a22fc46d409382aa058c1418029012616240598b6f16f20ffc13082710e3630d445f8662816705540b18283005202cc1ff8b788167110c049858902c60a0c01483e30fae13ec20887f7105a086410f82710e36187c05480b304b513ee0aa815302c62d4c01483e310a612840e6c337039a0cd2250c85303d60d8c4c2816a8887024c2c48029082e0f94360866704c209c60aa8163043e158c5bc409382aa054c0b18b53050600a41f187d701262de41ff82710b06160420b83e50d82305c22182ef09422db42088577065a20c410c8b730a1e08d411b8a530f66067c4e144a182c605540fd836514a5110e10e87d684e3058c0aa8b6f00520a0c0b1815516f20ffc049815316a6160c20b83e50d861b046048c17068a0d4c0fd8b6d116a09c2201c58106d30bbc155409382aa058c0498b7b06ea294c0aa816302a62d4c201836916e5100e141802902aa058c5b683fd07c62de4208837b8b1620c21bac283005205540b18b6d07fa2dec1f18b6f083a294c2088005088620b217cc42104b5024e0aa815302c62d4c5bd82830052098410f8b7907fe024c5b7841d0dfa1b0c3608c090cce0d1436d835304e32dcc0ce8526812700a4141816302aa09845bc83ff043e2dec049841703f60f941b186c112462dca049c16302aa09845bd809304e20d8c17c42718012058c19b898f0026003c4a7827106e907ee01483e3066e07ec19a42f982c605545bd828300522dcc5bc83ff04c2087c36d871b186a0f9437e842116de096e009894e83ff0a34020416382a6058c42c41fb88be0736254840e82c707fc14180290fae083412d82f902c60ffc0038a6a82c7001c008837b0fae073410680d10eda20c43fb802907c6058c34b87d7046e073410682ad03261ecc41887f70b02003437b8271003e07ec3ce87bf105e02bc2858b1c86f720c40e687d706f61adc2c0437b839a1fdc01483e302c729b42b6816286e70ffc535425b84b60be60e6826184321f5a12dc1cd0fae1a5c11b825b0332064c2cc868d0d6e0ab212dc1cd04b616642cd84f908da0604455852484b71f5c0e686970dee0874175801f02d107fe0e687d70d2e08340ff84690b3e06643df837304b6) (ReplayFast.packedGroup 6 0x18f447980db05b20274038406f896a23d426a84c911660424028c2d90265009e187846f00dd008e16882cf0596226416288f5061e0ac4188830509ce13c425784ab094a23e448080e1016a18fc32080730cfe008c037889911fa21dc013804f0135009e012845711c5008e44c88f9004623d4480805110c200e454185a700f5008e04e80d7004e008c471886100720f1c0f78084816b04340858039013a2184037c02301ad010605a82cf0596010404f88fb058a23d416c82d11132036c0a282b10c92193c625874b021a042c09e80d311ee03b40a684af095623e447e803900de2182076c46708de0272069c0b5059e0b2c1688899031e01042ef814506221164064c4e50792071205ac2cf0596010404f88fb058a23d416c82d11132036c24684e10932125447e890109960c640a688ff08d621dc058827d0262192c03985f880830b3c16282cb11ea0b64168889901b60c1427584f90082127424a88f9120207ec1ed83d9079e23dc430890311f6142402b81330c9a1c3c475853b00f71754484404187720b3c16282cb11ea0b4444c80db0bbe051418785b1016a01ec33485fd08b2113c22e88f711fe21dc1eb804101e223e203dc3b909e623d416c80db0bbe0514099807b1896194422c844f11ee23fc09683df11f6015c430407b91ea0b6406d813302620ee405a83f50bbe1eec158810d021600ac06880b310ee1c6c076845d019213bc03d873110c20f841ef890311ee14242b28590816b23d406d85df028a0ac447e84550ca21394625818f0216034404e409f859e0b1416588f505b20b4444c80db0bbe0514158831101a623fc05a809f0c76312c334867d0266014c02b88610132049c47e845501de194443b83bd004623da093c2cf058a0b2c47a82d11132036c18c82691202134c087c9090b4e11fa05ac2cb059e034c47f82d11132126405a845f11f9027e16582cf01a623fc16288f505b20b4444c80db0bbe051418782b10216027c47e809d08aa010406880ad00de043c430409f85960b3c06988ff058a23d416c82d11132036c2ef830f056212ac18c845f04d224042698909013e117443b8041015a10dc093409f859e0b1416588f50b4e0b64168889901b60ac4188809f03aa172a069c2cf058a0b2c47a82d905a2226406d85df028a0c3c1588311089e09ec3248669031e312c148810d06c217f401888f707820efc1dd8861120623e404d80d3095e06ea148c311061e0b2c16782d111320b1447a80db05b209ec3258691089e0c1424c88fd016a13a4235846710ee23dc058833d0852159c2b485d3121102d616782cb05a2226424a8901091a02d40a6427b889e177c0a281330262014c02b80ad0162218443b80990042008c47188f70a1e0ef419e835b0a56198424c873711f9027e0a287470e96312c32786e9021a04cc1e0803100a6027a05ac2cf058a0b2c47a82d905a2226406d84c9099a23fc484856904f6313c3a5864f026202b405a80b111e6185443b427b859e0b2c18881d58a7607162aa8902827b12d426b84cb09a2242448088ff0b4e15a42e441278262192462586690bbe0514086840d024e17f422c845d11ee21dc19880d711f2008c01c8860824f0ef41dd88f7066223e2078c0ad059e0b1416588f505b204c43248c4b031e19a427c83b909e60b4444c814505621274086803910c20f841ef83d5120623dc47d85e106c217f447f845908b6241443b8291087a103a051c0db01c222cc48084cf027901be158864918960434018818f0cd20b3c16580a307ea0274187831100de035c01188f708a6049c27285e11206000c0784127859e0b2c18883b907860f2447c890301a712bc39d86fb074101be27c847108de119404d890511ee23fc01085df11c60d8413d88fb0c5601bc0f288f081a323d416c80db02860c3c1588311026204cc056805301a603440ea804109f21124237890511fe23dc2ef80b511e6049c4308021012e238c018827b0a1e043431f81c50c8a317c18183610b1e079447d85670ad223c434c8908824f177c02988f505b2036c0a182b100aa0f2c47886511896043403d862d04f6049c471466387861944625810d006200e404fc09710c1027604e8877013e23f204ec0a3013a21e2087c1430782015c262810e85db0bb409f463989520f5c0a6429188e20a442cd46338ade1722277c14708ba1ba21e6c3cd09dd18365ad8ba903722a4a304cba71752152c5d545f9816203322f6c43507e517ae0e88ace8ae30c9c2b8872a8b3b0a64537455b8ae20d0a29bcb8317460a6459c44fd919a2e5c1ff8af489f7221c5cf420789720eec10344f781ba2d22277c1f301050fde26784d507e50e565ff8c4701790c8e4cb8a71045e28f218ec36b06690c6e00083ee82e705cc33b8346800300043964269800209a218cc00113390c4e0008994861700041ca41c38002070a17fc00111bd0bf60008924855f000442042ad80020bf200fc001003d0a9e000832283f7000418d412d800204b20a8c00118f5053600082ae82970004156411784ca0872074c32500cf0cbc60b81768003019c2f68a0112d617ac20f8117000203a208bc91701d1044e059867910a903a62ad806792d227e44ec8327057a019c0a6815105fe03a2049c5711111019e049806681d300b44d0406793e6052c0a6806701ee245c27d406792c6))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c15e41458ade05120f2c33d077a0ea20eac5db05ca12fc31641c5831229920ddc1d1155506864318166830313f427d8bb8828b0b842e64141825a0cd209ec393029904d61ab8774826726944bb859682630ca40bb412b83a20a0a049c3290125049e1938156821f160c2c082ef129504361c681b90d3a0cba085c4330183102c0a6407b80f61b6a026c04b1322013205dc157074e1c22053c35700fe1b7a050c58307de0ad410c403f9312006400489f68033262405083a3003200fc4f880b913fe03044eb80bb070e0e241f883f5065e1a8c31080a7137902ee05c848913fd02864de80bb00320c9c05c89ff005e275c24481570d5a187c1a380a7082e0fd41f64019864e049c4e48019082e043200cc98900320c9c05c89ff028a050c4be89d7142a042c4f58573014104360a381430219042e0a281430532028201fc10b064e04ac4cf810f135600ac19c8389028a052401f412b821630da087c0031311042e05c89ff137a0fd44c48327000626ac053810b0c3a00ac0178c09133e275c2448074821721c410940c5890e17b205cc147024e27240628143021e27dc05c86270d5621d41a986250d86042c4f886e11051049e0028988818b262408789f7083e0312087c0091311042e4de810b0c42127a086c24f0c4a02e2085c3fd014d042630780bd0c521c9207cc3570ab503c60ca8259030103be1d3873e81db1ff40e140e18296070c0d0816881a3034417b820d0baa252c2e884e911161efc2cf40d7802a03560038a6081a718041a340d185ee08340e18647003e085c13185d0810310e43094051810224e402840cf88da166a065c4d1054d0326174816d02d60a0415740bf8316181c2d640b587e20fbc240842f0299028e244839907260e5c204814d013a027e26a897c813b03f407b82c3108d026e244809b06620d341f6409b87260e5c19b8409029a10cc1d88350812f096413381c2810b1a443a4408381ee0bb407d407f882e21ac196407d8ac601ee333817680eb25e41cc83a30e2e0d0a038c4bf0c6500761ef801d013101be16f84c5026901b6182831103b501ae63781f5060a076a032c1f9012d010620583388067130c1de86e8804f0dbc19b4023804613cc2dd4023859e0b2c1688899004612542f2890080470b3c1658027006624242dd802700820b3c165802311ee0b4444c82c511ea0ac418884af0956129447c88fd1202114c1e1814501c2169c10384bb0cc623ec27280530c8a063c028810d116600e4036886080830b2c16785db121200ce18285d4804f0b2c16782c511ea0b4444c8071096a008c47b814505620c440138861006622cc16c80410e9a019406482cb059e0b1447a82d1113201c427484e711ee176c4848151099a134c47d80f911fe0cf41a889dc80cb13a425a82cf058a0b2c47a830f08b2113448288ff0b3613242698567120224242d385c880830ac41888645031e0434028803100a6025a019c071028a0102013c2cb059e0b1447a82d1113201c401188f7028a0ac41e5802710ee116c01988b30083133c26d84d909aa240448488fb11fe169c2ed82db06c21a24150403389d212d427382d90066015c47d815109a2242447f85db016224fa019c1330c9a19a433f85fd0602020a013c2d1059e0b2c44c82c511ea008c47b83cb096a0514188803311660344013864d008219fc48283cd0106240c0f7851b11c500ce27484b5099e136c26a80bf1202242447f88f30b4e176c16d844d0d6618ca013c3cb09d212d4273814500ae034447d866902a2134448488ff0bb611342fe402385620b2c16782c511ea0b4444c81450046009c4308065029a01c4035810d006601bc25a831100f6242426d88b305b204cc326867f00e901ee15882cb059e0b1447a82d111320514011802710c201940a6807100d60434019803911f201bc25a85db00f6133c26582ff116623ec47f8957013e0f043268669120a17f433f8451079a21dc481851903d101ee15882cb059e0b1447a82d111320514011802710c201940a6807100d60434019806f096a24042d3847f059e0b2c18886dd025601d61e681c480df053425a87bb00fa01bc45984cf09b61354480890911fe0b6c2d3847f0dba1a54344874b053e18cc2b6406f829a12d416c805711f604b40a884cb11fe242448085db0b4e11fc36e867d0d2a063c2fe874b0262106c2e4406b91ea22640a68071096a18ec3a186690cfa01ac03788b305b2015c09888fb025a054426588ff121224042d385c9084211f2037c4b5099e136c087890080d718ec33e86690e86191447a889900e212d40a2806f11fe014445984cf09b61364480890911f6176c16d85a70b920f0423e841909c9019616582cf004e218401182d111320b1447a82b106220c14274844908da118423780ed120a23fc43b827d00ca014c03f80cf006200e431788f90cfe0f344818c6906de0e82032c065021618fc03980cb01aa02b409f88b280cb0364051402785a20b3c1658899058a23d41588311060a009c43b806509d2112423680ed120a09f42ef838f00fe036406d8031014622cc04d806b0276009447880ad11c60b5c0f2807480e3036c07088b3099e2402032c31100ca026c00182a880cb0074011814d096a0b2c167802710ee0b4444c82c511ea0c3c1588311060a0264005800d00ca003c02781411166) (ReplayFast.packedGroup 6 0x6c60d885bf059605b20e4c5c306522ed42f283c7013b0ca404e8a7a83570ab41a84191960e2c2c2d98b08831f0004180838307e5014e0298b84827b218c16381c8826704cc16783f2826710241f74101864e2b8c56f8a7f15662b8408085b30f05048610b87f2804f009c20c40dd82160ca40d580dd14f1042e1948a7a81bb0ca4528854b111e1ed2065c16d050e2432060c32917ea2fdc5f98bfb128a2fe2057c5a1081a20f204ec191109101962d987aa80030c940008b9b06520c94032800117462e745cb843912a22e842e28b9f0b6625cc42b406580020f5a010c399013900061c98329064e00845d2800105fe0cc41f8405391aa2cea010c34d00030e6402983370952117c0a684d509a6032c18c8001064e019405780a3086a10dc2dd813300421f1c0b48c6f118207c403b842915ba2ca42108b4e815f0c04032c3370012117c085832914c5014e19b845f0652014c08582c280a70e6419b84a908be053418c8329064e2e9426a84d30952000405184350b7600843e3816902d6072420d82010a51008619381c70c1a1f143c487cb0f9a03742d08b50800300840fc800109a2014c037806506fe0fc2032c02103f20004268805300de0194020812c80df117c060406586660082029c02100020f3c1e88334800307e4010805308be0002029c1f900420bf409e843709aa134c25a839304f60e5c0fe83270b760d240ff806b0322019402981f710561ebc3b983bf004a0eac09086bf0ffe063c057806e83ef0c9c29e853b081a1f643cd876b1656048405787f48323215c29d882680d70c9c5d54065804207e40fe82fd072609ec09e843509a60e5c2dd834903ee13541cc8327051e0644415853d081a1f645f58ae300d614bc032428f87b22fc20c8c02103f207f4193802503b201ac0cc860d032107de193828f075a0ecc1ec840d1056210c01285a503ee076c1758810881b168429d881e87b32fa42d98bec87670c9c42b882710a214ec5f78bed0b162f921d6cbeb17e2152c5f3434980420bf41cb85bb03f204f4269839304f607f4193895d107a212442685a117610bf617e8386806f0c9c01b8a771546152c55040258a76009217ec02103f20fac17e41fd83fa10cc216813d075a0d24085833283fb10cc216813d03fa08161af833483fb10cc216813d059e0e1a0fcc32905860c020c8c53b0a7e1f344bf87b8828f07f435a40f5825a18da010c32506522e5c01083d708760c9458b402187ae0ca4192840d064a2e841928ba3015a008410280f5028e11142758554828f008410284f90aa903d6102832512a22574381870509d613e41f080150882003c0ec81f90891008601083d8804b14fc3f5402187ae25440568325085a03d4244838507d60e0c167800f077217c4453843f004a008400a82d10fc61fac3e987d90ece1f6c3ea85e10b8e171422d8147092e10ba07ac433015a064407a4269876607e20c8c325002a003c04181d905a206443f587df0b421f9a07ac0ad01ea0eb400785f1114e10fc1ed838681eb10cc216814d001e02b42f8832507e203d413484ad089e17143d7884310ae1e142d984f6889f02b42f8832517be2d2c56a85b3023e0fc413487aa887f10fc22785c5109a14fc415444f864a2d2c2108ad4887f0c9421f44498be20b4421fc7d90eae1fac3c685c500ae2b52217c3270d250e7e205839e885310a442288170a1a1eda214c4290f6214243da44298a1e142c40a4421823e1e6c3a880590f19106e14586e488330d8c16b40e58cce157a06ec0e501ba1ef44578776827b0e5c09e440d88722e5a07ac325169a2f845f180f515ad00ee11e87ce806f00ec01b80390f8100ee3be803b0eed0c061938300880f20043ac80390ef50fe61948b9687b30ca41928b9687af0c941938b9487ab09c43718570879b101408281768797049c1d389208793002452f42bf843a0afc10c43c7977a16cc5dc42cf890a0b3a1ddc24d0dea19742ba428994fa0a2455a43b5832606540a543b190ea1b8c41443a9805e07a21d0c24d0846168c36f43959256057a1c7c32502ee063461182b78bfe057c4958174851b0a2c11f41e187e2086c04680fa80430a340108c52808b0114203419b88c210fa078c19b0b2a148c07889490e8901761fa860480b70c9c02d8395017a17a4313805f03c1016e193805b0d5e0d1c030805d0aed016e2ff82b700b62ffa1b0c3a703590cf61da814c8047008c2de430186522e9217bc5ef11410b862a7854485bf0ffc13842d98a4e260429042d792be1482168c3f9157d0b3e240814c8587002453142af950e2a3c14c8a9e8553129c46e40c98436032410c40c7818e086205dc327017500ce2ed8032854f098c34642a1815a24d20f2c4bd03c90a7e106887280e30b840384291858a1d52110c4670c7102e605c89fe803300644fb4203864e0882012c3df004a080a032c7c30f12015c030875300ca1ee2063c00500160fbc42580c6851306e4563428387fa147a091c2470492048a0ebc31103ad0a0636485fc803f0bac00f427b894613240a6426788720d4212cc5b5041d093e1328117087a15f210bc3b1075a053423480b4840f0a2439b402788d2009a090c1f705e204820fcc489070e0ec41d683f107e6020c22f84ad029907d61b1852108d2155a069c0d30ab107be1d3891503a2196c2eb854483d3)) (q (ReplayFast.packedGroup 6 0x1562137c59b04de0a2c10c42b1849603fa130cb45167a09845a142ad8cd60552148c65703190a3e1208100839b164c0e6410f821e0872143cc1702ed099608b8265021d07c60dc81f084fb087c097400180020f3203dc00100f503e600080f884f7000415d412b800204aa13ac00105ed09a600085e684c3000429c40bf800202fa089c0010225096e0008940846300042f14029800200a210bc00109c5084e00088e08417000427f40df8002037a100c00106ed07fe000865883f3000447641f7800222720fac001121507ce00083e483e300041be41e580020c820ebc00105f1072600082e6837f000447241b1800209820d5c00104b5066e0008212831b00040c6418b8002062a0bbc00102ed058e000816282af00040ab4155800205520c8c0010c05063e000849a82ff00042e041738002307a0b8c54f0a91048e22e812282a3259c0df81f50e3d02ce00080b280af015c1a84149849a04020a2c1890201050e0048a4a82831544290413b883a0f5209cc00105f216cc1c486ed0ac90456383820b0dc61caa085c3a703a205ca080c0010b09019e000838d00cd03c60cc80f102d61f1c11c40ff80020e4200fc54d003e1efa079cc0918060d144b2817480fb000403e40ef857e100c10e40dd8002166461640db83a203ba060c24d00b502d600084ec815f1c24093406d85322ac202bc3530002243a029cb8b05aa2cfa022c001057900ee2bf88d30b0d00960d98168800307e4012800f00a60114255800100da16fa000c05304620004012808500aa00ec10d8219058a0ba41554045804a015c1a7838507e500ee02283250a6e00ea02bc0530002015c1f5838680af000402280570fce009402a8001008a1f5419280b50fc602bc3dc8533173502d600080450faa0c942968b9a815f111c1a84057914e0092029c025001e229c012800100aa02141f88485001e02bc1c2801300a604e402287d50fb21e343f385330a5a1ee43f1873507c20f743ab805702e102be022832505221d5403682cb0f9e086c29b4053864a2e6a028c48907e10096012800106720f5a01bc0b5090a0fc2012c0af070a0f5c05780950912000401b80250073022c026402587ae02bc04a803707d61224242840b0b76045402883dd07be014c1ef80250bf600e2028c001066900e61b5800d001600e410d821d056a09fc17880f280730bac0eb82aa806f02bc24483d7081616ec04a8001066a0f741ef804d022a014c425836d06d60ee41f58045006e0a4c10e80c10faa1f743bc87e30fb21e343ab8057097a036c0f9803900a103060bf81d8806f011400080c1101e1f9c42480370ec1030619381910202182406040378c8e00da029c001064e014c11e8801101e101c405852d154502be000838707ae102c000814107e5027614c820e80ef102c04e8077012a01341ef833480ef102c03b409d891201de1f9814112f101861d7833c808b02bc03b80010672102c04e85bb066a119c0228061064e2eb45d48bb10b66212429f853d0c12209c42b836b02a102be180809d802a003c03b806100020ca402a806e808b01dc000833500ee01141b185f280df2dc40e88ac2808b000403b833907ba01bc2f981ed008a0ca41938a7480df0c641c384d1076e01bc005819a810b12241c38c0504d101de0a483d7064a0512030c061064a2e72035c46708c20fba032c4e709d2103a030c06b015e000402ac1fd07de0cd41af8045812a0fca021c0ff01f5009603b800b0c1604ea000c02502920094192832701ba063c06e808500020e0404e897d10960fcc24283ef04420ca41938061103a1e6c40984c102860b8c02a844d0eba0f6c02282cf0f86206c23481e30ed6209405885df04fa109436a861905620ae4021877e80c303740428001013a25f442583f3090a0fbc1108341004a0c9419381b100c20f6c3d08795059e11a43d3810b0f460e940048bdd17b62f642dd806482170ef42268325064e14fc28481e502160d6206ec08500020e0404e897d10960fcc24283ef044203740128329064e1f643ee878d0fa61304226817100ae1d5c1ed82cf103611a43b387e5016209f413a842482e30c941938ad315b6099c56a85cf15b217143f5408581ba0e04000809d12fa00941928171010a14dc11e81aa8363018402c875083570c9419387910f9e200c030818f95a6051600a82d0810b05c406e8381000202744be8025064a063c11e8537015a1d6c04287f105e6247a042c329064e20443e78803100e15042b784bd028a0214215418f82e2000404e897d0eb6009419283290c6204e409b8c5109ce0b4c18282f30a6e1fc44088809100e15bc23d85bf101d05c60128149864a0c9c007800314e5037606e818e82171a3c35d40dd802a003c0ec409d864a0fe4012c3810002063c012833106a1025620482ce804b063c1c080010356009424283ec804b00041c08399031e06ac1a88365001e1b3c00a8393013a12d42a98329176602540ec80af0216037426784db0049042e1948ac281bb0ca431a80c190461e8c02b875e815f0ca45db4025908620cc41d882b109a1d8c247844b078217840128149085d02761c9818f00020e041a8836506521b3c2a98015035607242678bb301ba170c1cb81b102e20d9425085c3013a0304057810a839300041c0818f0356170c26e835106ca0e4c36785530391) (q (ReplayFast.packedGroup 6 0xfec03340578846015a0a1c02b063d020e0418b6281f30d5c09b408381062d6416980f8826f0554604834510fa0a1a07ccab5074e03e45af885916a607440b88154825719cc0a7810282430fc440c83f2823f0cbc1a3838907460e1a08dc4170dad044e21e83f281bb25644bc408390b2020c5ab8b5315de2da45b08b650b6608a40c580ff0cea091c124856501622c445b383f50bb22d72058c3ff1275023610c80b1021d020e42c808301ba0232084c37103da073416c40dd867602140698aef16ba2c4420f82df16c9034e132812f022e16540bc408d96c6020c5b38b5316d22d7420e80dd074e074406940838676020c03b808d165d040e1d3828a810701dc244808101060fc41f981e1010a102c05182a302360e1c07b84d1076e04b417683d300da1b9a075c41d0175037e1318579021e0afc14640dd85a62ad2041c489010201dc00883f107e6078413980a30546046c1c384d1010502c610f85890ac102be08f8108810b2d4c5af8b63010a2d6a04fc3fd050d0216169808481370e1c1d180ae810312241f883f308be102c051808080ef0e6403b8c36811b2a2c1188126810b2ad40958b60810301841c3407f83360e6c60b807e80db10f412783f2806f003c01b405d88da01740f581f880bb00ec09b859e80af093406f4055833e05a201bc013006e015402b8b40806f015402b8ab1002a015c02a8b0d006e017402a809f168e0d4459880b116890176075843902060fbc24081210101015615e84de806f004c01b8abd006e015c02a8aab159e01b455b4059805a011202ac03702de017201bc03700b2015404d8399040e011201bc015002600dc5e88b8d005e0a645bb8201164100de02c809b047a00540ec8037002609ac042808d16d6079458a408d853203741868247011903765bd8b130532047c12585c5118609e449b408580b2004c00a809b17262df4593824701b90166089805900260212089c01500b2004c0fb8b12811b2c4c5928b21164e09240e882991231021602b8b0c80b302b402b8143015a015c0428439011a00540ec823d023e044c08183ef090212141fa812104ce22940fd82cf07be0164029848b009a0aba09bc3070ba9016645c88c900b22172089c1d9047a0b4429b88b8811b1d6c09b82f30b0d02160568057010a2d1400a8085172200bc059865f16f6085c46c8bfc810b00540568057010a2cc41a68b40810b00540568057005e02cc32f808516d60acc37a40858496044c06e8b7c80af25f4042848900ae10b4219830b01060fc404680e6840f00ac54341fd80562a320fcc16b0f8e165411c41338056011202bc05701d708140fe8132806f07f402a8397040a04841338331006d015e02b84de80bb005455b405781d6015c02e848902062d9a02ec0eb00ae2d9c081848116ce2cbc5ac8439024207cc1a4405780ae027c075805d03f20b542b3835101622d8a0fcc0eb16d1027e425860b013e1224602813e81630934056816f03a2171461683bb0cb6105c39c83f307de11cc2d782930436081c0ec887b016222f202ec0eb002a2d540ab86a1057a2cb4244808500ba0fc2075c05703f20884194801304d203ac137c009148103ae07582bd168903ae1a680ea81bb2d1c06e8bd084d3015c0fc8221064e09a2110c329091202141f883f3085a10cc110826f05b10ca621c810307de12040908267114a0cb2193c01511ae2cc2134c01516d907e602b8269064e0ccc0fc848902060cf20fcc1f90872040c004848102420ca435181f3149507e65e78bc303f22d12199c32704d20054199848902062dea199cb7b166210e408181f309021a8c0908328864f015c00a8269069e005413483270666004c58e43338666015a1a8c9510fc2173a1a7c34f069a0ccc5df434f831a07cc5988489010a0fc41c483f501d10cce0c4838e84d300541688b6d173209a449942a183a202d20f2c34d1721015e02b8abd00ae2d5c02b801505422e0c0fb81e500122932196c367059d0a865bf82bd03ca2cca02bc01500ae2d8c55a8b53065a0b52089c02f0532044a02bc05701d5085e0178299040101b6036821280af015c26f41e5891202141c4869b07ea0fc202bc0150666085c02b84890206004c00481e51626096c1248a4683cb02141c4848902060cb45bd81550d361714125823307ea15d420b83ec80af004c0048057031a079451f4057854210e408183ef09020fd409080568543239c01782a104b62cc210bc0130012290c10b8489020600545d0834d16d9085e00a80130012290c1688b3916da00bc10b40cf819e148a1a6c24d04b50cb613488d8850f0a1c1964081914a0202073c16b01ce05b21a4c6a306510cf65e18189071e2e82199c00914dd0ca61f7886706a10c9e0098b1284e7139c193402789f2009a010c489004101061cb80408137026c042420587260812091c27302450c9e24183f1095a020a192c4e70222120c041432180160be218cc00b14810c060018a6485ff22ec07f42fd80122e5217cc00314810bde0028a2e85e3199c0bb41098846093408442e9811e2192173c3a703a205c2171c00914b90b560098b1085a7000c5274099867e269c04c42cb8006297a163c00314c504ae1d3812a858b00b40178a7c83f300bc0fc40dd805e037215ec02f00890aee1618ba4857306cc1c481aa856b0a44497428b83a2) (ReplayFast.packedGroup 6 0x55c35080a103022e5c017821f05762ee457c813514c61a1c5d940a180362ee461b83990c6e04e46358ac3095a021c531409b94760014575408f8036023c001809195860794022408f8036298a03fc00900fd00760b58183003a07c2044c38318ce0cd4635833880ff30dc10283990c6e31ac007894680b708d40d14055839a04f200ec16d028e05aa00dc01d003600dc02a805b09120fc41fa8b9505ae2a4a02dc31b0192087c1fa8055006e012c5d64055803a015418d840b0912028c1f98335025a0e1a027c04f1535015600e848907e61c2c20b83410135013e54f802f1531012e5d8802f175101264cc8aa4805f16cc0828176805b000c560401d8036007401b800301ae039a00ec01b008a292c0168a2a8037006c07a801b003a0014024802e803b006c00e848907e61c2c061811101ed007600d801d005f122406f401d82de006c01b8017047a1224076401b80ee00dc0178003000a007400d804b009e2cec15e8ac0809f080c133804f049a108c130805b020e0e84565404f959a07dc5a2404b972a2e8459c8b17173e2afc0578b98805f00dc0b78055009e002c044804b14c20a34017807e8097002c064823702f20384184825d0d72031c0d484370862106c185833f00960f7c3084089972a2ce41d48abe809f00dc0b7805501be121415284f900d6297c530808b02de032411b817901120e0c0274089819206a4044408b851a04da00dc7fd0036087410d825f046e0b8200dc7fd003a006c04581c30f2e0aaa00dc7fd003a006c04581c3055608dc0b2408b84be0bbc48d401d800a01dc0d2893d0382007406f8485054a13e4035808a803b1a1c11b80e102f224f40e081a5000601dc12f80ef0b26184c21a830b0096024400e808b8aaa1492044c29702d1015601b87fd00aa022c047821b022e08dc0448016811f0aac11b81ae81170c1412f8219043a0284231840280ab00dc064823700da05e4070801704be087408783690b26161c21a830b00d2012c1c3808b059d01260028003064a1c2c3fe823d0386012410d823700a9012615182a90296023c024423d84be08f2170c1c305d2052a070c0c9046a03820bcc99302f1037e1f8865501bd0a9601b853081db002c1f8870b0caa0d0425680df01da013a044c1c30112052a03dcae900f62b9a147ca450b66292202ac14b0386015211ec2a5043907fe57b8a93172a2eb45d48ac1080a110a073c0e702ad04f61478aa4822b08f40ab40fb858a00140ab81ff150a00a40018aaa81cf080c11e40cb975a2f4c08a8bb8816f010424480e7027a02dc06580fa85bf2a7c0158ace85b324b454d40b185e202c216bc06717510b560078aa485a72be40718aea859b2be4071801315d50b165158a5d147601140158a2f0016290412381f514d50b06565800b16450ace5798a8f07fa0abe0338b8a851f002c575428d86ae2992145cb1f15d62a141fe8066829f298c0a78a66851300a4563427b94d6062c33a8a6314ba299c53780b1147506be18882c1035d044e2448112805f292c0178a2e84f32abc1268ae884e72c8c0098bac829f28ac0a78a6a84d70b2c55f426988e6044a133caab005e2c32132c5f715550966548802b157d093e1a983ca847b2a4c0148ac08477148c223852684670904046421586022b1208cc2190232086a103cb15039a2e12073c16d02d6039c0a380fa839b05540e6818a83e30a3c10a41cd986230241d8413983160a8433a8183024305ac0b4821f036604e206bc0d703e1037e01b812081af00bc1034047801a0082021c399066a30dc1a583f50e4e25e2011c083112d008642c80d70046008402380df09120fcc00880431641037e0118011057a2c32011c02301be07340fdc00714d907360e68021008e02b401b81fb084602ec0c681eb83e62d020e6c021084602b4023823303d600bc01581cd00ee02ec5444233806e12241f8856b070e028c118c0bb173907ae0f48020839b02ec5a54021808e07ac0e680ad00420cac0238023046212241f983f108be09cc20a4231806e2ebc59d85790e26098c017821f043a09ec155818305d61bda0e6c021008e00dc2b380ad039a07ee24483f10ad60fd442f83868043008402381eb806e07aa010c0210046011c01b80df175d00860238567015a00dc0e68489024215ac1c383f700422e520e6c03703f5011e02381cc844300440038a40808f011c06bc007145d011e06b8007008d085e0038a5e840300ac54e41b18362162416c41fb857a2cea053c6a30d5e029a011c0070046293a0e5c41f039507c61628ab08047001c0118a5c808f29a41d3809300222902011c04701ae008c517848907e629a4021c4170175008e0118a6b14ce297c4488a628047011c02180f50476071c0f885b70512008c4838acb03f32b1c2d98ace83e3011c02181f914ce089c07a81f1145507e607a88bb153607c45e34043808e298c51d8a6b14ce010c53741b982c206e451541f1805607c2023c04714b9026604c82cd067d011e5178a4b01ae0dec33c83230b3a083a021c22507fe02c42d9871b04b2011c30f829308e6010a0f5c011163103d6244897d073e03d44bc41e580562a520f0c00314dd0226044886483b315d41198154839b001c531419f85c20552067c0cf0a49066e27c859306de0b5a07ec0fd062a03da0bcc4b107e105c61ce831c829f)))) (q (q (ReplayFast.packedGroup 6 0x28439a40ef89f2166a060c0c11042111c3a240ed8522190a060c195018103a62d9810c81cf105c44a40e191d205da06fc54b0312145428984590b19037612380da8167254c05940db844a03fa068c1fd0089032e0008b568193064c0d040c7801a05ac0ed83070471030e20f82708183208429140b9806e2e12034caf1031a195c112816100d222c205bc8b10522266c0b040b1831a0dd441c40a787fa02aa051c03716dd01f61fa833706a6087c2ae807c80431014010401b8192006c18d4033846e00cc15380a70439028627c859b0e8901ee156889e80730ffc01c405387ea0086114802e80332b2c563805300f6008455b800100462b3c51780190df6028c552401980a601ec00c8021804200ce0cc80a08033014c2838ab70066000410d821900460a4c1208acf0b6600640bb816302aa040437f8739180606140ad85ab17fe075c29a82e5078a14f430b812880f72b245178007156e00dc0aa8c091806001403d8ae315d209e45578bff084606b42a081d880f728bc0038ab7000a00dc5608acd00ae2aaa032c6e50826166a029c053156e00040118ac5154a0194565405380420a7c0298263021d014e003802100a6032418d83f5043e2b2c03d802f02ee2b9433386db1471014e0298ab7159602c400380b70e2a0a1c2028a2c816f014c55b8007146102c60298ab7006e001c5194053806e2b040008023157e014c56240af8332028407840a781a20bbc1da86f68067087c5678019806e2adc00080230b66055c0178177031a058c35683f50cce17fc39c83f107de1584239841708aa02fc2d4829305b60874120801915a60d140ba8bff03be0d1c1de835d030a150428186b0803300bc1fa83ef07e211cc05f85b302c61ce42d482db02ee199c2b084550bbe105c61181570d5a00dc0008023080205840af81b7036a061c00c8ac106060d140198346814b03d405b40a387ea00e2050c20d04c615e437b821d01a2007c153409d84022b3204ac159008d023e0088b1e8113108c0604087813a08a4578402782a210642aa8317004e166a03fc2950446083a03ec51702d501a64658a53000a000c55b807d00d22dbc07a807e80fb00140018ab700d201f45b7807f824e0dec598406996e22dbc5bb83a701262c4a032c189056901860988c23009501761cc871080b31a84356848907e60fc420b83f5023d014e0c480a70cae0ada025c189072a051201cc22f005d006e10f801a803b105c079401b87ea00ba000c01b003a00dc0008af301f6012c1668af4800300e400e80370676006c07d804b00022e7c5dc80e304e5000601c801b01f6007402580530012004c11481f50002091c1474053806e0162025c03700fd00e600d82e3003b006c00e8af315ee03ec09386ad0072021c57a82d3000a09ea01cc01d160a007400d8af3160203ec57e8aff007228ec03e8aed053205cc10980bf160609a4575403995fa00e409c8aa4803b0074029804b030201640ab8069186a2ee45d6882916460014535404b80a6006c00e80fb186e18dc1fa806506a602244bc804b01962ee45d6811b00b9012e61b83f50452012c0ab86ad010d014e00d801d01f6014c030806917aa29ac03e8b43053207dc10982c080d308a42028069009501865cf81f5031e091c1248537162e044c5d040538036007407d804101ea00e41cc8c370c6e01841fa835300a62f1c5d68bcd1596036c5e0405382ee199c0c6867b0452012c107856500a607e42d983cb17a101665d18b9f173602c45cb401d80362e145c6805900362e2c5c78b93024e16cc35686a1003a023c5c18095010d023e0008135011d025600d8b9317162e3c5c1803902722af202cc01b151e0b145c78059170e02541ff82af1705016600d8059151d02565c38005040d023e10f86871711016602c8b83080a0aba02cc01b151e02dc02c8b3680d308a4034405d80ba1fca043c63706a6022406e4039807230da03ec489000a000c192870a80c305c40f680988073102407a8041073201844bc8039012901a6202817703ea01f4143861b06ae048c05440558006299a00eca5d0037023c02a801d0036060405c829d04e2000c03482fd00122b045d48bab13f6074425b847302c6175c14380e9078611341c484910ca60e1c34783a318c60d6a034c08f003a0154002801b0302000c0c5867502ae30d40c685ff1052147c58f8b23164e2c845558b250b6608cc6164055814228ea00ec01d003630dc1cc863700ca119c6358089014a13cc4bc8055010e079c1db4055803600741cc808912f230dc31b8467014a01a2027c02915490076047801b009e060400e800304e2011412c800500120a2c20f81fe803b006c047804f00aa060400e8ba3153e019c5e5401d82ae006c0c080a3003a2e7c0338a9a81472a645d48029001e2b1a00ec01b0302007202ac181029e147c1388b9b173e2e8c5d0841f005e09f458b404f809e01545808b0515fe2bdc57e813905a9015602780a300aa2ec400782df0089028e0278bad001e0b640224055811e013c1ff801d15322ea40078133158d0076017821f0039013e047805501420734051804f000a2c9a051c0051645013e02a80a102ae023c1ff80030192087c027802f051101560478b01160a2bf457f813900a9028604783730192087c5358a6f005e299a047c08f00362edc5dc8bbd176a) (ReplayFast.packedGroup 6 0x1065c98b8f14ba2bcc2d981770df608bc33388688077006c01b808300420074019cb8b171e13d4579401d80a2007401d801b0066090402085b880a3006c01b808300a2000c029ca6714d613d451d40518076090400c801b0b72055c0c681d100b207aa020c2cb05a100ee00e801b00662db452980030032055c0c6805903e62cc200ec01b006e020c01d804100da055412a8065048201dc00e805a8083006c01b80830066014401d805300ee010402dc1770406308c06b800314d602cc5334053806e00cc028803b048209b414280b102aa0076012801b003a25f2028c305060e097412f8070809b0a443218af080830104012819b04ae0314040897d0912053409f857b01fa0dac0a0403b80662de400d803701062bc40768077116100de019804d000200dc5bc808f16e900de026802500a2069401d805b00ca00da028c0330002294a01dc025000200cc01d819d006f009401b85270a4608ec03583dd127a0de2026c033003600840294033804a00cc02380af009900ee0ee85930c2500ce019803b008d01360238199014203240b3827f019e01340778554809b033c0608526807700940cc80a102d1006e01d8025009a006c03f821d0432007e0238235003d013601b8033012d006e01b803b012e00dc5d88ba9007600940088253009a001c5d6806500361d14078806b06f10136023803b806e2eac5b78a610076090412d802c807700ec01b8b6f17622ebc02880b9175606fc39c8ba90b8a087414985ab0b662eb201dc03b017200dc5b78bb117562ea45d6818b0b66055433a8c0314c202341208c2d005900ee01b8b6f00022d6c5d88ba9009a17640e483f5175a19d407f402580c600dc012803b0c122eac5d38bad00ce2dbc000817716b62bdc611851c80cf00dc5d68ba900662ebc2c5817700f619940c1851106a6019c0234063806e00945c28ba7009a05dc611806300222dba033c16905720cd2031c03700022d6c4898af6807700ec0128037170a2e9c0318b6f000203ec0114063804a00dc5d3803b170a00dc0198baf172a2ea45d88bad15ee05dc2d9858b080a039201dc04d001600ea028c001006e2ebc04c8b5a8077009401b8bab004a00dc0c685ff174e2b040288b6f00021bcc48a402580d2020c000802500c600ec5ba80330179018e2b38b77014a00440268b8c8077018c012831b0812058c2eb808b0a96019c1d380bb0a86105c2e1803a80cf01a40418063004a000403e8b79156e019c5b5808f80362df203ec033002201340068abc804b018c03480830002022c012807d159a00345bd407d811601a40418063004a000403e8b75001a2b1a03ec08b00d2020c0318025000201f45bb800d159101f60bb86650a9601f404785110b160034565408f8a960d4c19a8389035606cc0b489310306227c535407d800220e2012c00100fa2dd45bb802516f501f60bb866700fa2f4c5e48bd714da065c090407d82ae1ab403e8bc506c2023a03ec1770cce19940128bcd0b162f442d9873d00fa157a012c1630bae05dc33283a7079602ec2a5854306a615a419a85130712060c01281aa80c701a4041800100c6085c5b640698116025403440b3800628ac4628a3a80d301a45bc8189179a2f1c2a581ef1596019c07d8b8e80d3031c0598069156e2dd42a580d516fa16cc0bb83cb0dfe199c28786c70a69035615a8af080d306241508068818f2ddc0c482b515fd02ce0058003009a05dc6118a53031205140af824112522972045c30100c62e645df8ac502ae0f2c05d8353082e25f431b80b31679018e07c8bbf01162dcc0638ac514ca001458e8063167a01640ab40c781f20c0205ec051171502de3cc8b6a81630c1c18782ab12f502965bb8033179d028e00580188067098c2bc8033008d026601b80db15ed025e0288b84810f001452e407f80a202e2038c23f0231014e0008b6a8043013400580210002020c029804d00e200145344071807e013405683e3010e07441d38157031a058c2dc80b5033e1ab433d85d70492091412181850bc2054c1a1854706aa12fc21386d50d1618643a5807f00e1021e17b804c80430144010405380ce021c0298a2e80d30ad45524053810e014c52f820303ee00ac52580f51455014e029808300a201a2043c0050099014e00080510412014c5b6406780160132028c011009b08240288047010e026402681990f7e1f1c0e08097018e1532026c06700a208240238087001a001c0268a5e80cf019c028808b800e022a04cc10700a2019c02380870132092c21182b1043e0c4c0b5817d02f606340ec817f0c52170c14980bd023a0bea04cc1fb00a1021e043809900a200ac0038104813301440038a2a810f07a4033404d814a0e64020833501320f7c1e8804d12f1019e01b80d500a30084083824700020bfc01140218042014405b8b5280a30824028805396f202940c58b7d166230740434051814600845468b6d16ea02c40338b3107ea0142010c05315e22dd45be802116f1014e5be8b6d15e22dd45bc8053186d041e5208b21006e2c64083804716262c9c0b185d705f22aac0dd812b04b602ec2a38b250482105c25941078002001c5894105801a28ba07fc2271239036e12480da81f7063432b804a81ef095c2ca810e81e70494177894b07e503c627584f9054903061ee8554814303040cc80cf088e)) (q (ReplayFast.packedGroup 6 0x2adc0688001001618da00bc00f004207341104009802600040078021001a0022009c0030045003e001888d001e005400085f4801f00540008157186a010c068400b849e2dda004c00b039a2c4a001c00900b2014c0228009002e00b4001801700260acc0078887002d003e007801315022c1457e80e91601003e00c801707fa00240ac80470036004c01f80370d360a1c14e818d04e203641c48491078611cc2ff844d038e0e1c007821f045a08ac10c824105ea04045ff818502b607542088910801f005c1fe8013050e09c4226818d0c420a7425b869b078606440538035134600f2001c003008a005c0ac80470012006c009825901c600141324009801e00240108159008e006c00b80130406055c01582df007600e416c400f800600740098a3b14ba089402a818d0cae06e2004c01d001e0024001801f14750026007801d0026055c01d8009003f0564023801b038a09d452e401d803a007c007c009040a003c0138157005e00a4517401f8032008400e801f004a2f3c0848a68804b005c505801d0a0e0cac012402f8032004c00e81091455007e010802f002e008400e8013003e1bec001804107ea147c04e401f8042005c00f8a6d01d628ba017c019003a056400b80d30212062c6188a6b147622fc520401d803a004c54b81570052085200ec159008e006c0c48013031a195c00e8a8112c22bf200ec159008e006c009818901c208bc0c68657153625845e340178032004c01780908027006401880131636001453140138032004c0188159008e006c024801d031a195c056804f170e005c0258bb2802f01744aa8016809300641638031802601340108031039a01241908955145d01260ac80470036004c018804d004205544aa82e714d100c6026802102b2011c00d803f009200c4028805700b62c9c20f810b17a1016e01f804d00420124018805100ae0014537405784ea0564023801b02c6055405a8101008a03840fb873918120b740e7805f045a08ac049888504a21a0c34086850c560a6c2ee4051809a00840098159008e006c0c481c5000a073458e403182b2011c00d803103120852018c04902620ad40708c230cca08b4115815d042a0564023801b009a02d40f1810105ba00c401f88d10c32124c399866d0ce206f40e980df0ace052400f86d880930564023801b15f6062402482a115fd0136009818b1862010a009c05900a2004c0c6862100b6015c1fe869b071201340438225032209dc055404d82b2011c00d818b186225d41fe869b0922027c1e18271096e11340c68621007e273458a865304ea08940398187019a02a2009c05b00ae0144026856702b2011c00d803f00b20ff400989cd013e055434d829d04e2113417c83c3092212dc5558281164201841738b1c8027014402d83fd009a0564023801b002604bc0028021043e034c2638a6480b7026c02bc05700a228ec0018009154a008420f80bb15fd015e02b8059805a014202bc05107fa030c0108159008e006c01f869b009e027c14e82710786124422684b70012263452e866101f61af2028c04d00320564023801b02c6175c531800300122b0c0108bb704b601bc05d83a70482039a027c159008e037400d404d80320564023801b009a2eec5318019000600240028ac30042022458d404d805a013458183fd14da0024002802101862c92026c18b186201341fe828311060084009826e809b0564023801b031a28ec0018005154a082c575402b953200ac563404182b2011c101801a8077013c540403782ae00ec280803703c22b3a01dca4b02aa30240048003000a00845588b0d083e054c5a04037831630c40ab81a7006e002400180050042072c1334037831630c423c8975147500b601683c9004100b652f826b000a2c5c20f8230803700644658021005a2db45b8801b16f2055c3568c3500ea11cc1f38af0803722c400d402d805a188c589402d80322dc457883fd1196030c010ca61004200dc5d3802d00022d6c0c482a1175500860108037800e2dba010c001004600842838bb1172a2bdc00c8ba5031630c44fd803f07fa027c4ba869b04e211d423b8ba90716113436640218006255408a401f803e0082019c50516f100be00c82c6803f1d0400c802f003e0b1c0ab841d0d5a30d4395834706a60e8c4ad83e907fa11cc57f8b0503620e1a017c019003e141c010800314c226345318025807e055c20e86ad186a1cac1a3895b07d2114c1de84b9091e1c62010c00314d9007e180800d003e000c536808514a606240a48318803f000c00c800114ae296c52c841d00f204ec52a401d80322be200dc04d16f10066012801d0042087410c801f006600dc017803b17ae078400d81550a9e00840c685ff003217ac05d8c2d0ade151a01dc02100020074020402f8042000400e82bf0432009401d802f0036008401b8bd302aa015c2a78b230206028a017c01b004200dc000802f02aa153c0288bc900ae040c0518b1e80a300740108041857e0864012803b81ee08fa01bcbc517a22f34017c01d0042086410f821d052600bc44080be80672ddc00e8021043a03cc52980051626084400d81570d5a00741d380bb082e06b42c38b7a804300cc00d8021016d00ce00d8021006e2e0c01980ca806f009400d8021019601045c5401d804a006c01080370106007401d8b8b1706) (q (ReplayFast.packedGroup 2 0x14589841f0065003600a800d0002232a006c0031119002e00c8a630032000c5ae80010591002600c8009001e2a540ab800b00420064004800316ba00045b88143001a2b0a007c0190012000c5ae800116e22e5c0068ac30016008431b835307962eda005c019058600260168009001e008400980170002) (ReplayFast.packedGroup 1 0x4c0008003001a00840058009000a0fec0618a410022294a002ca6b0007000c0118001001a00840058009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21014 : (runProg 6 (evenMask 217) (s21014,get4 s21014 0) p21014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h101 h115 h117 h118 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u117 (R u113 (R u101 Z2719 101) 113) 117)
  have u125 := (R u117 (R u113 (R u101 Z2724 101) 113) 117)
  have good : Claims4 f s21014 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4519,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1242 96),(R (R Z6466 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2153,Z3331⟩,⟨⟨Z377,Z5028,Z377,Z377⟩,⟨(R u96 Z1444 96),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u101 Z2326 101),Z3572⟩,⟨⟨Z676,Z5438,Z676,Z676⟩,⟨(R u32 Z1640 32),(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2485 112),Z3813⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z5956 u4 4),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u117 (R u101 Z1900 101) 117),(R Z7602 u122 122),(R u117 (R u101 Z1900 101) 117),(R u117 (R u101 Z1900 101) 117)⟩,(R (R Z3047 u115 115) u121 121),Z4177⟩⟩,⟨⟨⟨Z184,Z4633,Z184,Z184⟩,⟨Z1309,(R Z6656 u118 118),Z1309,Z1309⟩,Z2205,Z3420⟩,⟨⟨Z475,Z5143,Z475,Z475⟩,⟨(R Z1490 u21 21),Z7003,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2375 112),Z3639⟩,⟨⟨Z736,Z5558,Z736,Z736⟩,⟨(R u96 Z1657 96),(R (R (R Z7339 u21 21) u85 85) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2675 u114 114) u115 115),Z3855⟩,⟨⟨Z1028,(R (R Z6054 u21 21) u85 85),Z1028,Z1028⟩,⟨(R Z1976 u118 118),(R (R Z7650 u21 21) u85 85),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3108,Z4231⟩⟩,⟨⟨⟨Z287,Z4703,Z287,Z287⟩,⟨Z1360,(R (R (R Z6767 u4 4) u21 21) u85 85),Z1360,Z1360⟩,Z2238,Z3455⟩,⟨⟨Z548,Z5242,Z548,Z548⟩,⟨(R u96 Z1547 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2408 48),Z3697⟩,⟨⟨Z777,Z5704,Z777,Z777⟩,⟨(R Z1787 u3 3),(R (R (R Z7430 u21 21) u85 85) u119 119),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2807,Z3879⟩,⟨⟨Z1133,(R (R (R Z6187 u21 21) u74 74) u85 85),Z1133,Z1133⟩,⟨(R u48 Z2039 48),(R (R (R Z7675 u21 21) u85 85) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3208 u118 118) u125 125),Z4335⟩⟩,⟨⟨⟨Z320,Z4800,Z320,Z320⟩,⟨Z1400,(R (R (R Z6820 u4 4) u21 21) u85 85),Z1400,Z1400⟩,(R u112 Z2273 112),Z3506⟩,⟨⟨Z628,Z5312,Z628,Z628⟩,⟨(R u32 Z1579 32),(R Z7142 u122 122),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2461 48),Z3758⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5810,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1846,(R (R (R Z7507 u21 21) u85 85) u118 118),Z1846,Z1846⟩,(R (R Z2968 u50 50) u57 57),Z4043⟩,⟨⟨Z1201,(R (R Z6356 u21 21) u85 85),Z1201,Z1201⟩,⟨(R u112 Z2076 112),(R (R Z7763 u119 119) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3284 32) 48),Z4405⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4535,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1254,(R (R (R Z6478 u21 21) u85 85) u119 119),Z1254,Z1254⟩,Z2164,Z3339⟩,⟨⟨Z382,Z5060,Z382,Z382⟩,⟨(R u96 Z1451 96),(R Z6942 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u101 Z2339 101),Z3596⟩,⟨⟨Z680,Z5442,Z680,Z680⟩,⟨(R u96 Z1645 96),(R (R Z7262 u74 74) u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2645,Z3826⟩,⟨⟨Z993,(R (R (R Z5981 u4 4) u21 21) u85 85),Z993,Z993⟩,⟨Z1924,(R (R Z7637 u21 21) u85 85),Z1924,Z1924⟩,Z3052,Z4195⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4645,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1317,(R (R Z6698 u119 119) u125 125),Z1317,Z1317⟩,Z2214,Z3430⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5185,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1515 u125 125),(R (R Z7050 u74 74) u122 122),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u112 Z2385 112),Z3645⟩,⟨⟨Z740,Z5586,Z740,Z740⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7364,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2679 u115 115),Z3859⟩,⟨⟨Z1036,Z6108,Z1036,Z1036⟩,⟨(R Z1998 u37 37),(R (R (R Z7655 u21 21) u85 85) u118 118),(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R (R Z3126 u53 53) u57 57),Z4245⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4715,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1375,(R (R Z6778 u4 4) u125 125),Z1375,Z1375⟩,Z2242,Z3462⟩,⟨⟨Z568,Z5260,Z568,Z568⟩,⟨(R u96 Z1557 96),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2428 112),Z3704⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5724,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,(R Z7448 u118 118),Z1796,Z1796⟩,Z2840,Z3883⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z6245 u21 21) u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3234,Z4361⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4900,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1407,(R (R (R (R Z6825 u4 4) u21 21) u85 85) u119 119),Z1407,Z1407⟩,(R u112 Z2280 112),Z3515⟩,⟨⟨(R Z640 u9 9),Z5381,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1599 96),(R Z7172 u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2473 112),Z3762⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5833,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1854,(R (R (R Z7511 u21 21) u85 85) u125 125),Z1854,Z1854⟩,Z3005,Z4085⟩,⟨⟨(R u32 Z1210 32),(R (R Z6404 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7787 u118 118) u119 119),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R u112 (R u96 Z3310 96) 112),Z4417⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4551,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R (R Z6484 u21 21) u85 85) u122 122),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R (R Z2186 u74 74) u122 122),Z3393⟩,⟨⟨Z392,Z5068,Z392,Z392⟩,⟨(R u96 Z1458 96),(R (R Z6972 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2350 48),Z3616⟩,⟨⟨Z706,Z5493,Z706,Z706⟩,⟨(R u96 Z1649 96),(R (R Z7308 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2649 u50 50) u51 51),Z3830⟩,⟨⟨(R Z1015 u4 4),(R Z6004 u4 4),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1948 u37 37),(R (R Z7641 u21 21) u85 85),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3078,Z4211⟩⟩,⟨⟨⟨Z247,Z4661,Z247,Z247⟩,⟨Z1329,(R Z6738 u4 4),Z1329,Z1329⟩,Z2219,Z3437⟩,⟨⟨Z519,Z5203,Z519,Z519⟩,⟨Z1519,(R (R Z7070 u21 21) u85 85),Z1519,Z1519⟩,(R u112 Z2389 112),Z3652⟩,⟨⟨Z747,Z5649,Z747,Z747⟩,⟨Z1749,(R (R Z7411 u21 21) u85 85),Z1749,Z1749⟩,Z2750,Z3863⟩,⟨⟨Z1041,Z6136,Z1041,Z1041⟩,⟨(R u101 Z2014 101),(R (R (R Z7659 u21 21) u85 85) u125 125),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3158,Z4275⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4723,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1383,(R Z6799 u4 4),Z1383,Z1383⟩,(R u48 Z2249 48),Z3467⟩,⟨⟨(R Z612 u74 74),Z5272,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1561 96),(R Z7125 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2432 112),Z3719⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5744,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7460 u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2885,Z3983⟩,⟨⟨Z1167,Z6272,Z1167,Z1167⟩,⟨(R u112 Z2061 112),(R (R (R (R Z7684 u21 21) u85 85) u119 119) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3259 u119 119) u125 125),Z4381⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4919,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1419 32),(R (R Z6836 u4 4) u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2287 112),Z3540⟩,⟨⟨Z654,Z5418,Z654,Z654⟩,⟨(R u96 Z1603 96),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2477 112),Z3767⟩,⟨⟨(R Z958 u51 51),Z5852,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1860,(R (R Z7571 u21 21) u85 85),Z1860,Z1860⟩,(R (R Z3020 u51 51) u57 57),Z4109⟩,⟨⟨(R u32 Z1219 32),(R (R Z6453 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7793 u119 119) u125 125),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3320,Z4471⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4605,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z6492 u21 21) u85 85) u125 125),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,Z2192,Z3399⟩,⟨⟨Z404,Z5089,Z404,Z404⟩,⟨Z1485,(R (R (R Z6977 u21 21) u85 85) u118 118),Z1485,Z1485⟩,(R u48 Z2361 48),Z3620⟩,⟨⟨Z721,Z5521,Z721,Z721⟩,⟨(R u96 Z1653 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2671,Z3847⟩,⟨⟨Z1019,(R (R Z6020 u4 4) u122 122),Z1019,Z1019⟩,⟨(R u101 Z1957 101),(R (R Z7646 u21 21) u85 85),(R u101 Z1957 101),(R u101 Z1957 101)⟩,(R Z3100 u122 122),Z4221⟩⟩,⟨⟨⟨Z262,Z4689,Z262,Z262⟩,⟨(R (R Z1356 u74 74) u122 122),(R Z6746 u4 4),(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,Z2229,Z3446⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5224,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z7100,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2403 48),Z3672⟩,⟨⟨Z772,Z5671,Z772,Z772⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7424 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R (R Z2759 u50 50) u53 53),Z3869⟩,⟨⟨Z1114,(R Z6172 u74 74),Z1114,Z1114⟩,⟨Z2030,(R (R (R Z7670 u21 21) u85 85) u122 122),Z2030,Z2030⟩,Z3184,Z4315⟩⟩,⟨⟨⟨Z310,Z4733,Z310,Z310⟩,⟨Z1395,(R Z6811 u4 4),Z1395,Z1395⟩,(R u48 Z2259 48),Z3500⟩,⟨⟨Z618,Z5304,Z618,Z618⟩,⟨(R u32 Z1575 32),Z7135,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2436 112),Z3735⟩,⟨⟨Z883,Z5749,Z883,Z883⟩,⟨Z1839,(R (R Z7502 u21 21) u85 85),Z1839,Z1839⟩,Z2958,Z4007⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z6302 u21 21) u85 85),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),(R Z7736 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3264,Z4391⟩⟩,⟨⟨⟨Z353,Z4959,Z353,Z353⟩,⟨(R u32 Z1430 32),(R (R Z6864 u4 4) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2314,Z3560⟩,⟨⟨(R Z668 u69 69),Z5434,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2481 112),Z3774⟩,⟨⟨Z967,Z5865,Z967,Z967⟩,⟨Z1866,(R (R (R Z7575 u21 21) u85 85) u122 122),Z1866,Z1866⟩,Z3032,Z4135⟩,⟨⟨(R u96 Z1235 96),(R (R Z6458 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2141,(R (R Z7831 u122 122) u125 125),Z2141,Z2141⟩,Z3325,Z4489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4523,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u96 Z1244 96),(R (R Z6468 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2155,Z3333⟩,⟨⟨(R Z378 u4 4),Z5053,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1445 96),(R (R Z6916 u74 74) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2328,Z3574⟩,⟨⟨Z677,Z5439,Z677,Z677⟩,⟨(R u32 Z1642 32),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2487 112),Z3820⟩,⟨⟨Z989,(R Z5960 u4 4),Z989,Z989⟩,⟨(R u117 (R u101 Z1905 101) 117),(R (R Z7633 u21 21) u85 85),(R u117 (R u101 Z1905 101) 117),(R u117 (R u101 Z1905 101) 117)⟩,(R (R Z3049 u115 115) u121 121),Z4183⟩⟩,⟨⟨⟨Z185,Z4635,Z185,Z185⟩,⟨Z1312,(R Z6664 u122 122),Z1312,Z1312⟩,Z2209,Z3422⟩,⟨⟨Z478,Z5146,Z478,Z478⟩,⟨Z1498,(R Z7004 u118 118),Z1498,Z1498⟩,(R u112 Z2376 112),Z3641⟩,⟨⟨Z737,Z5564,Z737,Z737⟩,⟨(R u96 Z1658 96),(R (R (R Z7340 u21 21) u85 85) u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2676 u114 114) u115 115),Z3856⟩,⟨⟨Z1029,(R (R Z6055 u21 21) u85 85),Z1029,Z1029⟩,⟨Z1977,(R (R (R Z7651 u21 21) u85 85) u125 125),Z1977,Z1977⟩,Z3109,Z4239⟩⟩,⟨⟨⟨Z288,Z4707,Z288,Z288⟩,⟨Z1362,(R Z6769 u4 4),Z1362,Z1362⟩,Z2239,Z3456⟩,⟨⟨(R u67 Z556 67),Z5247,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1548 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2409 48),Z3699⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5706,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7431 u21 21) u85 85) u122 122),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R (R Z2808 u51 51) u53 53),Z3880⟩,⟨⟨Z1138,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1138,Z1138⟩,⟨(R u48 Z2041 48),(R (R Z7676 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3211,Z4339⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4848,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1401,(R (R (R Z6822 u4 4) u21 21) u85 85),Z1401,Z1401⟩,(R u112 Z2274 112),Z3508⟩,⟨⟨Z632,Z5314,Z632,Z632⟩,⟨(R u32 Z1580 32),(R Z7144 u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2466 48),Z3759⟩,⟨⟨Z920,Z5813,Z920,Z920⟩,⟨Z1847,(R (R (R Z7508 u21 21) u85 85) u119 119),Z1847,Z1847⟩,(R (R Z2970 u50 50) u57 57),Z4047⟩,⟨⟨(R u32 Z1203 32),(R (R Z6401 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2083,(R (R Z7767 u122 122) u125 125),Z2083,Z2083⟩,(R u112 (R u96 Z3300 96) 112),Z4407⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4539,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1255,(R (R (R Z6479 u21 21) u85 85) u119 119),Z1255,Z1255⟩,Z2167,Z3341⟩,⟨⟨Z383,Z5062,Z383,Z383⟩,⟨(R u96 Z1452 96),(R (R Z6947 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2344 u125 125),Z3613⟩,⟨⟨Z694,Z5453,Z694,Z694⟩,⟨(R u96 Z1646 96),(R (R Z7264 u74 74) u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2646,Z3827⟩,⟨⟨(R Z1010 u4 4),(R (R (R Z5982 u4 4) u21 21) u85 85),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1936,(R (R (R Z7638 u21 21) u85 85) u118 118),Z1936,Z1936⟩,Z3054,Z4197⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4647,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,(R (R (R Z6719 u4 4) u21 21) u85 85),Z1321,Z1321⟩,Z2215,Z3433⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5186,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1516 u85 85) u125 125),(R (R Z7056 u21 21) u85 85),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u112 Z2386 112),Z3647⟩,⟨⟨Z741,Z5597,Z741,Z741⟩,⟨Z1712,(R Z7369 u125 125),Z1712,Z1712⟩,(R Z2680 u114 114),Z3860⟩,⟨⟨Z1038,(R (R Z6121 u21 21) u85 85),Z1038,Z1038⟩,⟨(R Z1999 u37 37),(R (R (R Z7656 u21 21) u85 85) u119 119),(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R (R Z3127 u53 53) u57 57),Z4247⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4717,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1376,(R (R (R Z6781 u4 4) u21 21) u85 85),Z1376,Z1376⟩,(R u48 Z2243 48),Z3463⟩,⟨⟨Z588,Z5263,Z588,Z588⟩,⟨(R u96 Z1558 96),(R (R (R Z7115 u21 21) u85 85) u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2429 112),Z3706⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5727,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u67 Z1798 67),(R Z7449 u119 119),(R u67 Z1798 67),(R u67 Z1798 67)⟩,Z2841,Z3885⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R (R Z6246 u21 21) u85 85),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),(R (R (R (R Z7681 u21 21) u85 85) u118 118) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3235,Z4363⟩⟩,⟨⟨⟨Z334,Z4903,Z334,Z334⟩,⟨Z1410,(R (R (R (R Z6826 u4 4) u21 21) u85 85) u122 122),Z1410,Z1410⟩,(R u112 Z2281 112),Z3528⟩,⟨⟨(R Z644 u9 9),Z5389,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2474 112),Z3763⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5834,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1856,(R (R Z7567 u21 21) u85 85),Z1856,Z1856⟩,Z3006,Z4091⟩,⟨⟨(R u32 Z1215 32),(R (R Z6449 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R (R Z7790 u118 118) u125 125),Z2110,Z2110⟩,Z3317,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4559,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1281,(R (R Z6488 u21 21) u85 85),Z1281,Z1281⟩,(R (R Z2187 u74 74) u122 122),Z3394⟩,⟨⟨Z398,Z5069,Z398,Z398⟩,⟨Z1466,(R (R Z6973 u21 21) u85 85),Z1466,Z1466⟩,(R u48 Z2351 48),Z3617⟩,⟨⟨(R Z718 u74 74),Z5501,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1650 96),(R (R Z7320 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2650 u50 50) u51 51),Z3831⟩,⟨⟨Z1016,(R Z6008 u4 4),Z1016,Z1016⟩,⟨(R u101 Z1951 101),(R (R (R Z7642 u21 21) u85 85) u125 125),(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3086,Z4213⟩⟩,⟨⟨⟨Z249,Z4671,Z249,Z249⟩,⟨Z1333,(R Z6739 u4 4),Z1333,Z1333⟩,Z2226,Z3439⟩,⟨⟨Z522,Z5209,Z522,Z522⟩,⟨(R u32 Z1520 32),Z7073,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2390 112),Z3654⟩,⟨⟨Z748,Z5652,Z748,Z748⟩,⟨(R (R Z1760 u66 66) u97 97),Z7412,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2754,Z3864⟩,⟨⟨Z1095,Z6148,Z1095,Z1095⟩,⟨(R u101 Z2016 101),(R (R Z7667 u21 21) u85 85),(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z3163,Z4285⟩⟩,⟨⟨⟨Z300,Z4725,Z300,Z300⟩,⟨Z1388,(R (R (R Z6806 u4 4) u21 21) u85 85),Z1388,Z1388⟩,(R u48 Z2253 48),Z3488⟩,⟨⟨(R Z614 u74 74),Z5284,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1572,Z7128,Z1572,Z1572⟩,(R u112 Z2433 112),Z3722⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R (R Z7489 u21 21) u85 85),Z1818,Z1818⟩,(R (R Z2887 u118 118) u119 119),Z3991⟩,⟨⟨(R Z1172 u21 21),Z6288,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2064 112),(R (R (R Z7685 u21 21) u85 85) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3260 u125 125),Z4383⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4920,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1420 32),(R Z6839 u4 4),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2295,Z3553⟩,⟨⟨Z660,Z5431,Z660,Z660⟩,⟨(R u96 Z1604 96),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2478 112),Z3769⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5859,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1863,(R (R Z7572 u21 21) u85 85),Z1863,Z1863⟩,(R (R Z3023 u51 51) u57 57),Z4119⟩,⟨⟨(R u32 Z1221 32),(R (R Z6454 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7822 u125 125),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3321,Z4477⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4613,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z6512,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z2199,Z3412⟩,⟨⟨Z405,Z5116,Z405,Z405⟩,⟨(R Z1487 u21 21),(R (R (R Z6979 u21 21) u85 85) u122 122),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R u48 Z2362 48),Z3632⟩,⟨⟨(R Z723 u74 74),Z5537,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),(R (R Z7336 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2672,Z3848⟩,⟨⟨Z1024,(R (R Z6026 u4 4) u125 125),Z1024,Z1024⟩,⟨(R u101 Z1959 101),(R (R (R Z7647 u21 21) u85 85) u118 118),(R u101 Z1959 101),(R u101 Z1959 101)⟩,(R Z3101 u122 122),Z4223⟩⟩,⟨⟨⟨Z263,Z4691,Z263,Z263⟩,⟨(R (R Z1357 u74 74) u122 122),(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),(R (R Z1357 u74 74) u122 122),(R (R Z1357 u74 74) u122 122)⟩,Z2230,Z3451⟩,⟨⟨(R Z535 u9 9),Z5230,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1534 32),(R Z7104 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2404 48),Z3683⟩,⟨⟨Z773,Z5679,Z773,Z773⟩,⟨Z1765,(R (R Z7425 u21 21) u85 85),Z1765,Z1765⟩,Z2795,Z3870⟩,⟨⟨(R Z1116 u21 21),(R Z6176 u74 74),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2032 48),(R (R Z7671 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R (R Z3205 u118 118) u122 122) u125 125),Z4319⟩⟩,⟨⟨⟨Z314,Z4751,Z314,Z314⟩,⟨Z1397,(R Z6816 u4 4),Z1397,Z1397⟩,(R u48 Z2260 48),Z3501⟩,⟨⟨Z621,Z5305,Z621,Z621⟩,⟨(R u32 Z1576 32),(R Z7136 u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2437 112),Z3739⟩,⟨⟨Z894,Z5760,Z894,Z894⟩,⟨(R Z1843 u4 4),(R (R Z7503 u21 21) u85 85),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2959,Z4017⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6304 u21 21) u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2071 112),(R Z7738 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u48 (R u32 Z3274 32) 48),Z4395⟩⟩,⟨⟨⟨Z356,Z4978,Z356,Z356⟩,⟨(R u32 Z1431 32),(R (R Z6865 u4 4) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2316 u37 37),Z3561⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5435,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1624,(R (R (R Z7232 u21 21) u74 74) u85 85),Z1624,Z1624⟩,(R u112 Z2482 112),Z3793⟩,⟨⟨(R u67 Z968 67),Z5870,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1869,(R (R Z7576 u21 21) u85 85),Z1869,Z1869⟩,Z3035,Z4147⟩,⟨⟨(R u96 Z1236 96),(R (R Z6459 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,(R Z7832 u125 125),Z2144,Z2144⟩,Z3326,Z4501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4529,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u96 Z1245 96),(R (R Z6472 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2156,Z3335⟩,⟨⟨(R Z379 u4 4),Z5056,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1446 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u101 Z2332 101),Z3591⟩,⟨⟨Z678,Z5440,Z678,Z678⟩,⟨(R u96 Z1643 96),(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3821⟩,⟨⟨Z990,(R (R Z5964 u4 4) u74 74),Z990,Z990⟩,⟨(R u117 (R u101 Z1911 101) 117),(R (R Z7634 u21 21) u85 85),(R u117 (R u101 Z1911 101) 117),(R u117 (R u101 Z1911 101) 117)⟩,(R Z3050 u115 115),Z4187⟩⟩,⟨⟨⟨Z186,Z4639,Z186,Z186⟩,⟨Z1315,(R (R Z6680 u118 118) u122 122),Z1315,Z1315⟩,Z2211,Z3424⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5147,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1504,(R (R (R Z7041 u21 21) u74 74) u85 85),Z1504,Z1504⟩,(R u112 Z2377 112),Z3642⟩,⟨⟨Z738,Z5582,Z738,Z738⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7341 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2677 u114 114) u115 115),Z3857⟩,⟨⟨Z1031,(R (R Z6056 u21 21) u85 85),Z1031,Z1031⟩,⟨Z1994,(R (R Z7653 u21 21) u85 85),Z1994,Z1994⟩,Z3115,Z4241⟩⟩,⟨⟨⟨Z289,Z4711,Z289,Z289⟩,⟨Z1371,(R (R Z6774 u4 4) u118 118),Z1371,Z1371⟩,Z2240,Z3458⟩,⟨⟨Z557,Z5253,Z557,Z557⟩,⟨(R u96 Z1549 96),(R (R Z7112 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2410 48),Z3701⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5707,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7432 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z2810 u51 51) u53 53),Z3881⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6216 u74 74) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2044 48),(R (R (R (R Z7678 u21 21) u85 85) u118 118) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3222,Z4351⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4854,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1402,(R (R (R Z6823 u4 4) u21 21) u85 85),Z1402,Z1402⟩,(R u112 Z2275 112),Z3510⟩,⟨⟨Z634,Z5362,Z634,Z634⟩,⟨(R u32 Z1581 32),(R Z7158 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2471 48),Z3760⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5815,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1848,(R (R (R Z7509 u21 21) u85 85) u122 122),Z1848,Z1848⟩,(R (R Z2971 u50 50) u57 57),Z4053⟩,⟨⟨(R u32 Z1206 32),(R (R Z6402 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7783 u119 119),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R u112 (R u96 Z3306 96) 112),Z4411⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4541,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z6480 u21 21) u85 85) u119 119),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R Z2184 u74 74),Z3375⟩,⟨⟨Z386,Z5064,Z386,Z386⟩,⟨(R u96 Z1456 96),(R (R Z6959 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2348,Z3614⟩,⟨⟨Z695,Z5459,Z695,Z695⟩,⟨(R u96 Z1647 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2647,Z3828⟩,⟨⟨(R Z1012 u4 4),(R (R (R Z5983 u4 4) u21 21) u85 85),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1943,(R (R (R Z7639 u21 21) u85 85) u119 119),Z1943,Z1943⟩,Z3075,Z4199⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4649,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1324,(R (R Z6731 u4 4) u74 74),Z1324,Z1324⟩,Z2217,Z3434⟩,⟨⟨Z512,Z5189,Z512,Z512⟩,⟨(R (R Z1517 u85 85) u125 125),(R Z7065 u122 122),(R (R Z1517 u85 85) u125 125),(R (R Z1517 u85 85) u125 125)⟩,(R u112 Z2387 112),Z3649⟩,⟨⟨Z742,Z5603,Z742,Z742⟩,⟨(R (R Z1736 u2 2) u50 50),Z7398,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z2748,Z3861⟩,⟨⟨Z1039,(R (R Z6122 u21 21) u85 85),Z1039,Z1039⟩,⟨(R u101 Z2004 101),(R (R (R Z7657 u21 21) u85 85) u122 122),(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R (R Z3130 u53 53) u57 57),Z4249⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4719,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1380,(R Z6782 u4 4),Z1380,Z1380⟩,(R u48 Z2247 48),Z3464⟩,⟨⟨(R Z590 u4 4),Z5266,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1559 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2430 112),Z3708⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5738,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u67 Z1800 67),(R Z7450 u122 122),(R u67 Z1800 67),(R u67 Z1800 67)⟩,Z2865,Z3886⟩,⟨⟨(R Z1147 u118 118),(R (R Z6247 u21 21) u85 85),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2050 48),(R (R (R (R Z7682 u21 21) u85 85) u119 119) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3236,Z4367⟩⟩,⟨⟨⟨Z335,Z4904,Z335,Z335⟩,⟨Z1411,(R (R (R Z6827 u4 4) u21 21) u85 85),Z1411,Z1411⟩,(R u112 Z2285 112),Z3531⟩,⟨⟨Z647,Z5414,Z647,Z647⟩,⟨(R u96 Z1601 96),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2475 112),Z3764⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5837,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1857,(R (R Z7568 u21 21) u85 85),Z1857,Z1857⟩,Z3009,Z4093⟩,⟨⟨(R u32 Z1216 32),(R (R Z6450 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7791 u119 119) u122 122),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3318,Z4445⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4575,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R (R Z6489 u21 21) u85 85) u125 125),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R (R Z2188 u74 74) u122 122),Z3395⟩,⟨⟨Z401,Z5071,Z401,Z401⟩,⟨Z1473,(R (R Z6975 u21 21) u85 85),Z1473,Z1473⟩,(R u48 Z2352 48),Z3618⟩,⟨⟨(R Z719 u74 74),Z5505,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1651 96),(R (R Z7332 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2651 u50 50) u51 51),Z3832⟩,⟨⟨Z1017,(R (R Z6012 u4 4) u118 118),Z1017,Z1017⟩,⟨(R u101 Z1954 101),(R (R Z7643 u21 21) u85 85),(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z3087,Z4215⟩⟩,⟨⟨⟨Z257,Z4681,Z257,Z257⟩,⟨Z1335,(R Z6742 u4 4),Z1335,Z1335⟩,Z2227,Z3441⟩,⟨⟨Z531,Z5211,Z531,Z531⟩,⟨(R u32 Z1522 32),(R (R Z7083 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2401,Z3656⟩,⟨⟨Z749,Z5658,Z749,Z749⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7421,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2756 u50 50) u53 53),Z3866⟩,⟨⟨Z1108,(R Z6156 u119 119),Z1108,Z1108⟩,⟨(R u101 Z2018 101),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z3181,Z4299⟩⟩,⟨⟨⟨Z308,Z4729,Z308,Z308⟩,⟨Z1389,(R Z6808 u4 4),Z1389,Z1389⟩,(R u48 Z2254 48),Z3495⟩,⟨⟨Z616,Z5298,Z616,Z616⟩,⟨(R u32 Z1573 32),(R Z7133 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2434 112),Z3724⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5746,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,Z7491,Z1820,Z1820⟩,(R (R Z2890 u118 118) u119 119),Z3993⟩,⟨⟨(R Z1195 u85 85),(R Z6290 u125 125),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),(R (R (R (R Z7686 u21 21) u85 85) u122 122) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3261 u119 119) u125 125),Z4387⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4932,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1425 32),(R Z6849 u4 4),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2301,Z3555⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5432,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2479 112),Z3771⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5862,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1864,(R (R (R Z7573 u21 21) u85 85) u118 118),Z1864,Z1864⟩,(R (R Z3025 u51 51) u57 57),Z4121⟩,⟨⟨(R u96 Z1229 96),(R (R Z6456 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R Z7826 u118 118) u125 125),Z2136,Z2136⟩,Z3323,Z4483⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z4627,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z6552 u118 118),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,Z2203,Z3413⟩,⟨⟨Z471,Z5122,Z471,Z471⟩,⟨(R Z1488 u21 21),(R (R Z6980 u21 21) u85 85),(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R u48 Z2363 48),Z3635⟩,⟨⟨Z724,Z5540,Z724,Z724⟩,⟨(R u96 Z1655 96),(R (R Z7337 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2673,Z3852⟩,⟨⟨Z1025,Z6040,Z1025,Z1025⟩,⟨Z1963,(R (R (R Z7648 u21 21) u85 85) u119 119),Z1963,Z1963⟩,Z3103,Z4225⟩⟩,⟨⟨⟨Z267,Z4695,Z267,Z267⟩,⟨(R (R Z1358 u74 74) u122 122),(R (R Z6753 u4 4) u74 74),(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,Z2231,Z3452⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5234,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z7107 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2406 48),Z3684⟩,⟨⟨Z774,Z5686,Z774,Z774⟩,⟨Z1770,(R (R Z7428 u21 21) u85 85),Z1770,Z1770⟩,Z2796,Z3874⟩,⟨⟨(R Z1119 u21 21),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2035 48),(R (R (R Z7672 u21 21) u85 85) u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R (R Z3206 u118 118) u122 122) u125 125),Z4327⟩⟩,⟨⟨⟨Z315,Z4773,Z315,Z315⟩,⟨Z1398,(R (R (R Z6818 u4 4) u21 21) u85 85),Z1398,Z1398⟩,(R u48 Z2261 48),Z3503⟩,⟨⟨Z622,Z5306,Z622,Z622⟩,⟨(R u32 Z1577 32),Z7139,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2453,Z3741⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5785,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1844 u4 4),(R (R Z7505 u21 21) u85 85),(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z2962,Z4019⟩,⟨⟨(R Z1199 u119 119),Z6315,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2073 112),(R Z7740 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3280 32) 48),Z4399⟩⟩,⟨⟨⟨Z357,Z5001,Z357,Z357⟩,⟨(R u32 Z1432 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2318,Z3564⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5436,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2483 112),Z3794⟩,⟨⟨(R u67 Z970 67),Z5871,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1870,(R (R (R Z7577 u21 21) u85 85) u125 125),Z1870,Z1870⟩,Z3044,Z4155⟩,⟨⟨(R u96 Z1238 96),(R (R Z6460 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2145,(R (R Z7851 u119 119) u125 125),Z2145,Z2145⟩,Z3327,Z4509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4531,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u96 Z1247 96),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2162,Z3337⟩,⟨⟨Z380,Z5058,Z380,Z380⟩,⟨(R u96 Z1450 96),(R (R Z6934 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2334,Z3595⟩,⟨⟨Z679,Z5441,Z679,Z679⟩,⟨(R u96 Z1644 96),(R (R Z7260 u74 74) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2628,Z3823⟩,⟨⟨Z991,(R Z5980 u4 4),Z991,Z991⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R Z7636 u21 21) u85 85),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,(R (R Z3051 u115 115) u121 121),Z4189⟩⟩,⟨⟨⟨Z187,Z4643,Z187,Z187⟩,⟨Z1316,(R (R Z6686 u118 118) u125 125),Z1316,Z1316⟩,Z2212,Z3427⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5164,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1514 u85 85) u125 125),(R Z7042 u74 74),(R (R Z1514 u85 85) u125 125),(R (R Z1514 u85 85) u125 125)⟩,(R u112 Z2378 112),Z3644⟩,⟨⟨Z739,Z5583,Z739,Z739⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7342 u21 21) u85 85) u125 125),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2678 u114 114) u115 115),Z3858⟩,⟨⟨Z1034,(R Z6084 u118 118),Z1034,Z1034⟩,⟨Z1996,(R (R Z7654 u21 21) u85 85),Z1996,Z1996⟩,Z3121,Z4243⟩⟩,⟨⟨⟨Z293,Z4713,Z293,Z293⟩,⟨Z1374,(R Z6777 u4 4),Z1374,Z1374⟩,Z2241,Z3460⟩,⟨⟨(R Z561 u73 73),Z5257,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1556 96),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2411 48),Z3703⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5712,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z7433 u21 21) u85 85) u125 125),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z2813 u51 51) u53 53),Z3882⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R Z6224 u74 74) u122 122),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2045 48),(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3223,Z4353⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4875,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1404,(R (R (R (R Z6824 u4 4) u21 21) u85 85) u118 118),Z1404,Z1404⟩,(R u112 Z2279 112),Z3512⟩,⟨⟨(R Z639 u9 9),Z5368,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1582 32),(R Z7162 u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2472 112),Z3761⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5816,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1850,(R (R Z7510 u21 21) u85 85),Z1850,Z1850⟩,Z2999,Z4067⟩,⟨⟨(R u32 Z1209 32),(R (R Z6403 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7786 u125 125),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R u112 (R u96 Z3309 96) 112),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4547,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R (R Z6481 u21 21) u85 85) u122 122),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R (R Z2185 u74 74) u122 122),Z3385⟩,⟨⟨Z391,Z5065,Z391,Z391⟩,⟨(R u96 Z1457 96),(R (R Z6971 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2349 48),Z3615⟩,⟨⟨Z697,Z5480,Z697,Z697⟩,⟨(R u96 Z1648 96),Z7305,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2648,Z3829⟩,⟨⟨(R Z1014 u4 4),(R Z5996 u4 4),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1946 u37 37),(R (R (R Z7640 u21 21) u85 85) u122 122),(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z3077,Z4205⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4657,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1327,(R (R (R Z6736 u4 4) u21 21) u85 85),Z1327,Z1327⟩,Z2218,Z3436⟩,⟨⟨Z518,Z5192,Z518,Z518⟩,⟨(R (R Z1518 u85 85) u125 125),(R Z7067 u125 125),(R (R Z1518 u85 85) u125 125),(R (R Z1518 u85 85) u125 125)⟩,(R u112 Z2388 112),Z3651⟩,⟨⟨Z743,Z5624,Z743,Z743⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7399 u21 21) u85 85),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z2749,Z3862⟩,⟨⟨Z1040,(R (R Z6124 u21 21) u85 85),Z1040,Z1040⟩,⟨(R u101 Z2007 101),(R (R Z7658 u21 21) u85 85),(R u101 Z2007 101),(R u101 Z2007 101)⟩,(R (R Z3131 u53 53) u57 57),Z4251⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4721,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1382,(R (R (R Z6794 u4 4) u21 21) u85 85),Z1382,Z1382⟩,(R u48 Z2248 48),Z3465⟩,⟨⟨(R Z591 u4 4),Z5267,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1560 96),(R (R (R Z7117 u21 21) u85 85) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2431 112),Z3716⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5743,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u67 Z1809 67),Z7455,(R u67 Z1809 67),(R u67 Z1809 67)⟩,Z2866,Z3981⟩,⟨⟨Z1154,(R (R Z6248 u21 21) u85 85),Z1154,Z1154⟩,⟨(R u112 Z2058 112),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3258 u119 119) u125 125),Z4379⟩⟩,⟨⟨⟨Z336,Z4916,Z336,Z336⟩,⟨Z1412,(R (R (R (R Z6828 u4 4) u21 21) u85 85) u125 125),Z1412,Z1412⟩,(R u112 Z2286 112),Z3536⟩,⟨⟨Z648,Z5417,Z648,Z648⟩,⟨(R u96 Z1602 96),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2476 112),Z3765⟩,⟨⟨Z936,Z5849,Z936,Z936⟩,⟨Z1858,(R (R Z7569 u21 21) u85 85),Z1858,Z1858⟩,Z3018,Z4097⟩,⟨⟨(R u32 Z1218 32),(R (R Z6452 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7792 u119 119),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3319,Z4457⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4579,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R (R Z6490 u21 21) u85 85) u125 125),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,Z2189,Z3397⟩,⟨⟨Z403,Z5072,Z403,Z403⟩,⟨Z1479,(R (R Z6976 u21 21) u85 85),Z1479,Z1479⟩,(R u48 Z2359 48),Z3619⟩,⟨⟨(R Z720 u74 74),Z5508,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1652 96),(R (R Z7333 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2652 u50 50) u51 51),Z3842⟩,⟨⟨Z1018,(R (R Z6016 u4 4) u119 119),Z1018,Z1018⟩,⟨(R u101 Z1955 101),(R (R Z7645 u21 21) u85 85),(R u101 Z1955 101),(R u101 Z1955 101)⟩,(R Z3099 u122 122),Z4217⟩⟩,⟨⟨⟨Z261,Z4685,Z261,Z261⟩,⟨Z1338,(R (R Z6745 u4 4) u122 122),Z1338,Z1338⟩,Z2228,Z3445⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5217,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2402 48),Z3660⟩,⟨⟨Z771,Z5662,Z771,Z771⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7423 u21 21) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R Z2757 u50 50) u53 53),Z3868⟩,⟨⟨Z1113,(R Z6166 u125 125),Z1113,Z1113⟩,⟨(R Z2028 u119 119),(R (R (R Z7669 u21 21) u85 85) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3182,Z4303⟩⟩,⟨⟨⟨Z309,Z4731,Z309,Z309⟩,⟨Z1390,(R Z6809 u4 4),Z1390,Z1390⟩,(R u48 Z2255 48),Z3496⟩,⟨⟨(R Z617 u74 74),Z5303,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1574 32),(R Z7134 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2435 112),Z3733⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5748,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R (R Z7501 u21 21) u85 85),Z1821,Z1821⟩,(R Z2892 u118 118),Z3995⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z6301 u21 21) u85 85),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2067 112),(R (R (R Z7687 u21 21) u85 85) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3262 u119 119),Z4389⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4953,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1426 32),(R (R Z6852 u4 4) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2307,Z3559⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5433,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2480 112),Z3773⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5864,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1865,(R (R (R Z7574 u21 21) u85 85) u119 119),Z1865,Z1865⟩,Z3031,Z4131⟩,⟨⟨(R u96 Z1232 96),(R (R Z6457 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2138,(R (R Z7829 u119 119) u125 125),Z2138,Z2138⟩,Z3324,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u67 Z177 67),Z4631,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1307,(R Z6582 u118 118),Z1307,Z1307⟩,Z2204,Z3418⟩,⟨⟨Z472,Z5137,Z472,Z472⟩,⟨Z1489,(R (R (R Z6981 u21 21) u85 85) u125 125),Z1489,Z1489⟩,(R u48 Z2364 48),Z3637⟩,⟨⟨Z735,Z5541,Z735,Z735⟩,⟨(R u96 Z1656 96),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2674,Z3854⟩,⟨⟨Z1027,(R (R Z6053 u21 21) u85 85),Z1027,Z1027⟩,⟨Z1968,(R (R (R Z7649 u21 21) u85 85) u122 122),Z1968,Z1968⟩,(R Z3104 u122 122),Z4229⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4697,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6764 u4 4),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,Z2237,Z3454⟩,⟨⟨Z544,Z5236,Z544,Z544⟩,⟨(R u96 Z1546 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2407 48),Z3688⟩,⟨⟨Z775,Z5692,Z775,Z775⟩,⟨(R Z1786 u51 51),(R (R (R Z7429 u21 21) u85 85) u118 118),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2797,Z3875⟩,⟨⟨Z1121,(R (R (R Z6186 u21 21) u74 74) u85 85),Z1121,Z1121⟩,⟨(R u48 Z2038 48),(R (R (R Z7674 u21 21) u85 85) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3207 u122 122) u125 125),Z4333⟩⟩,⟨⟨⟨Z316,Z4779,Z316,Z316⟩,⟨Z1399,(R (R (R Z6819 u4 4) u21 21) u85 85),Z1399,Z1399⟩,(R u112 Z2269 112),Z3505⟩,⟨⟨Z627,Z5309,Z627,Z627⟩,⟨(R u32 Z1578 32),(R Z7140 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2457 48),Z3756⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5788,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1845,(R (R Z7506 u21 21) u85 85),Z1845,Z1845⟩,(R (R Z2967 u50 50) u57 57),Z4035⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z6348 u125 125),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2074 112),(R (R Z7759 u118 118) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3283 32) 48),Z4403⟩⟩,⟨⟨⟨(R Z374 u4 4),Z5007,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1440 96),Z6892,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2319 u37 37),Z3566⟩,⟨⟨Z671,Z5437,Z671,Z671⟩,⟨(R u32 Z1629 32),(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2484 112),Z3810⟩,⟨⟨(R u67 Z979 67),Z5872,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u101 Z1899 101),Z7578,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z3046 u115 115) u121 121),Z4159⟩,⟨⟨(R u96 Z1241 96),(R (R Z6465 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2146,Z3328,Z4511⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21014 ok21014)
