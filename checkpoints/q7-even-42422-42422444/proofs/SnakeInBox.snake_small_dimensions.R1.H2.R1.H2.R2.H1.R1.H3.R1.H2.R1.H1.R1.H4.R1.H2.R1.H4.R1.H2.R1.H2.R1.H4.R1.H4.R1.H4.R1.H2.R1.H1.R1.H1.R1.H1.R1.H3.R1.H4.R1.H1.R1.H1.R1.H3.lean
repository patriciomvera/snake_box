import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s20898 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 8043681238323460374586) (lf 106505) (lf 106505)) (node (lf 1126004373065261226) (lf 9224479997138087886856) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1777873) (lf 9076897056040585953322) (lf 1777873) (lf 1777873)) (lf 3227987)) (node (node (lf 118759605141657) (lf 1157533965012746248) (lf 118759605141657) (lf 118759605141657)) (node (lf 1468220762757857351) (lf 9530130446) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 130307900154029) (lf 5829873768000938803216)) (node (node (lf 97318121824393) (lf 127554154201110) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448523) (lf 11409178666) (lf 14027448523) (lf 14027448523)) (lf 113643749955258445950812216) (lf 8855274910680699322396)) (node (node (lf 3288702993) (lf 1157552661139882058) (lf 3288702993) (lf 3288702993)) (node (lf 16711885015) (lf 882795691481792538) (lf 16711885015) (lf 16711885015)) (lf 3522833) (lf 9298239969427482083368))) (node (node (node (lf 109961364504713) (lf 1135009369135480890) (lf 109961364504713) (lf 109961364504713)) (node (lf 16980091053) (lf 16509747212) (lf 16980091053) (lf 16980091053)) (node (lf 16577781959) (lf 9224434997425697816650) (lf 16577781959) (lf 16577781959)) (lf 3228003)) (node (node (lf 120958896832669) (lf 141300532297740) (lf 120958896832669) (lf 120958896832669)) (node (lf 57729259970569) (lf 1044913185855520782) (lf 57729259970569) (lf 57729259970569)) (lf 131957100691630) (lf 5829873772398985314328)) (node (node (lf 10994736881380318609451) (lf 1157518573728776228) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 16174948559) (lf 127556637229126) (lf 16174948559) (lf 16174948559)) (lf 67627146502203) (lf 6862945487022662680606)) (node (node (lf 1532085) (lf 1157562559026380908) (lf 1532085) (lf 1532085)) (node (lf 122060556427466) (lf 1126008766681628698) (lf 122060556427466) (lf 122060556427466)) (lf 3490077) (lf 9298086849239174463532))) (node (node (node (lf 43433863553039) (lf 8043744299713359953998) (lf 43433863553039) (lf 43433863553039)) (node (lf 516153) (lf 1125990074983677964) (lf 516153) (lf 516153)) (lf 132506789159081) (lf 3277173)) (node (node (lf 1319069) (lf 141296774299662) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 11140382746) (lf 1663051) (lf 1663051)) (lf 68727597867061) (lf 6641539521041959993372)) (node (node (lf 90673421238059478307651596) (lf 1157554857747251238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771141) (lf 135255500439656) (lf 134704738771141) (lf 134704738771141)) (lf 139105067245805) (lf 7896044219945569435678)) (node (node (lf 65424633159703) (lf 9126985736) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353243) (lf 7453376408669798318116) (lf 16980353243) (lf 16980353243)) (lf 3391789) (lf 1116988373556199470))) (node (node (node (lf 792721505079378056) (lf 1117012562812010586) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1515681) (lf 1107996566926999564) (lf 1515681) (lf 1515681)) (lf 15906726059) (lf 3277179)) (node (node (lf 127005875314855) (lf 13288874054) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 11006525476) (lf 42336231399437) (lf 42336231399437)) (lf 69827109511255) (lf 8043555121041219354652)) (node (node (lf 97318524510375) (lf 141300398178372) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804653068487) (lf 909817289648668694) (lf 135804653068487) (lf 135804653068487)) (lf 2105593) (lf 1134993975972691998)) (node (node (lf 12416622761) (lf 1125974681820807176) (lf 12416622761) (lf 12416622761)) (node (lf 778333) (lf 8707755006783841157158) (lf 778333) (lf 778333)) (lf 3211591) (lf 8043708257722201391158)))) (node (node (node (node (lf 565261) (lf 8043735281518988918842) (lf 565261) (lf 565261)) (node (lf 8389107771) (lf 180236) (lf 8389107771) (lf 8389107771)) (node (lf 1712289) (lf 9224281871739832057924) (lf 1712289) (lf 1712289)) (lf 3391829)) (node (node (lf 50031738724379) (lf 1098966828892192776) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 137448483930126) (lf 118211393167559) (lf 118211393167559)) (lf 139104127393965) (lf 6862900443329807499280)) (node (node (lf 128104984289445) (lf 141298250317850) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972615) (lf 135251339690026) (lf 14966972615) (lf 14966972615)) (lf 9445854497302006923448) (lf 8043681221830785957916)) (node (node (lf 7583703057) (lf 1157562556744679498) (lf 7583703057) (lf 7583703057)) (node (lf 16711885001) (lf 1044925280483049498) (lf 16711885001) (lf 16711885001)) (lf 3326231) (lf 7896026213243641315372))) (node (node (node (lf 1946296333) (lf 918844283602698312) (lf 1946296333) (lf 1946296333)) (node (lf 8523341883) (lf 93461307146252) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642313) (lf 1126029657402867794) (lf 66528037642313) (lf 66528037642313)) (lf 3211625)) (node (node (lf 52228882915351) (lf 141302814277644) (lf 52228882915351) (lf 52228882915351)) (node (lf 128106595147973) (lf 11006148630) (lf 128106595147973) (lf 128106595147973)) (lf 128658297176238) (lf 6862900447727854010392)) (node (node (lf 102816082665643) (lf 141298250694692) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948553) (lf 13556662346) (lf 16174948553) (lf 16174948553)) (lf 138555311210682) (lf 6862972508620426952734)) (node (node (lf 11363716799950966136868) (lf 9126903816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 137453853434058) (lf 1126029657402867738) (lf 137453853434058) (lf 137453853434058)) (lf 3260711) (lf 981879285223211052))) (node (node (node (lf 113260302041231) (lf 9298140914424935563348) (lf 113260302041231) (lf 113260302041231)) (node (lf 466993) (lf 1062940778772611084) (lf 466993) (lf 466993)) (lf 1080992019110232232) (lf 3277175)) (node (node (lf 3020234789) (lf 1318934) (lf 3020234789) (lf 3020234789)) (node (lf 1486246156383649867) (lf 13556596762) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1675407239156768820) (lf 7600770212876601507868)) (node (node (lf 103915460059301) (lf 1157533967294447658) (lf 103915460059301) (lf 103915460059301)) (node (lf 134155184308437) (lf 137454792163436) (lf 134155184308437) (lf 134155184308437)) (lf 9445872513899808129212) (lf 9297996769550045495326)) (node (node (lf 1107989974287311014) (lf 107761266884616) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16980353229) (lf 909817290185850916) (lf 16980353229) (lf 16980353229)) (lf 3391797) (lf 7527172400960118521908))) (node (node (node (lf 30238650343447) (lf 1135043453995942008) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105505) (lf 134148203888652) (lf 2105505) (lf 2105505)) (lf 16846250187) (lf 3441021)) (node (node (lf 126456052383911) (lf 2105426) (lf 126456052383911) (lf 126456052383911)) (node (lf 100344827939109294114897932) (lf 93469628776486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1684415537923154006) (lf 8043564128240474112028)) (node (node (lf 96218744414351) (lf 1157560357318737988) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254427492550) (lf 1062940778772611094) (lf 135254427492550) (lf 135254427492550)) (lf 3318163) (lf 8855256902879259574312)) (node (node (lf 16711622825) (lf 765686708946944008) (lf 16711622825) (lf 16711622825)) (node (lf 761937) (lf 8560181056392919564330) (lf 761937) (lf 761937)) (lf 3342663) (lf 8043744286519220420662)))) (node (node (node (node (lf 4899151881) (lf 8855419042361449857082) (lf 4899151881) (lf 4899151881)) (node (lf 8389107757) (lf 11408850956) (lf 8389107757) (lf 8389107757)) (node (lf 1917158) (lf 9224281872839343685702) (lf 1917158) (lf 1917158)) (lf 3408225)) (node (node (lf 33537051025421) (lf 88520215609356) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646665) (lf 738668409717555214) (lf 1646665) (lf 1646665)) (lf 1135037413930401964) (lf 7896026197850478526480)) (node (node (lf 6789194545579406164104) (lf 108860308766746) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 13154009156) (lf 5436465169) (lf 5436465169)) (lf 69827377979483) (lf 8043735265026314502172)) (node (node (lf 16174686383) (lf 141304022384722) (lf 16174686383) (lf 16174686383)) (node (lf 67626341195851) (lf 1044926379994693658) (lf 67626341195851) (lf 67626341195851)) (lf 3473689) (lf 9297996777246626889772))) (node (node (node (lf 42334217707533) (lf 1135017065716875336) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341855) (lf 127550328356876) (lf 8523341855) (lf 8523341855)) (lf 1621361844068098088) (lf 3285391)) (node (node (lf 122058542678175) (lf 137449758998540) (lf 122058542678175) (lf 122058542678175)) (node (lf 114912455598217) (lf 13288128534) (lf 114912455598217) (lf 114912455598217)) (lf 13577380161131920359472) (lf 918817895323631640)) (node (node (lf 128654538801323) (lf 1125990077601628196) (lf 128654538801323) (lf 128654538801323)) (node (lf 185823505580115) (lf 135253487173706) (lf 185823505580115) (lf 185823505580115)) (lf 68727732084845) (lf 8043591150937750011934)) (node (node (lf 16443187381) (lf 909801896485683208) (lf 16443187381) (lf 16443187381)) (node (lf 6241869853) (lf 8707628904894762926116) (lf 6241869853) (lf 6241869853)) (lf 3457321) (lf 7896026214343152943150))) (node (node (node (lf 9346855575561) (lf 9298140915524447191126) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564857) (lf 93463991631884) (lf 1564857) (lf 1564857)) (lf 7315742795) (lf 3424633)) (node (node (lf 11544101029) (lf 2105370) (lf 11544101029) (lf 11544101029)) (node (lf 129207314800843) (lf 16375513114) (lf 129207314800843) (lf 129207314800843)) (lf 136905641074869) (lf 8855148809891132719132)) (node (node (lf 846773498580123812) (lf 1157554858015686698) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1761367) (lf 91262015455254) (lf 1761367) (lf 1761367)) (lf 14093889002893577273406) (lf 8043708244528061857822)) (node (node (lf 8120639541) (lf 129751499767816) (lf 8120639541) (lf 8120639541)) (node (lf 8523604055) (lf 1125990074984054820) (lf 8523604055) (lf 8523604055)) (lf 3350935) (lf 7896044233139708969014))) (node (node (node (lf 1252047977422454807) (lf 134151224172660) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 5704851525) (lf 1126035154961088524) (lf 5704851525) (lf 5704851525)) (lf 68727060930637) (lf 3359103)) (node (node (lf 57728185999399) (lf 16510099574) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629957) (lf 11140743206) (lf 130306960629957) (lf 130306960629957)) (lf 136905775308983) (lf 7896026204447548293148)) (node (node (lf 12819226791) (lf 141300532396102) (lf 12819226791) (lf 12819226791)) (node (lf 5973401625) (lf 891806189405683734) (lf 5973401625) (lf 5973401625)) (lf 3482023) (lf 9297996775047603634216)) (node (node (lf 67623924883483) (lf 9002902895471056437256) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827033) (lf 8707773023381373927466) (lf 1827033) (lf 1827033)) (lf 3244363) (lf 8855419040162426601526)))) (node (node (node (node (lf 110511187435657) (lf 9298239979323086733370) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685107357) (lf 671756) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 9224480031222948347974) (lf 15638257831) (lf 15638257831)) (lf 3514795)) (node (node (lf 12617777309) (lf 141298250317836) (lf 12617777309) (lf 12617777309)) (node (lf 57729796874311) (lf 8707754993589701623822) (lf 57729796874311) (lf 57729796874311)) (lf 16174932143) (lf 918813497277120528)) (node (node (lf 1400875) (lf 141303082745882) (lf 1400875) (lf 1400875)) (node (lf 5436416017) (lf 135253084520516) (lf 5436416017) (lf 5436416017)) (lf 68727731871803) (lf 9298140883638609985564)) (node (node (lf 11879653521) (lf 1157562558757945448) (lf 11879653521) (lf 11879653521)) (node (lf 67626072629275) (lf 909834881834975258) (lf 67626072629275) (lf 67626072629275)) (lf 3293467) (lf 8043699245025388494892))) (node (node (node (lf 42334217805837) (lf 1080976069211586636) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292335) (lf 882795691481792524) (lf 12819292335) (lf 12819292335)) (lf 136904835915977) (lf 3482023)) (node (node (lf 270365) (lf 1157515273717448718) (lf 270365) (lf 270365)) (node (lf 8560262142083443769540) (lf 16375513110) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16174948529) (lf 1134990677437808664)) (node (node (lf 24741897609229) (lf 1157533967026012198) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045651) (lf 16375513170) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672658419772) (lf 7379535385880762466334)) (node (node (lf 134702591025317) (lf 6051171642093026263048) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241755165) (lf 882795692421578788) (lf 6241755165) (lf 6241755165)) (lf 3244331) (lf 837765196658720814))) (node (node (node (lf 82209907429036952849072140) (lf 1135024762298269782) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548473) (lf 909834881834975244) (lf 1548473) (lf 1548473)) (lf 7181262891) (lf 3539321)) (node (node (lf 161631296618535) (lf 11408850977) (lf 161631296618535) (lf 161631296618535)) (node (lf 128657491869899) (lf 93469494558756) (lf 128657491869899) (lf 128657491869899)) (lf 136355885252788) (lf 6862945485923151052828)) (node (node (lf 1433647) (lf 891820483057057825) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 134148203429910) (lf 47834326425623) (lf 47834326425623)) (lf 1056893) (lf 9150566932148176764958)) (node (node (lf 12416639157) (lf 891787497707847688) (lf 12416639157) (lf 12416639157)) (node (lf 14967070879) (lf 9224480012531250675748) (lf 14967070879) (lf 14967070879)) (lf 3473729) (lf 9150485880549023481910))) (node (node (node (lf 10330428900450345598984) (lf 10805641224) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14228717765) (lf 93468018163726) (lf 14228717765) (lf 14228717765)) (lf 13429788191944845393964) (lf 3473791)) (node (node (lf 97318121824421) (lf 17247191062) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 137450094542886) (lf 1695823) (lf 1695823)) (lf 135805122822326) (lf 7527109337371195686940)) (node (node (lf 3288719405) (lf 1157559257941311558) (lf 3288719405) (lf 3288719405)) (node (lf 5973286937) (lf 111056177938454) (lf 5973286937) (lf 5973286937)) (lf 3408145) (lf 918826691416653864)) (node (node (lf 12819325099) (lf 1062924286098554888) (lf 12819325099) (lf 12819325099)) (node (lf 1810649) (lf 1098971775352061994) (lf 1810649) (lf 1810649)) (lf 3457357) (lf 1080963974583681078))))) (node (node (node (node (node (lf 303113) (lf 8043699252721969889338) (lf 303113) (lf 303113)) (node (lf 4094124085) (lf 9529573388) (lf 4094124085) (lf 4094124085)) (node (lf 2105561) (lf 9224471008630530801706) (lf 2105561) (lf 2105561)) (lf 3277139)) (node (node (lf 972878685320454280) (lf 141296371646472) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 179225630408775) (lf 127552879132686) (lf 179225630408775) (lf 179225630408775)) (lf 139104396091597) (lf 6862891436130552741904)) (node (node (lf 101716168335497) (lf 141302814277654) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448519) (lf 127554758180906) (lf 14027448519) (lf 14027448519)) (lf 113643749955257345633878072) (lf 9150422815860589019164)) (node (node (lf 7583703085) (lf 1157554860163170378) (lf 7583703085) (lf 7583703085)) (node (lf 14564368585) (lf 891802890870751258) (lf 14564368585) (lf 14564368585)) (lf 3211543) (lf 9298275998224501112872))) (node (node (node (lf 109962438246537) (lf 8855355999663247949896) (lf 109962438246537) (lf 109962438246537)) (node (lf 16980091037) (lf 16778215436) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 9224480033421971603530) (lf 16577781927) (lf 16577781927)) (lf 3260771)) (node (node (lf 1302559) (lf 141300800765964) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 1107963581578231822) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1080992568866095278) (lf 6862891440528599253016)) (node (node (lf 1342130966160048171) (lf 1157532867380150308) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14027432137) (lf 129755660517446) (lf 14027432137) (lf 14027432137)) (lf 13946297033705294348346) (lf 8043537107742221467678)) (node (node (lf 1532087) (lf 1157560360539963508) (lf 1532087) (lf 1532087)) (node (lf 137453853442267) (lf 129749620506650) (lf 137453853442267) (lf 137453853442267)) (lf 3178789) (lf 927836089694666796))) (node (node (node (lf 43433863667727) (lf 9298122896727891165262) (lf 43433863667727) (lf 43433863667727)) (node (lf 516145) (lf 765703198936973324) (lf 516145) (lf 516145)) (lf 136904835670185) (lf 3309941)) (node (node (lf 1319065) (lf 1157552657113350158) (lf 1319065) (lf 1319065)) (node (lf 50033081294923) (lf 11408850970) (lf 50033081294923) (lf 50033081294923)) (lf 66528305913909) (lf 6862900449926877265948)) (node (node (lf 90673421238059478307602444) (lf 1157560355305472038) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 134705007206597) (lf 137454523727976) (lf 134705007206597) (lf 134705007206597)) (lf 139105067180253) (lf 8043618172535514284062)) (node (node (lf 12819292327) (lf 90169080578056) (lf 12819292327) (lf 12819292327)) (node (lf 14832853149) (lf 891802891676336164) (lf 14832853149) (lf 14832853149)) (lf 3457325) (lf 1135002772065714222))) (node (node (node (lf 936845490254913678) (lf 1135026961321525338) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 2105529) (lf 1126010965704917004) (lf 2105529) (lf 2105529)) (lf 2056427) (lf 3375485)) (node (node (lf 100067236446375) (lf 17248600134) (lf 100067236446375) (lf 100067236446375)) (node (lf 59929625469003) (lf 129753378816036) (lf 59929625469003) (lf 59929625469003)) (lf 69827109511223) (lf 9297933718055750565916)) (node (node (lf 11879702699) (lf 1157552660737228868) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621101254) (lf 90165456699414) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2105585) (lf 7379517376979811090472)) (node (node (lf 12416622745) (lf 8707610875103090622472) (lf 12416622745) (lf 12416622745)) (node (lf 778329) (lf 9224434977634488516646) (lf 778329) (lf 778329)) (lf 3227975) (lf 9298086854736732602422)))) (node (node (node (node (lf 565285) (lf 8043744288718243676218) (lf 565285) (lf 565285)) (node (lf 4094074909) (lf 213004) (lf 4094074909) (lf 4094074909)) (node (lf 9445732885817342951584) (lf 1126007667170099268) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539285)) (node (node (lf 50031738740763) (lf 1157559253780561928) (lf 50031738740763) (lf 50031738740763)) (node (lf 126457663258823) (lf 738668406630432782) (lf 126457663258823) (lf 126457663258823)) (lf 1135039063399416012) (lf 7895918111459421437968)) (node (node (lf 101716168319113) (lf 141298384551962) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 137450362978346) (lf 13893165199) (lf 13893165199)) (lf 9445854496202495295672) (lf 8043699236229295472668)) (node (node (lf 11879702701) (lf 141302814277714) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 1125990074983677978) (lf 1794139) (lf 1794139)) (lf 3375385) (lf 819749698637578284))) (node (node (node (lf 3020038157) (lf 9150548940839411433544) (lf 3020038157) (lf 3020038157)) (node (lf 4228309039) (lf 107756703137804) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642281) (lf 9224480052113669275756) (lf 66528037642281) (lf 66528037642281)) (lf 3309929)) (node (node (lf 52228882915343) (lf 141303082745868) (lf 52228882915343) (lf 52228882915343)) (node (lf 110514274869385) (lf 11140382742) (lf 110514274869385) (lf 110514274869385)) (lf 1974385) (lf 8043492068447412797464)) (node (node (lf 129205167038635) (lf 1157552658589745188) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399313) (lf 127556905664586) (lf 14027399313) (lf 14027399313)) (lf 1135045110511911098) (lf 7895990176750040891422)) (node (node (lf 1387172460931514421) (lf 74768267182088) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6241869909) (lf 7305676355290286866468) (lf 6241869909) (lf 6241869909)) (lf 3309863) (lf 1080958477025542188))) (node (node (node (lf 113261375783055) (lf 1135023662786642004) (lf 113261375783055) (lf 113261375783055)) (node (lf 1056825) (lf 1107976775717404684) (lf 1056825) (lf 1056825)) (lf 1117024664621220008) (lf 3309943)) (node (node (lf 1315079681447624741) (lf 1056790) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486246157188956235) (lf 671770) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1675405039931916340) (lf 7822131141761518780444)) (node (node (lf 130303739125925) (lf 1157536166317735978) (lf 130303739125925) (lf 130303739125925)) (node (lf 134154915848388) (lf 137455329034356) (lf 134154915848388) (lf 134154915848388)) (lf 9445872510601273245884) (lf 837756400565698590)) (node (node (lf 3825655861) (lf 108860778528776) (lf 3825655861) (lf 3825655861)) (node (lf 16980353181) (lf 9224281854147646013476) (lf 16980353181) (lf 16980353181)) (lf 3424565) (lf 918833288486420532))) (node (node (node (lf 47830836387863) (lf 88519813898248) (lf 47830836387863) (lf 47830836387863)) (node (lf 9445588753034933305504) (lf 137447141425164) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846250155) (lf 3473789)) (node (node (lf 126456052433063) (lf 17248878696) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724082885) (lf 107763280150566) (lf 114912724082885) (lf 114912724082885)) (lf 1684412239320891446) (lf 6862999529118679597084)) (node (node (lf 11745452199) (lf 1126007669787672644) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568621101254) (lf 1107976775717404694) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3350935) (lf 9150404808059149271080)) (node (node (lf 9150418326558640242840) (lf 7453376393276635529224) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1056857) (lf 9002902914162754109482) (lf 1056857) (lf 1056857)) (lf 3424585) (lf 8855401025763917086774)))) (node (node (node (node (lf 4899282953) (lf 9150566947541339553850) (lf 4899282953) (lf 4899282953)) (node (lf 8389107741) (lf 13153894412) (lf 8389107741) (lf 8389107741)) (node (lf 1908967) (lf 1126008766681727046) (lf 1908967) (lf 1908967)) (lf 3440993)) (node (node (lf 51129237069837) (lf 1318924) (lf 51129237069837) (lf 51129237069837)) (node (lf 48933166964805) (lf 7453250295785603809294) (lf 48933166964805) (lf 48933166964805)) (lf 1135039063399170220) (lf 819734305474789392)) (node (node (lf 8560118009301034123428) (lf 141300532297754) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7583965261) (lf 127556503011396) (lf 7583965261) (lf 7583965261)) (lf 69827377979451) (lf 8043744272225569259548)) (node (node (lf 11879686313) (lf 1157554862176436328) (lf 11879686313) (lf 11879686313)) (node (lf 67626072694859) (lf 1062940778772611098) (lf 67626072694859) (lf 67626072694859)) (lf 3490073) (lf 837764097147093036))) (node (node (node (lf 3020136461) (lf 9150566957436944203852) (lf 3020136461) (lf 3020136461)) (node (lf 12819325111) (lf 129749620047884) (lf 12819325111) (lf 12819325111)) (lf 1621357445551554600) (lf 3408241)) (node (node (lf 999903581619609742) (lf 141304022384652) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107668906181) (lf 13556596758) (lf 128107668906181) (lf 128107668906181)) (lf 111225898279994892218925104) (lf 963853891597418520)) (node (node (lf 128655344107691) (lf 1157562554194542628) (lf 128655344107691) (lf 128655344107691)) (node (lf 185823505596499) (lf 137452510462026) (lf 185823505596499) (lf 185823505596499)) (lf 68727329366109) (lf 6863008537417445982238)) (node (node (lf 12685058213) (lf 74772293713928) (lf 12685058213) (lf 12685058213)) (node (lf 8389369941) (lf 9224137738959569895460) (lf 8389369941) (lf 8389369941)) (lf 3506473) (lf 9150404811357684154414))) (node (node (node (lf 26939175854089) (lf 981902374967394390) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564849) (lf 1062942977795899404) (lf 1564849) (lf 1564849)) (lf 7315742763) (lf 3449251)) (node (node (lf 12080971941) (lf 11007172644) (lf 12080971941) (lf 12080971941)) (node (lf 1053962173398221003) (lf 16509747226) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 139104664330421) (lf 9150296715071022415900)) (node (node (lf 8707709976289488486564) (lf 1157559256062263338) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426915254355) (lf 107756703137814) (lf 65426915254355) (lf 65426915254355)) (lf 14093889002893308837950) (lf 8043735266125826129950)) (node (node (lf 3825541145) (lf 135249057988616) (lf 3825541145) (lf 3825541145)) (node (lf 8523604047) (lf 9076843009546522525732) (lf 8523604047) (lf 8523604047)) (lf 3375425) (lf 8043618185729653817398))) (node (node (node (lf 1252047979033067543) (lf 137449759055994) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 5704884293) (lf 9529638926) (lf 5704884293) (lf 5704884293)) (lf 68727060930605) (lf 3383707)) (node (node (lf 57727112241161) (lf 17248993398) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132676) (lf 127554489745446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805189939383) (lf 8043600157037493141532)) (node (node (lf 11745419407) (lf 1157552660871446598) (lf 11745419407) (lf 11745419407)) (node (lf 8120901717) (lf 909820588183601174) (lf 8120901717) (lf 8120901717)) (lf 3514795) (lf 837761898123837480)) (node (node (lf 11585104751533025091610) (lf 9076689871766028861448) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1827025) (lf 9224281857446180896810) (lf 1827025) (lf 1827025)) (lf 3293515) (lf 9150566945342316298294)))) (node (node (node (node (lf 110512261177481) (lf 1080966173606936634) (lf 110512261177481) (lf 110512261177481)) (node (lf 16980091067) (lf 15570108428) (lf 16980091067) (lf 16980091067)) (node (lf 2023655) (lf 1062960569982271562) (lf 2023655) (lf 2023655)) (lf 3539297)) (node (node (lf 14765260957) (lf 141298653020172) (lf 14765260957) (lf 14765260957)) (node (lf 57730333745223) (lf 9224263827654508593166) (lf 57730333745223) (lf 57730333745223)) (lf 15772278959) (lf 8043744265628499492880)) (node (node (lf 32438747504683) (lf 141303753916442) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965201) (lf 137452107808836) (lf 7583965201) (lf 7583965201)) (lf 69827243630683) (lf 981870489130188828)) (node (node (lf 16174686377) (lf 1157559260491448428) (lf 16174686377) (lf 16174686377)) (node (lf 138003542139083) (lf 107757643005978) (lf 138003542139083) (lf 138003542139083)) (lf 3391773) (lf 9298077842039919706156))) (node (node (node (lf 1171471) (lf 9298276018015710412876) (lf 1171471) (lf 1171471)) (node (lf 12819292319) (lf 891802890870751244) (lf 12819292319) (lf 12819292319)) (lf 128108608430249) (lf 3506545)) (node (node (lf 270361) (lf 1157516373229092878) (lf 270361) (lf 270361)) (node (lf 7969930299079227113608) (lf 16509747222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9445818463007429755056) (lf 6198817663272125448220)) (node (node (lf 59926403964965) (lf 1157536166049300518) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158341) (lf 16509747282) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672658288700) (lf 7527109338470707314718)) (node (node (lf 134702859460773) (lf 7231763262812585050120) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389369885) (lf 8707745998485074772004) (lf 8389369885) (lf 8389369885)) (lf 3260715) (lf 8855401021365870575662))) (node (node (node (lf 82209907429036952849072136) (lf 9150666044325327929434) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548465) (lf 107757643005964) (lf 1548465) (lf 1548465)) (lf 1941739) (lf 3187075)) (node (node (lf 161631833489447) (lf 17248370730) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 107763145932836) (lf 1679437) (lf 1679437)) (lf 138554908508340) (lf 8043537106642709839900)) (node (node (lf 25841409253391) (lf 891820487016497220) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003799) (lf 765702099425329174) (lf 65426781003799) (lf 65426781003799)) (lf 1056889) (lf 9298140884738121613342)) (node (node (lf 12416639145) (lf 1107960283042856968) (lf 12416639145) (lf 12416639145)) (node (lf 14967038159) (lf 8707628905994274553894) (lf 14967038159) (lf 14967038159)) (lf 3506497) (lf 900819989488533558))) (node (node (node (lf 10330573028833030774806) (lf 17248092168) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 14228750533) (lf 107761669537806) (lf 14228750533) (lf 14228750533)) (lf 132507057873101) (lf 3506559)) (node (node (lf 101716168335525) (lf 141298653020182) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435743043599) (lf 107763548586026) (lf 43435743043599) (lf 43435743043599)) (lf 2039929) (lf 7600896313666168111132)) (node (node (lf 3288719401) (lf 1157560357452955718) (lf 3288719401) (lf 3288719401)) (node (lf 8120901657) (lf 1062960569982205974) (lf 8120901657) (lf 8120901657)) (lf 3440913) (lf 963862687690440744)) (node (node (lf 16845889723) (lf 1098953083654389768) (lf 16845889723) (lf 16845889723)) (node (lf 1810641) (lf 1107978974741020714) (lf 1810641) (lf 1810641)) (lf 3490125) (lf 9298276005921082507318))))) (node (node (node (node (node (lf 565257) (lf 9298077849736501100602) (lf 565257) (lf 565257)) (node (lf 4094124077) (lf 738668406630367244) (lf 4094124077) (lf 4094124077)) (node (lf 1777825) (lf 909834882371895364) (lf 1777825) (lf 1777825)) (lf 3293523)) (node (node (lf 32437673631771) (lf 1157552656710696968) (lf 32437673631771) (lf 32437673631771)) (node (lf 179226167279687) (lf 134149948997646) (lf 179226167279687) (lf 179226167279687)) (lf 139104396091565) (lf 8043483056850111528976)) (node (node (lf 128104447402121) (lf 141303753916438) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972619) (lf 129753781469226) (lf 14966972619) (lf 14966972619)) (lf 136905775554777) (lf 9297996768450533867548)) (node (node (lf 3288670225) (lf 1157559258209747018) (lf 3288670225) (lf 3288670225)) (node (lf 16711885013) (lf 909817289648668698) (lf 16711885013) (lf 16711885013)) (lf 3277079) (lf 1116985075021316136))) (node (node (node (lf 109962438312073) (lf 9150503904843137646664) (lf 109962438312073) (lf 109962438312073)) (node (lf 9298010295745849426076) (lf 90162369576972) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15503777959) (lf 1062977062656868434) (lf 15503777959) (lf 15503777959)) (lf 3309923)) (node (node (lf 17044242358287) (lf 10805198860) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614661) (lf 9224434964440348983310) (lf 114912455614661) (lf 114912455614661)) (lf 131957100495022) (lf 7895909108658213191704)) (node (node (lf 1342130966965354539) (lf 1157533966891794468) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16174948557) (lf 135253218738246) (lf 16174948557) (lf 16174948557)) (lf 138555311341786) (lf 6862963501421172195358)) (node (node (lf 12483739828) (lf 1157562559563251828) (lf 12483739828) (lf 12483739828)) (node (lf 1126021967399051466) (lf 134148203888666) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3211559) (lf 9150566939844758159404))) (node (node (node (lf 113810124972175) (lf 963883578411368526) (lf 113810124972175) (lf 113810124972175)) (node (lf 499769) (lf 91264968343564) (lf 499769) (lf 499769)) (lf 1117024664621465800) (lf 3211639)) (node (node (lf 1319057) (lf 1157560353694859278) (lf 1319057) (lf 1319057)) (node (lf 12175328519692063703115) (lf 13153894426) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 68727329169461) (lf 7379409283991684235292)) (node (node (lf 97318390292645) (lf 1157562554328760358) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269854716100) (lf 134156257230956) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 139105067180221) (lf 8855274911780210950174)) (node (node (lf 16577454263) (lf 91268592222216) (lf 16577454263) (lf 16577454263)) (node (lf 14832804045) (lf 8560181053094384680996) (lf 14832804045) (lf 14832804045)) (lf 3506477) (lf 819754096684089396))) (node (node (node (lf 7674638256168252850312) (lf 9298276037806919712880) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1450145) (lf 127550328815628) (lf 1450145) (lf 1450145)) (lf 1925323) (lf 3391869)) (node (node (lf 1035927981531660455) (lf 17248632906) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551710733) (lf 135250937036836) (lf 59928551710733) (lf 59928551710733)) (lf 66528440148023) (lf 774704906270769180)) (node (node (lf 11879702695) (lf 1157554859760517188) (lf 11879702695) (lf 11879702695)) (node (lf 122060287959238) (lf 1107975676205760534) (lf 122060287959238) (lf 122060287959238)) (lf 3219847) (lf 7896026211044618059816)) (node (node (lf 16711622837) (lf 9076545756577952743432) (lf 16711622837) (lf 16711622837)) (node (lf 778321) (lf 9224254835848416624682) (lf 778321) (lf 778321)) (lf 3260743) (lf 7896161326730020814902)))) (node (node (node (node (lf 1122313) (lf 9298122885732774887482) (lf 1122313) (lf 1122313)) (node (lf 8389107765) (lf 11006148620) (lf 8389107765) (lf 8389107765)) (node (lf 2900074) (lf 9224434994127162933316) (lf 2900074) (lf 2900074)) (lf 3318163)) (node (node (lf 1270064576834273307) (lf 1125988426656464904) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 126458200129735) (lf 6272631653468280750094) (lf 126458200129735) (lf 126458200129735)) (lf 1135039063399415980) (lf 8043492064049366286352)) (node (node (lf 128105521160357) (lf 141298653020186) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966972559) (lf 108864805060676) (lf 14966972559) (lf 14966972559)) (lf 2056315) (lf 918820094346887196)) (node (node (lf 11879702697) (lf 141303082745938) (lf 11879702697) (lf 11879702697)) (node (lf 67626206978075) (lf 891803990382395418) (lf 67626206978075) (lf 67626206978075)) (lf 3408153) (lf 7527109346167288709164))) (node (node (node (lf 24740957921293) (lf 963880279876485192) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341879) (lf 108856348983308) (lf 8523341879) (lf 8523341879)) (lf 62129453998121) (lf 3178861)) (node (node (lf 52231030431771) (lf 141303619682316) (lf 52231030431771) (lf 52231030431771)) (node (lf 128106595147913) (lf 11408850966) (lf 128106595147913) (lf 128106595147913)) (lf 13577380161132188991536) (lf 819738703521300504)) (node (node (lf 102266259734699) (lf 1157554857613033508) (lf 102266259734699) (lf 102266259734699)) (node (lf 1522266157846528083) (lf 129755928952906) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 138004414546106) (lf 8043564129339985739806)) (node (node (lf 11363716799950966136868) (lf 747672307484426248) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241869901) (lf 7453250307880231714852) (lf 6241869901) (lf 6241869901)) (lf 3326247) (lf 1116987274044571692))) (node (node (node (lf 113261375897743) (lf 8855419057754612645974) (lf 113261375897743) (lf 113261375897743)) (node (lf 96718788214909369626001440) (lf 1125991174495322124) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1925227) (lf 3342711)) (node (node (lf 99517413531813) (lf 2105366) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486246157188972619) (lf 15570108442) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 139104933028053) (lf 7895918118056491204636)) (node (node (lf 130304007577765) (lf 141298653347882) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283844) (lf 137455463252086) (lf 134155184283844) (lf 134155184283844)) (lf 14093889002893577470014) (lf 8043681222930297585694)) (node (node (lf 3825655833) (lf 111059801817096) (lf 3825655833) (lf 3825655833)) (node (lf 8523604059) (lf 1062939679261343780) (lf 8523604059) (lf 8523604059)) (lf 3359035) (lf 9298140896832749518900))) (node (node (node (lf 47832447000599) (lf 10805583884) (lf 47832447000599) (lf 47832447000599)) (node (lf 1613893) (lf 1108015258624950284) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 3506557)) (node (node (lf 1384489) (lf 17248911468) (lf 1384489) (lf 1384489)) (node (lf 121509793849541) (lf 108862791794726) (lf 121509793849541) (lf 121509793849541)) (lf 1684415537855774774) (lf 8043591149838238384156)) (node (node (lf 12819226795) (lf 1157562556342026308) (lf 12819226795) (lf 12819226795)) (node (lf 135254830145734) (lf 1125991174495322134) (lf 135254830145734) (lf 135254830145734)) (lf 3416479) (lf 819747499614322728)) (node (node (lf 1531963) (lf 8560181037701221892104) (lf 1531963) (lf 1531963)) (node (lf 106390194915959185433296928) (lf 9076689890457726533674) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490121) (lf 9150548930943806783542)))) (node (node (node (node (lf 22541666230281) (lf 9298140900131284402234) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107381) (lf 13288128524) (lf 12685107381) (lf 12685107381)) (node (lf 16577798375) (lf 9076843028238220197958) (lf 16577798375) (lf 16577798375)) (lf 3473761)) (node (node (lf 85837127663781805736280076) (lf 2105356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 8707628892800135020558) (lf 57729259987013) (lf 57729259987013)) (lf 16175161519) (lf 8043618164838932889616)) (node (node (lf 8560118009301034123400) (lf 141300800765978) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436448785) (lf 129755526299716) (lf 5436448785) (lf 5436448785)) (lf 68727732002907) (lf 8855419025868775440412)) (node (node (lf 11879686289) (lf 1157559260223012968) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 1107976775717404698) (lf 50033349713947) (lf 50033349713947)) (lf 3522841) (lf 7527172396562072010796))) (node (node (node (lf 5167620109) (lf 9298140910026889052236) (lf 5167620109) (lf 5167620109)) (node (lf 12819325103) (lf 135247849275404) (lf 12819325103) (lf 12819325103)) (lf 1621361843598065704) (lf 3441009)) (node (node (lf 999903581619609742) (lf 17248141326) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502109321) (lf 671766) (lf 119310502109321) (lf 119310502109321)) (lf 16175177961) (lf 1080947481909264408)) (node (node (lf 128655344124075) (lf 765703206922960934) (lf 128655344124075) (lf 128655344124075)) (node (lf 1744981) (lf 15570108498) (lf 1744981) (lf 1744981)) (lf 68727329366077) (lf 7896026205547059920926)) (node (node (lf 16443220149) (lf 1107960283042775048) (lf 16443220149) (lf 16443220149)) (node (lf 6241820701) (lf 7305793448880598712356) (lf 6241820701) (lf 6241820701)) (lf 3522857) (lf 8043618181331607306286))) (node (node (node (lf 26939175837705) (lf 9150666042126304673878) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564833) (lf 1107978974740693004) (lf 1564833) (lf 1564833)) (lf 8255266891) (lf 3473785)) (node (node (lf 12081004709) (lf 11141390374) (lf 12081004709) (lf 12081004709)) (node (lf 128656686547147) (lf 16778215450) (lf 128656686547147) (lf 128656686547147)) (lf 138555110105300) (lf 9297870667660967264284)) (node (node (lf 1062952877965025450) (lf 1157560355573907498) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 65427317907539) (lf 108856348983318) (lf 65427317907539) (lf 65427317907539)) (lf 2105473) (lf 8043744273325080887326)) (node (node (lf 8120639529) (lf 137448081276936) (lf 8120639529) (lf 8120639529)) (node (lf 8523603999) (lf 9076861023945032040484) (lf 8523603999) (lf 8523603999)) (lf 3408193) (lf 9297996782744185028662))) (node (node (node (lf 1252047979033116695) (lf 88519812939784) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 117111747322053) (lf 9529671694) (lf 117111747322053) (lf 117111747322053)) (lf 62129722466349) (lf 3408255)) (node (node (lf 57727649128485) (lf 16778535034) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472298815690) (lf 129753513033766) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 136356019618006) (lf 819740902544556060)) (node (node (lf 12819226767) (lf 1062958374515998790) (lf 12819226767) (lf 12819226767)) (node (lf 5973385241) (lf 1107993268392067094) (lf 5973385241) (lf 5973385241)) (lf 3547567) (lf 7527172394363048755240)) (node (node (lf 12685107371) (lf 9224263824355973709832) (lf 12685107371) (lf 12685107371)) (node (lf 2105567) (lf 1044928579018309674) (lf 2105567) (lf 2105567)) (lf 3342667) (lf 9298140897932261146678)))) (node (node (node (node (lf 110512261243017) (lf 9298276008120105762874) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058221) (lf 15838576652) (lf 12685058221) (lf 12685058221)) (node (lf 1892551) (lf 1126010965704982602) (lf 1892551) (lf 1892551)) (lf 3162467)) (node (node (lf 120958896832669) (lf 107762944606220) (lf 120958896832669) (lf 120958896832669)) (node (lf 57729259986953) (lf 8707773007988211138574) (lf 57729259986953) (lf 57729259986953)) (lf 15503843503) (lf 1116971880881782800)) (node (node (lf 58827831894059) (lf 141304022384666) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448525) (lf 111063962566726) (lf 14027448525) (lf 14027448525)) (lf 69827243630651) (lf 1080949680932519964)) (node (node (lf 12550856885) (lf 1157560360003092588) (lf 12550856885) (lf 12550856885)) (node (lf 138003676356811) (lf 1126007667169984538) (lf 138003676356811) (lf 138003676356811)) (lf 3440925) (lf 918828890439909420))) (node (node (node (lf 25840603766799) (lf 1117004866230616140) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226783) (lf 90165456699404) (lf 12819226783) (lf 12819226783)) (lf 136905372803273) (lf 3539313)) (node (node (lf 270353) (lf 1157518572252381198) (lf 270353) (lf 270353)) (node (lf 8560262142083443769480) (lf 16778215446) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2007157) (lf 6346391615862070296604)) (node (node (lf 59926403964941) (lf 141298384912422) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262711230546) (lf 16778215506) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 114852675792889672121417788) (lf 7600896314765679738910)) (node (node (lf 1098981675520925860) (lf 639585919380340744) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853205) (lf 9076680879959936892964) (lf 14832853205) (lf 14832853205)) (lf 3309867) (lf 9150548926545760272430))) (node (node (node (lf 82209907429036952849055752) (lf 9298239996915272777818) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548449) (lf 1126007667169984524) (lf 1548449) (lf 1548449)) (lf 16846266603) (lf 3219847)) (node (node (lf 161631833538599) (lf 13154656324) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928820162635) (lf 108862657576996) (lf 59928820162635) (lf 59928820162635)) (lf 1135043461982617780) (lf 6862963500321660567580)) (node (node (lf 11142112670088899674126) (lf 1157533969039278148) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 65426780905495) (lf 882795691481792534) (lf 65426780905495) (lf 65426780905495)) (lf 1056881) (lf 981871588641816606)) (node (node (lf 12416639129) (lf 747672307484540936) (lf 12416639129) (lf 12416639129)) (node (lf 14967038111) (lf 9224137740059081523238) (lf 14967038111) (lf 14967038111)) (lf 3522881) (lf 9298077847537477845046))) (node (node (node (lf 84628054252200188107210760) (lf 141296371154952) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 108861181181966) (lf 1630279) (lf 1630279)) (lf 132507057873069) (lf 3539327)) (node (node (lf 92919941079177) (lf 141300532297750) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232104501263) (lf 108863060230186) (lf 52232104501263) (lf 52232104501263)) (lf 66528440393833) (lf 7822257242551085383708)) (node (node (lf 3288719377) (lf 1157562556476244038) (lf 3288719377) (lf 3288719377)) (node (lf 14564384981) (lf 1126010965704917014) (lf 14564384981) (lf 14564384981)) (lf 3457297) (lf 9298140890235679752232)) (node (node (lf 138001528610987) (lf 1125974681821265928) (lf 138001528610987) (lf 138001528610987)) (node (lf 2105565) (lf 1125993373518938154) (lf 2105565) (lf 2105565)) (lf 3457359) (lf 1116992771602710582))))) (node (node (node (node (node (lf 303117) (lf 8043708259921224646714) (lf 303117) (lf 303117)) (node (lf 4094124061) (lf 882783596853706764) (lf 4094124061) (lf 4094124061)) (node (lf 2105553) (lf 8707773037675025088580) (lf 2105553) (lf 2105553)) (lf 3342675)) (node (node (lf 50029859676187) (lf 1157554855733985288) (lf 50029859676187) (lf 50029859676187)) (node (lf 179226167328839) (lf 135249460641806) (lf 179226167328839) (lf 179226167328839)) (lf 132507057627309) (lf 702640715162943504)) (node (node (lf 97318121808009) (lf 141304022384662) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893197967) (lf 134151828045866) (lf 13893197967) (lf 13893197967)) (lf 9445854497302812229816) (lf 837755301054070812)) (node (node (lf 7583703081) (lf 1157560357721391178) (lf 7583703081) (lf 7583703081)) (node (lf 14564368537) (lf 90165456699418) (lf 14564368537) (lf 14564368537)) (lf 3293463) (lf 1134999473530830888))) (node (node (node (lf 900812294652559497) (lf 9298077857433082495048) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4228341791) (lf 108856348950540) (lf 4228341791) (lf 4228341791)) (node (lf 1908841) (lf 1099008059235991634) (lf 1908841) (lf 1908841)) (lf 3342691)) (node (node (lf 34636696870935) (lf 17247649804) (lf 34636696870935) (lf 34636696870935)) (node (lf 119310502125765) (lf 213014) (lf 119310502125765) (lf 119310502125765)) (lf 131956832059566) (lf 8043483061248158040088)) (node (node (lf 1342130966965370923) (lf 1157536165915082788) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14027432081) (lf 137452242026566) (lf 14027432081) (lf 14027432081)) (lf 138555311341754) (lf 8043555122140730982430)) (node (node (lf 1482805) (lf 1157562559697469558) (lf 1482805) (lf 1482805)) (node (lf 137453719216330) (lf 137447141425178) (lf 137453719216330) (lf 137453719216330)) (lf 3227943) (lf 9298140892434703007788))) (node (node (node (lf 95668115996815) (lf 9298276019115222040654) (lf 95668115996815) (lf 95668115996815)) (node (lf 499761) (lf 1044926379994693644) (lf 499761) (lf 499761)) (lf 1117024664621465768) (lf 3252619)) (node (node (lf 1351717) (lf 1157562552718147598) (lf 1351717) (lf 1351717)) (node (lf 1486237360290627659) (lf 13288128538) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1675407239156768852) (lf 7526983236581629083676)) (node (node (lf 130304007577771) (lf 1157532867782803498) (lf 130304007577771) (lf 130304007577771)) (node (lf 120960776315076) (lf 135255768875116) (lf 120960776315076) (lf 120960776315076)) (lf 9445872513900345000124) (lf 9150422816960100646942)) (node (node (lf 16577388711) (lf 93467615510536) (lf 16577388711) (lf 16577388711)) (node (lf 16980353237) (lf 9224263839749136498724) (lf 16980353237) (lf 16980353237)) (lf 3457327) (lf 8043618184630142189620))) (node (node (node (lf 936845490254913672) (lf 1135039055949430896) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 2105521) (lf 129749620506636) (lf 2105521) (lf 2105521)) (lf 1925291) (lf 3416479)) (node (node (lf 126455515512999) (lf 1318994) (lf 126455515512999) (lf 126455515512999)) (node (lf 100344827939109294114947084) (lf 137449960325156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 6862972507520915324956)) (node (node (lf 105015105904807) (lf 1157559257807093828) (lf 105015105904807) (lf 105015105904807)) (node (lf 135254830153943) (lf 1125990074983677974) (lf 135254830153943) (lf 135254830153943)) (lf 3252619) (lf 8043600163634562908200)) (node (node (lf 12416524441) (lf 9224119709167897591816) (lf 12416524441) (lf 12416524441)) (node (lf 761945) (lf 891806190211219498) (lf 761945) (lf 761945)) (lf 3293511) (lf 954863185017077814)))) (node (node (node (node (lf 1677860873) (lf 963872583295090746) (lf 1677860873) (lf 1677860873)) (node (lf 4094009373) (lf 11140382732) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 8707773038774536716358) (lf 1925351) (lf 1925351)) (lf 3375457)) (node (node (lf 1270064576834289691) (lf 1157562552315494408) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 126458200178887) (lf 7305649321597894688782) (lf 126458200178887) (lf 126458200178887)) (lf 1080994218401956012) (lf 774698309201002512)) (node (node (lf 128104447385737) (lf 108856349040666) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 111063828348996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827377979499) (lf 8043708243428550230044)) (node (node (lf 11879702673) (lf 141303753916498) (lf 11879702673) (lf 11879702673)) (node (lf 52232909905947) (lf 91264968343578) (lf 52232909905947) (lf 52232909905947)) (lf 3424537) (lf 8043618180232095678508))) (node (node (node (lf 42333143965709) (lf 9298239987019668127816) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341871) (lf 5503139852) (lf 8523341871) (lf 8523341871)) (lf 66527500509225) (lf 3244397)) (node (node (lf 122056529404046) (lf 141303753916428) (lf 122056529404046) (lf 122056529404046)) (node (lf 128107132035269) (lf 13153894422) (lf 128107132035269) (lf 128107132035269)) (lf 13577380161132188794928) (lf 8043618169236979400728)) (node (node (lf 1053944579064430763) (lf 1157560355171254308) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 185823237144659) (lf 134153975529546) (lf 185823237144659) (lf 185823237144659)) (lf 2072701) (lf 6862999530218191224862)) (node (node (lf 12416622757) (lf 891787497707765768) (lf 12416622757) (lf 12416622757)) (node (lf 8389369947) (lf 765702102109732900) (lf 8389369947) (lf 8389369947)) (lf 3424553) (lf 1135001672554086444))) (node (node (node (lf 1187857) (lf 9150566962934502342742) (lf 1187857) (lf 1187857)) (node (lf 1564861) (lf 909820588183601164) (lf 1564861) (lf 1564861)) (lf 8255283307) (lf 3408249)) (node (node (lf 98967590600869) (lf 1318938) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410416455883) (lf 15838576666) (lf 120410416455883) (lf 120410416455883)) (lf 139104933028021) (lf 8043492070646436053020)) (node (node (lf 130304812884133) (lf 1157552658992398378) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269854716100) (lf 90162369609750) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 115457138711704186634616894) (lf 8043699237328807100446)) (node (node (lf 3825639449) (lf 9127477256) (lf 3825639449) (lf 3825639449)) (node (lf 6376087583) (lf 1107975676206137380) (lf 6376087583) (lf 6376087583)) (lf 3440955) (lf 1135006070600597556))) (node (node (node (lf 47832447049751) (lf 141303082745889) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 1126029657402867724) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 3539325)) (node (node (lf 57727112241189) (lf 17248977012) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 111061815083046) (lf 130305886871749) (lf 130305886871749)) (lf 136905775440055) (lf 6863008536317934354460)) (node (node (lf 11745452175) (lf 1157536168196784198) (lf 11745452175) (lf 11745452175)) (node (lf 5973401685) (lf 882798990016725014) (lf 5973401685) (lf 5973401685)) (lf 3449251) (lf 8043618178033072422952)) (node (node (lf 67624059232283) (lf 8707754990291166740488) (lf 67624059232283) (lf 67624059232283)) (node (lf 1827037) (lf 909820588720734250) (lf 1827037) (lf 1827037)) (lf 3195211) (lf 9298122883533751631926)))) (node (node (node (node (lf 40133852274697) (lf 981886981804605498) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685107373) (lf 13556596748) (lf 12685107373) (lf 12685107373)) (node (lf 15638257863) (lf 9224434995226674561094) (lf 15638257863) (lf 15638257863)) (lf 3490145)) (node (node (lf 10478164998020239958028) (lf 17247191052) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 40136939708425) (lf 8560172033800502018062) (lf 40136939708425) (lf 40136939708425)) (lf 16175128783) (lf 9297996761853464100880)) (node (node (lf 8560118009301034107016) (lf 17247649818) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583965257) (lf 134153572876356) (lf 7583965257) (lf 7583965257)) (lf 68727732002875) (lf 9150566931048665137180)) (node (node (lf 16174686381) (lf 1157560359734657128) (lf 16174686381) (lf 16174686381)) (node (lf 67626072694811) (lf 1125991174495322138) (lf 67626072694811) (lf 67626072694811)) (lf 3244315) (lf 7600977387255553949740))) (node (node (node (lf 5167751181) (lf 9298239989218691383372) (lf 5167751181) (lf 5167751181)) (node (lf 12819325087) (lf 137447140966412) (lf 12819325087) (lf 12819325087)) (lf 132506789404873) (lf 3457393)) (node (node (lf 1318945) (lf 141296773840910) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 15570108438) (lf 128106595131529) (lf 128106595131529)) (lf 16175177905) (lf 1116976278928293912)) (node (node (lf 1417261) (lf 1157518573862993958) (lf 1417261) (lf 1417261)) (node (lf 48933972369477) (lf 15838576722) (lf 48933972369477) (lf 48933972369477)) (lf 114852675792889672658419804) (lf 8043600158137004769310)) (node (node (lf 16443154597) (lf 78074452492296) (lf 16443154597) (lf 16443154597)) (node (lf 8389369933) (lf 7453367401470543560740) (lf 8389369933) (lf 8389369933)) (lf 3195179) (lf 9297996778346138517550))) (node (node (node (lf 44531361882121) (lf 1117010363788755030) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105535) (lf 1125993373518610444) (lf 2105535) (lf 2105535)) (lf 8255266859) (lf 3506553)) (node (node (lf 1368103) (lf 17248337958) (lf 1368103) (lf 1368103)) (node (lf 128657491853515) (lf 91270471270436) (lf 128657491853515) (lf 128657491853515)) (lf 138555110105268) (lf 711654511487467548)) (node (node (lf 1062952877965025444) (lf 1157562554597195818) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 65426781003847) (lf 127550328356886) (lf 65426781003847) (lf 65426781003847)) (lf 1056895) (lf 8855419026968287068190)) (node (node (lf 8120639513) (lf 74768535699464) (lf 8120639513) (lf 8120639513)) (node (lf 14967070927) (lf 9224434976534976888868) (lf 14967070927) (lf 14967070927)) (lf 3440961) (lf 8855337975369133785142))) (node (node (node (lf 1253401) (lf 1157503178686709768) (lf 1253401) (lf 1253401)) (node (lf 13691846853) (lf 90169483231246) (lf 13691846853) (lf 13691846853)) (lf 68726792233005) (lf 3441023)) (node (node (lf 89464347826477860678565896) (lf 17249026170) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1062970472298815684) (lf 135251071254566) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 136356019617974) (lf 7379535384781250838556)) (node (node (lf 7010555477762724118670) (lf 1157554859894734918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8120901705) (lf 1044943972181000214) (lf 8120901705) (lf 8120901705)) (lf 3375377) (lf 9298077839840896450600)) (node (node (lf 16845873339) (lf 909801897023062024) (lf 16845873339) (lf 16845873339)) (node (lf 1826977) (lf 1062942977796227114) (lf 1826977) (lf 1826977)) (lf 3391821) (lf 9150666024534118629430)))) (node (node (node (node (lf 92369178460297) (lf 1116994970625966138) (lf 92369178460297) (lf 92369178460297)) (node (lf 16980091061) (lf 16375513100) (lf 16980091061) (lf 16980091061)) (node (lf 1892519) (lf 9076861044835752968266) (lf 1892519) (lf 1892519)) (lf 3195235)) (node (node (lf 120958896832669) (lf 141300398063628) (lf 120958896832669) (lf 120958896832669)) (node (lf 57730333745221) (lf 9224281842053018107918) (lf 57730333745221) (lf 57730333745221)) (lf 131957100691662) (lf 1134986279391297552)) (node (node (lf 1342104577880981547) (lf 1157516374705487908) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027448521) (lf 13288226886) (lf 14027448521) (lf 14027448521)) (lf 69827243499579) (lf 1134992876461064220)) (node (node (lf 1499317) (lf 1126029660020228204) (lf 1499317) (lf 1499317)) (node (lf 1126021967399051466) (lf 108857154650138) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3473693) (lf 8855364991469339918380))) (node (node (node (lf 43432789811215) (lf 1135019264740130892) (lf 43432789811215) (lf 43432789811215)) (node (lf 860289795624386718) (lf 1107975676205760524) (lf 860289795624386718) (lf 860289795624386718)) (lf 136905372803241) (lf 3178869)) (node (node (lf 1319071) (lf 1157533965415399438) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443753096) (lf 11006148634) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727597867093) (lf 6420178592157042720796)) (node (node (lf 59926403915789) (lf 1157552658723962918) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262711230532) (lf 129757942218856) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 114852675792886373586534460) (lf 7822257243650597011486)) (node (node (lf 1499191) (lf 8559928836122088685576) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 9224254832549881741348) (lf 14832853197) (lf 14832853197)) (lf 3326251) (lf 963865986225324078))) (node (node (node (lf 97316511015049) (lf 9298276025712291807322) (lf 97316511015049) (lf 97316511015049)) (node (lf 2105533) (lf 1126008766681628684) (lf 2105533) (lf 2105533)) (lf 15906726091) (lf 3244411)) (node (node (lf 100617059377319) (lf 17248583748) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 111061680865316) (lf 59928551710789) (lf 59928551710789)) (lf 2023543) (lf 7527046286976412385308)) (node (node (lf 11142112670088899641358) (lf 1157536168062566468) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 135804250415303) (lf 891802890870751254) (lf 135804250415303) (lf 135804250415303)) (lf 2105597) (lf 1080950780444147742)) (node (node (lf 16711622839) (lf 74772293828616) (lf 16711622839) (lf 16711622839)) (node (lf 14966972575) (lf 7305793449980110340134) (lf 14966972575) (lf 14966972575)) (lf 3547567) (lf 918834387998048310))) (node (node (node (lf 10330573028833030774792) (lf 1157532865501102088) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1468220762757857351) (lf 111060204470286) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 139104127639725) (lf 7895891089861657165840)) (node (node (lf 128104447402149) (lf 17247649814) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322848423588720590862) (lf 111062083518506) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 113643749955258445950943288) (lf 8043618171436002656284)) (node (node (lf 7583703087) (lf 141300800831562) (lf 7583703087) (lf 7583703087)) (node (lf 14564384969) (lf 1126029657402867734) (lf 14564384969) (lf 14564384969)) (lf 3490065) (lf 981877086199955496)) (node (node (lf 16845856939) (lf 9076861008551869251592) (lf 16845856939) (lf 16845856939)) (node (lf 1810593) (lf 9224434979833511772202) (lf 1810593) (lf 1810593)) (lf 3195219) (lf 1135007170112225334))))))
set_option maxRecDepth 524288 in
private def p20898 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab400e876d001603da696c1d503ae1db400e86ac9a5734444438993056e158c3fc8d29095a18d42b786510ac21ff42aa840307fa140c25e834e895b158c3fc8555095934a60c381890eda006c3494d279a22158c3fc855f0ffe09d43ef8471110e0adc4c94d25873225fa691c189063612ca690c20d0a7d32162b087fd0abe1ffc20183fd097a12fc6424d1f84260eec281853f0c9e347633386649a33346434980151a37020c3564d19880e09a413380669a23116c6888411082623aa689c43b082134462b1845b0abe3444689848c9a2f157c3ff85610ffa1f9c25f88ee9a27158c3fc85610ffa10ac3b6826304be344c68ac0cd037916562ba85949a2715843fe855f0ffe1f1426088ee9a23158c3fc85610ffa10a43ed842b0eda109c22d855f080e100c2468d11057215842af826704c6104426b8425019a044a688c5630abe116c24587f90ac21ff421487db04ea1352496c8f309fa23aa253c951115604e449644a5894e103c252485b87fa09a412f80a09067158c2b0883308e2216a687c5630abe116c2454d0d8836127a685c55f08c6149a684c41d051d341e2b0841b09e9327662286008b5b16b464e82848acf048c2dc85670c4211642064d05826e30e2681c43f0a1534060c980cd02211b8e6808209040a1b8a680c6dd04221c12059c25707ea02ca67fc3ed0a9e33943074cfd882632fa67dc0c1013933e60c5815499ef0e0c1a44ced863e0f5c6778ced08160b3c67ac38304f512ee2b18329097533ce44e889f04d533c62b184ba99df0ef41df827a8bab17541264c39881a30e40914ced863e33b42054ce799ce0932057c0bf015d33b6153830e99d715d430d4ce98ade19422e0c6670b81185e33386088ae715cc30b83ec8bf708441db847702860ba42e286190bf5339e2e98ce58ce619c22c1c65d0b05338e5e883951795338633385c899bf0e242844cdd8366035266dc08f0c02165e323859699b307ec0e181a49267110c2854931926224cc13545cb8ca6172a66bc46b0821335620c841091af117420848d591aa235c1354935926a24dc1354cd386663226644858299a311642288b04999f11641648c5f98be0492666c4530249332e2318cc9883e1042663cc890b4933166438600991b0d646468284998710742084cc188da104265fc467082132f62338ca6997705646594cb988ca329a65bc46d05b132d623284108b9b19cc2e64cb388ce07fc09a4cb188c610422a9c5570aa532be2ac83bb049a025c2ea8cad8cce166a655c24d0c6e18e42ec4ca98c8e197a653c41b082118b632d862c98af06dc0d24c4982b6315c09148af836e0352451cc7301b1218e30f840c904316a42c2c6310b0914861fe83f5074514761cb8c908a2f101c134826700c514562af85150a2e147429088628a2b157c45188170a2a2082451c51b0a1e20522b2c0d70ac6157c1fe83f504ce095c23185250a4e07fc2b2849f094205dc18383a08be318342f345bf8c42159c6244569933a04f4457456588c6157c29381ed0aca158c2df84a502b217c445185b90ace18842b4840c91b7139421782849147158c2af8127023e11642298137091a260a2f8c4630abe149c0ff88da8b7f118c2af852703fe16fc46d42c78ac6157c16682c708a20b6c24589508b7f159417c84630abe14941c5852703da158c2df85670b7217c42b48125059a04dc2468983027a228a2b4c5650ad1326e133825f02a116fe310840d0ad311644724565994e104c20e841b08c6157c29381ff0a4a0e2c20183f506c632a4655856906ae0ccc2ff85650b4a178406e80d9050a07042df89029927028c04745bf8ac615846494569871632ac0f68955132e15a42df828512d30d6448245bf8ac2157c20183fd05220a544b482790342135c1a445698bc2179c2b285690b6e16ac08f80d9026e326a2b5c56b0b7d32ae2b18159094a0be41838c9112aa056c4624ca988c6157c29381ff03da158c4a68ca902b2056c2528307118132a64a68ca908a6263463889610012229a654cc471299329e231855f0a4e07fc20e894903da14941c58ca7188e1164229896f12ee31c44ae80091141329e20e856302b2056c25288bf05f20c1c4b7845918c132961668c5f024d328e6298282994315ac2d64c9f8b5a0a1c64ec56b0bd1326e07680ef01a224ba64cc0d90bce18342d54c97882611123fbc5630ac210b421787f6992b322c1434c93885a10bc42a4c9186ae323e1438c8d8666322e2f08c898cba17fa643c6470be132161a487e699070cec63e4c718ac6157c6384c798ac6157c63c4c8186a20cca63fc60d0c09188e311840c98fb103419886238c4631ee318860298f3052c2464c77869209e263ac2a9088931ce20685a50cba187a638c2ef091531be07780da98db31942454c6b85ca3162634c6230819168e32d85a2986f30dc2f84c6798760492632c2db18b11f0627387c098c715842af81b709ad318662a82cc98bf16f462ec60d0be5316e16f82ca98b331541654c578b6e15942d280d898ab310c2f84c53989617ba628c1c101b5313e2068287189b187c625c65d0bc131262dc8124988f103461c8126988b191c2dc4c438ace3106310840c987f04f41728798987b0d9427a4c3b881a30e62dc8c378c8e188261ac5b7186719742d24c318ac605ac2504c2f891a2502616c42309ed) (ReplayFast.packedGroup 6 0x157c2b088690d6a155400c801d0d3e1e1c0c4831b0856262c4b9881f09fe194426a865304ea15ec41f802f00b9207e2af840307ea137c1ab836310b11ea635887fe8f0b04ec495469d87761de434e853e8e371ad42af8473005a1c7a383c2ab04ed1ac62af86b10e0e216234ec66d0b4318642d0406d8ac2139403687850d3a005443e46b38ac21aca383c06d12091b962b0855f0dca068426b46d78e3a1c6c383808b0dad1c7638e874b010e205a3c9c6b50abe1c7c38d87070a3211c44d046e58dca0ff42038cc308c211b417a81a9103e1b94661846104be099c63181568dcb1b941fe855f07ea1484293846907411b961fe825f04d2027c4338c630f261b9440b8707010e1fe43a546e584be318c1fe8269013e1b9438d87f90e391b9612f826702a2157c131825701121c7c372851912ae22cc09c89308f27097c13381510abe225c486891d121204e43d787a90a321e4a433c55f0a5116fe13a82f68927056425240398ac6157c0d484930b7e00e240fc5bf11d9206e65584b28ee71ad42b0881f08561dca38ec089010a1d72347c1f102491a1e044891c8073099c12f88ab02aa1c7434380390d1d1c7601780310dc91ad62b183fd04d2097c35a80a10e391d7e48a82e5112d1ad635a88d089e713cc20846b58ac6095c1fa88cd04d202c43af80851036158c201826904c6068c10880810d6920f620a84108d6b01a435a4839807222aa414c92d11dd1ff62b08423038e13da2cdc0bb0b35175e126807d0bae163e329858e8ff30fd4134825701611f9e2eb824c8fbf158c2b08c968fb702ec03f805d0f97163c329857a8f8b01fc32bc6570f5718642c9479d82fe12ca3c5c563083e05cc25047798426025a319c4c11a410a86150863312ba0a744b1470d87da1ade2c786530c2515c62b8857c8b3701fc2cd80968c8b197432246ad81fa034a327c6ad0b7d0a8631982a10c9d1a664bb898d06ae26722dfc5630abe16fc34c88668d671adc27286b28d6315842af886909ca216234cc4750f5d16fe2b185be8c9f0a5c4b945bf88e211dc3d54581856e09da2bac5630ac2106408284468353343c2b188390abe20fc12f82670352055c3ce847311d915b62ba858084ff09fc0e8cc4d081906b620681ed0b7d06a60638d0f0ac220f42af883f0ac620e4203840304ce098c12f81a9084e10a421588290ef2172434c864f017a15b40aa80cd0f9608340d682bd022a109433241ad83a2003400e86b106f601fc0d68ce10b1919962338c308adb158441e8563107206a4214882908561de42e486991a1e157c41f83fd04d2097c2b6464f8ac220f42b18839035210a4414842b0ef2172434c8d0f0abe20fc1fe826904be13043e580cd0adb1e74332856c8b93101c13482670036019a2b6c0a10e1910ee2b18561087506a647585610ac60ff4134825f01421c340d4843b8826111a0d4c1a90f9623ac687855f107e158c41c840704d2099c066810f0f3a019c332869886ef158c2b0841901fe111a0d4cc630abe20fc2b0883d03a2083426081a711d6031c2aa81a90b9215b4327850306ee20a4069843b0ac220f42af883f098222b44758563088e043c000888a8c3b1874206476d881a30dc164459b8b36199c2c646f58ae218da356c26704be055a332c473005a22aa319c88110fe0a5444245b18b620a8a2dac0c7037916c6136834e8adf15d42da42118422321447744ad821e0342108c5630ff215843fe84ad0fb610a418b855f0ffe15541fe826904be12f42b7878b030611cc10884b30c6615b4332853f0776027437a456f8b6215842af8563095a135c2258d1104ce097c2b74693880609a413180808b63158c3fc85610ffa12b43ed84dd885223aa256c4dd0fbe12b4006840704d2099c03389950d25137626e876d095a0034201826904c6346226ec4dd1a2216c44cd86ad0ac2157c26a46ad9a22137425682750c1300144b245b18ac21ff42af87ff08060ff425e84bf0fce09d41a744dd9a22101c1fe82f70abe1ffc2d885610ffa155413682750fce12fc1b983b309ba109c281864f0ada182419f44dd8abe1ffc2b187f9095a0034239878b1a22101c201826704c6097c15e8115084a03ac0b58154895b34442b087fd0ac61fe42af87ff080e100c1338263095a109c215876d0d5a221c15f811708e611c43c587df019a09d43e284dd0982222a356c5630ff215843fe84ad08561db400d86930d5a1f7c4cac5630ff2157c3ff84711a2222ac0178d168d5b158c3fc85610ffa12b4215876d00361a4c688840707fa0bdc13a86ad132a1e2c0168d1790b61bd24cac5630ff215843fe842b0eda34442af826704be055c68b80cd09b91ab62af87ff0ac21ff43f384bf1a22158c3fc826704be22ac456847309ba1e2c2b7c0cd02ad12b668885630ff2157c3ff840707fa12b423887df0b6215bc69382f68b6315843fe840304d2098c0eb8d2d1a3515be2b087fd0fce157c3ff84bf0ade1354445456f8ac21ff43f383730abe1ffc25f85550a0619542b885b10ac61fe425684710fbe11cc3c58d11080e0ff4133825f1a520bdc0ab82b7018e265407b84dd019a1db2256cd110ac21ff42b187f90abe1ffc2aa88871a5212b431a856f0ca234b435687e7097e0dcc28146ad8ac21ff468888871a5a264c15b85630ff234a425686350ade16bc4b28d2b06f6)) (q (ReplayFast.packedGroup 6 0x15841df84e509c613843d844e58ac20efc10884e50f7d189e17c82cc8b4b327c06e451590a2144c42942c78c4e103208dc8650f0210bc417409f8abe08443e985110fa9007628f8519003901161fe83f504be095c10083a5008a027c4ab894b121a14541cc840f0ac6157c133826304be095c209841f083610744a7893512aa252408d8c6d12a1046e2b0855f081a187c312865d0c1a17842d285f301ba036416588db05b620cc42f409f87fa0fd41d2825f04ae080404f8989122a14540f88c46813f0ff41fa83a5013e116420d841f188e07c4485891b081a187c32e85a501ba070447c409f88b2103c2b1855f013e3414246409f9342247422c809f18aa046c08ec3951321046e22c811b05b60b2a08dcc3f1165027e22c8d04808b0ff41fa83a504be095c1008159008a255c4a5890d0a2a0e642078563094a0be462a82c680cb157c0d488050a22200a022c1590ac6129417c864f07fa0fd41d2825f04ae0804207855f008a122c24682db026e0194667875f1311019620785630abe193c0ac84a5008a122c16d82f9023a1034312860d0be60b244c481f1122901161fe825f04d2027c1fa83a504ae08042b1855f080e099c0aa82f5008a019408d86b10d72144435b8819100a11d44c146b98ac61bfc408880308ea20e235bc55f0dca144440246b1916604f44d04065880e0ff417a83f5074a157c032878f0f221e3437285111311019620383fd05ea097c134809f07ea0e9403286b10d7207c44c440658d6e1e6434386de808b101c1fe82f504be09a404f83f5074a095c100806503521e4c022871d0d611d862298c668ebf1454633471f82b630e238dc1f118cd1b9616086b1073219ca35cc2c10d6207c433946b78f1a147c3cc46b18ebe246234fc78f0a261e9a339c8b305ca2682338c3990cab115462c4651881a3134141464f881e101c1fa8637083a0c3a31bc56304ce095c252849f083e05da2c5c5570b1619cc33885508c6b02e40e9807e8b93005c0c0802d0fb516b60ca8062877f1ecc3e087bc824330d4090432386460efc20544b18aba12c22c9c32b00c515fe26983c70a8d15f62af81e5099e141a280c12919f113fe0ca815482a309ac0d7815089bb084c29e443b87de0fcc17a437386fe0f6c18f840a830f02f401783b9012d028605c820f005a025a041c1d706f60fb435b807a803b157c0508403003a1402032c40707fa099c12f815505ea00e2027c5ad01b5007600e80a10abe158443482690806098c02788ef056e020c35c84ff1096130c3e7819f0ff21ffc46680690ec1013e050843a803b013c01d855f0ac221a435a84070806019427f884b06e623ac214842b10621e1c15e801b003a00340c3869f0d7202f418d805b03ae137227fc0a108060ff41a444dd8afa18e42c8807e80cb157c2b088690d6a019426e443b88060ff463b431382d204d2032c2ab0abe158443486b511d610ac21d878680a3158c2b0841718e9013e027806500a213fc15480a1062623ba27fc04f0abe158443486b504ce098c475842b09fe1e1a028c55f0ac221a435a8831085223ac2b080650ac601420eac1d501ed013e2af8269080e099c027857e80a3105c222404f80ca014402782ab0b25013e2af80510d6a013c2b088691062008c214810f11d5164e2af80a1080614061fe834f109623bc46f833b11d110ee050855f0ac221a4133826310521ff408a40658abe09a420382670876019434f8051912a21ec02888b48877157c2b088690d6a003421d8429085620c43c38187003a006c35c869f03ae0dec18d87db0abe1ad42b08869087610a4418842b0f0e006c34f801d080e100c21382b9030e003428086b50636157c2b088690d720dec0eb80bb0142155403f85930c3218ec257885b0e3e1c6c01787af107e033413a87cf1096130c47745018d6a157c2b08869087610ac3c3842704ce098c27fc1130142157c2b088690ffa20a221dc55f0ac221a427f850109fe061c47582b70b92157c31a86370c7219542b088690aaa10ec3c3801d021e1ae41bd83130a0518d635a8555096110ee076843a8b93157c35a8269080e099c18d857f80c61a7a0c3c6b50abe061c0c4878700361a7a27fc7df11d50c4e050855f0ac221a420183fd04c6097c0de834f0f9e130c42542bb8c3215fa088c18906360162050c4ff084e12f42af856110d2158c2aa826908060ff41fa826304be095c088857506260ab4050871f0d261ae40eb837b0a061944329857b0c6a0aec2e48447082a0dac0e487a8857702e400684270d6a157c2aa826704be1a7c00f81890636348c08782bb00b90c4e3ef84fe857700b423781570f5d044637281110abe158443484bd04d2098c20180830d72075c27f84270aaa0dec28186510ca618d435a8563080e0fd412b82bb06ca318c26a8275107e0c4c3e286b10ffe072420c844701be1f0c3ce846f0c9d1f162b0841509e904462b0826309fe158c133844b088a1064631811089ff097c1fe8269014213fc20384030f8a1b9415c47c58abe158443484dd0d6913fe2af856110d21ad427f84dd89ba20c227fc55f0e3e101c20184ff0dca0af227fc55f0ac221a427f850183aa075c3c3801d0d7113fe155800d097a157c2b088690aaa13fc35c837b0f8a1404474881f11c51f162af856110d20dec05c87c489ff0aac00680b9097a) (q (ReplayFast.packedGroup 6 0xfb2307c61107d9176e30783ec849b176c12645d98bb20932359c5630076127a02dc0bd00b515fe2af857e8d37158466f45ad818a16b22c9c0c50b25140610b8500822302f408846998aba348a349c1e11a01019e062806680c303140304063818a018a04dc0c1013502660608098816302fc058468788b20b2a040c0c30101152e2af854a8a17158428545098ac21422283c5610a0d15262af85488a8f157c2a3466585422522330c41f0cc916be32985ae8c9f14bc29545dd849a0fb467585dc8c930ccc1c586028c6f0e5416645d38ba609322efc24d0bbe1772310c0ef0d61180e231852c8bcf1074185828e8b73115422b844f17e114861ab85208423157c10887e30a221f822dbc98706ae25fa290c393191d14761ac8c4e8a2f00ec2b0840307ea30f2273cc5305990efe1ae828686c70e5c19942a1807632fa134c4fd09d505de6318984823f113c0e840b58c621922059c6310cc100ee20e841f0075010602080430d15027604e8954813f03b4451406d92fa139c4d3403b883600ea022c25f04ae1594100403b88060fd41b1806d12f6027c022894312aa056c1338257007605dc20784130c6e265c17c811f0ac615843dd87bd050e10ac64c409f80da25ec08f806d12f6100c1fa8363013e1dec4d38045081e02cc24e80b505f61d7c4c340b587fa0fd41d185e681672414022803b07ea09a412b80b50e56029448d409f8ef6269c4c7840307ea0d8c022803b04d20ff41d180b312360e5c28b8755007a1a6a04ec94d06ae2522036c045007601b4207863705f2100c1fa83630abe098c12b81c9013a14941c585651272324449e409d8c06011401d840f0c6e0be413483fd04be027c290809d0a3a1fa428a86f10d0e1f4204fc26704ae011401d8177077e180c209856103da0a8463185a502b6027c4a786b912a51696133826304be095c46a42a184ce095c022803b02ee0efc207863705f2104c2b185610abe098c0898c9b091a0a843c487eb0fde1fb43b284730856264a150c0450c420a841438c4b0b6d0a86150809f126e247c4a084570276049204fc15b038223ea036c5a5093a104c3bd806d08060fd41b1826304ae0724301840f18f216e409981a5019a027a2dcc5630abe0ff41fa8129074632dc2dc87890fd61fbc3f484730f1a26822dcc3f507fa0e8c15086b30f1a214a2d2c56304c6095c25282f9039209a4022803b081e099c203806d00c632cc6318c7908060fd41b183bf04d2011401d80b308060fd41b185610abe147410885a509c216e434c87fb12fa14c44bc451d854218843c081c111fe147447c46219272070447e45a58d2200f439a406d87ea103c1fe826304ae01b40ac849d0d2604cc0ff83a3196e07241fa826704c6104c089840306c6180c0228621127e240c4c081c112e60bec2d246218ac21d8c310864f0d670fd41fe83a30ac20a84271878d109d1a4e133826304ae01b42098113093a100c1fa83630252342c0e4809e89cf0d5c4c8409f8a4232dc273809f1332264448e8989072a1d9a273c2a10f1a14542dc84e70efe25ca150c9450382241a036c06d04c6095c0e4406d87fa103c09a81310ac2157c20181a10d26135c1a4841308060fd41b180450076158c203826704c6044c252830f0f22145c15c8023054201b436f88ea80db15843c9882d00da1aca3c9c4e309ce20aa022c41f00891e46207826704be31c40ab4045883a01123c6c78d1a4a245a3c6c397072624523b3c5630ac21fcc3f8842b0ecd1dfe2b086b510c210ac3bf478787fa0fd41d2409f813e00742af8211013e144c3fa45e18ac6157c35a885d0a262042022c0450bc21dee207855f03fe149a35cc4fd0fd9178602286b9083617823b5c38b0665187e44780031261179e2af8843108a144442042a1852209e401082a08a2b157c28a801d101e144440645e184c6095c0e4852108060fd41b1840f0ac605bc2528131026a0be418381a111e617844be893912e223f44b7839303820d6c3f445e18ef61e0408f855f081e158c14385e10bce197430685ef0c3e16ac3c3848b05b61dac28e897f08aa0b223c3c26704be055c06980ed01b607044664781927a1474485477b934e264448e8989072a32423b5c91508aa103235cc41b117e1dac46288c106ae22ec46385630ac20ff41fa8413118622dc1d1839710a6213442784e30d7114562af851510151dae20183f506d5197e621865e8ed30e5c38e45f3823e17cc4bd411f8b721da2022c045023e107c133825704c6097c2b28934823f106c20f811e8c43158c2b0885509c61faa301c5b90be725c41ad88fc8b730d5c1ae88fe823f01143b5840f0abe14941c5852703da158c20e8565128624e42dc8307127a12941ab81590666180c31885bb024e047c2298137185d16e6207855f0a4e1594292838b03da24ec22c840d08b2158c31286210c1a191c2f985b9059a049c249c2f909251dae02285651175046e2b185610abe046a3b4c969131d18162d583590c091d8e2b086b510ae10ac3bd46b7872e0d641994045808a103c35b83070ebf148416c471d8c460cca36fc5630ac21b7c3fb87d708561f62302c60d0c0a0cca36fc5630ac21da43b584290ec51ae62158429009d1ade207863705f2107445f88c70836231445b851d11811ac663980da8c9f1d9421587ec89cb144c2888ca4877f) (ReplayFast.packedGroup 6 0x216c4c1844f0a2225fc6348c7b0fb209e23b9c55f07fa0fd43b9442d81de036208dc2910ac2157c08d842d08521e0a3bec885000222a22fac4590be91dce1d085248beb17d416447718ee21dcc00e877e8ee3158c2b0855f0efa00742888819103a10ac3b8477d8abe1784432842b0efa144c3b748658ac2157c42f85131025218612f825704011206240841090b700ec42cc45b082116de2db896e9087210c25744e989fa13a242bc33b0861205e40b88391029215668e860e90a70e4c199485187261c72427c01d02492136491800310fd1f3e136800b0f9d212e431861b0869211665182c890871bd433c4841871607b4294483f81fa039a41cc51118c120c64be896d052a2662416c45f05a9077e0ef8508817b02f430986110ae2163c02d824900fd20ae0268049031f063c033482986ae0a1a40fc0770049203e481890104d520361ad832e813f056c04f4791826e1e4231fc63f02491fde0c981548f5308740c5826a85bb03f4068417f883a0a2a065c0cb02fe0b7404f45678a5a149c1e087ec82ff05fc2b3813d1962107c522479d914e2294135456785ba159a264c4fd0991027e04f879c82ff05fc16e87a88f831fdc0cd8277064b0c9467847a9813e032c3cecd0501a11d9e09e8c3882ff11bc665817e8ebf0e1c04045a9882610421aacc41081a321c2f880f486a7043c06940b5816a16a217fc3570f810b8e05a84ec85bb1f0c2e582dd1882311464386250f52286216ec76708de332c0bf815b188210346228c870c4a17c463f87a905ba18e4516828514620a5451542dd9882321c1ab835306aa28b41ca82cb059a0b8c16f82dd12b2256c17f46df8dbe18e416d85ff04ee312c3af4767988210346228c870c4a17c463f879d0f5220343b382910ffe28b2406c35714591f5e1ad87d68fff0d5c142432186420a2a3fdcce70aa11fe60f081148e6b0e54620840d190e31fc39a47f78976066c0cb80d08feb04343eac1b901a516b619385ac8beb1f542fa45cd8b9a0b323f9c159024d1f3e4e1800515b50c0e18187ce8fe314b4292821b0a951fbe08280248fdb087c2a545a383be141a065cccb019503d617d80f483e7002c2d140f583e60a0a065cc410c4a321c62280cb01ea28f43d4c4630f511fae1a8828481971f0c06545a3800e296a065c0f51882311430e85a310c630cc3128c8708c62bc406587a914c91fa6316861c8fc7331419847e18a5e14a2395c3950e551f7e15b827881eb332c07a47d9866a0cc23ebc1c100e91f562b581228fa30aac13c47cf854a0a2a3e2c15b0bfb070406e40f58f8603d217fc2ff0bfa184a3e1c41319611f060e8875f04f21efe19a84308f7b074414247bb84f209dc1be83c5081503d623780f502fd1ece1488627866a09e207ac50d08c6189c431840d188218746258c330c36317463f8c450c4a168c3d480cb0f761ef431c85cb01ea1ecc5c047bb90c630cc6208c450c3a168c231840d18fe186c625850d0f7e18e4208841d0f7603d23dfc86318663104622861d0b46032c231840d18ba18943d487bd86ae172c51d40cb81de04ec63780cb024a06fc0d381ed034903d65c18911121e03bc09d8c6f0196048c07a81248f770a1414887668f5304f417287a907160b2a3d9c29505091ec62ab822d0c8215423d7c29d05091ea6092847903da193a3b3c76704f11e7663f8c5d072a1a1c3ccc3310f270b6c19a827a8f1304dc3c4879181da03423c4c2db08ea09dc1488432899713f42654431886210323c0c27b05221dee19a82850ef3322c1974767866a0cba3b2c1b901f6034a1e5c2f90ed9088e1e5822319f51d8e20f816501f2039a3afc291050919261ab835b16bd189e313840d18ba31fc5c483950c720b341a8835705f234245e24627827610346208c5d18fe3114092812303da0564313864906ae0d6c5bb47358c720b341a882f9051d1cae1668cc50c711b7e1ca8639198a1a1a35cc17301cd1a76110854a8ccf056407545cd85f20a2a251c4ab094505fe2e6817e8cbb13f443186538c8a13aa2e6c5cd0ca5196e10b81548ca7103463f86478c722b022e6c40d18fe31741ab85cb171a0e542e646418ae619ea31fc13701a9173e09e82e508f11736165833105b60b7c19a827b17bd172e2318cc2886331fc197422b8c4618e20f9c2c905220b6c13b41cb855600820bfc40d18fe05fc31c8b9282ff118c1ab8cc317c103d611581cb0406172c0f984fd0b9a174c07a817f0861172e10181f30b9e172c0d5462788c6107430184a90716189a31cc3950665172617d828682a308740a840bb86321722041c0bb010502e605c869c8c6b156468f4633817232ba04ec2a1013918c61ba863489bb156426e462f8ab618ca30cc0b90ef118362b08d028bdb158449945038ab6140a04ac0b90129025e05c80968a9f155c2a745518aae15422a6c5570a9914e62ac853880bb02f402e4059817a0162259c55d096501fe05d807e80f702ec03d4079817601e203ec0bb00f914ee2ac853a8a7f156429f45378ab214da29ec5590a7912be2ae84ae8ba318642f645898ba216222ccc60d0b31161e30685868bfb18e42fe45f98c7217e22e3c6390b8d170e31c85c28bd7194c2f545f78cce17da314c6310c811896323862e8c37197431446158cb618fa206c62508190fb630d83ec8c2718541f646118c26)))) (q (q (ReplayFast.packedGroup 6 0x239404e83bf0ac600ec2b08445052210ac1fe83f5074a0b242f18459054201142af84e703e20e6440b44e78506244a164c8e5077e158c01d8561088a0a44215845910b6321c16486e5059910ae150885b0cca25444ab890d050611441cc84e6877f159404ec26704c6097c12b88d5077e101c1fa809d061e099c131825f04ae15d41bb878b08c6187c150840707ea0274187878b08c621843c3840307ea0d9428b85f30a290efe04e806d127e01b447282a1129e11644b982f904ce098c12f8257062e0b242f78c4b0ffa265c1df880e862f216c4c988e505ca22a204ec06d013a24fc18b85a50856216c03689930542239420383fd04ce097c179896305be05543cb442b8b4a0c5c42d806d13260a842b1855f080e0ff4133825f0856054c3d0879f08e20bd43cb45a580da25cc472856305f612940b988c288570a8442d826704be10ac0aa82dc8857216c203840307fa0af4314431780da04dc150894f062e0b743be409d8b4a158c01d8561088a0a4415088e50aea0ddc25286b308c605640b9844d0856199404e88bc88570a8442d813f0542097c133885b02a62394215861510ee0bec440442b90b6158c2af85f50f3e1e8c3d08471085518564728003124a0bec45c404f86ba0704027456990b615a22dbc815010a1c62272c5310cbe148a249c4750d3d0b86133826304be095c17082e519e60b7c170c85b12ca0b84455442b89ca26821e5c39506610e462b185610abe20dc3bb842b10750c5e42d878513250a060518159009905de288874a823711d42398804813b0bec328406d80da0a0404e83cb0542046c42d803b0ac6101c1fe82f502ee0be41c8866511420c5c172813d08c6124c2fa439188a2211401d856305ca226c1c888b308c61e0c250439185ca226c228885b072105de22882a110b600ec2b184a5093e0564231817705ca19cc44d839190c6185430d8789027d05de22882a1084e101c2018177057a0e4444d88b318823164622801d024d0e4622883910a621d9c4ab439184ce097c42d81550ac615842af826304ae20ec3cd8837085604f409f82dd114624d218bc2a104ce097c42d81550abe1994450897d027a0b94298879a80db0f2c04e845100da0c5c1e5806d013a0b9445643178542254c01d856318821db46228c8705f21f6424f846313490a061e5809d00da046c213885b0ac2101c20183fd05e60ae41408351062e259c16f81a9104a138468389a2862f101c1fe885b05e6100c21382b9054205dc16f85b7128e11442af8c41072231141c5812503da007429483168503046c04e840707fa216c1798403084e0ae403683cb05421dcc0bb82df12ba251c14085b78ac6157c35a428188a2218c1c88c4b05860a020bbc85b0ac615842af826704be208c41388250b6e1304215879502ee1f223b9c403080e109c15c82a110b6099c12f896705be16dc0aa8794813b216c476406d90b623b408d806d0cca0a842b0855f129a145c26a809d0ef510ce219861b10c51ad623a8477105d16de2b1855f104611cc413406d8a2e0f2c03685610abe135419a813b08a2318c492892f125213d61ab843089270564250406d8abe0f2c228811b0ac631044318615188a321c6258123024a124c0ac81ed0716129429482f912fa0a0428b806c82ef05dc3ba43cb82360f2c42d89830542252c2298863189625bc2db8284879725bc08d83cb007615843f584f487970a844a5885b1306114c0e8427f89c209fa08dc11b08c61dca08dc6b50522046c3c687a510b626844c48451079600ec14547a590b6268416d8277062d1e3601d8cb08f07056422c855f058e10342b58c5d024e2104166477f84621542253c4df0a9d04fe253813f124204f444c413f827604fc44d46b5884e046c148885b080e0ff4418862985ea09da2e6c0fd004915564cd84fd13390e46163840d0ad63174249431793120b7c4b6411b862e046c35a85110a1a0ff41fa825f04ae0e942f082a104010c5e08d850d0ac6157c1fe83f5073e1e3442e429f8a1a1e1a0c1c51308aa158c41c82c705f215ac3c1411b82360a4431482a110b61e944a8886f08aa0c5c01d8555081a31743f482db076e18540c184af0c761dfc4bb827712ca0a7c2b983910b991dfe148885b052a1dfa3f4c4550f5b103462e82c70ad61f623d2c42908e614c43d685110fd2143442d856107fa0fd4133825f18c6054c1cf87a48f5b216c2b0826704be1eb40a98c630fd318544a9466188ce0f2c359462982361154214850d052200ec2b0855f07fa0fd4314866108ea0e7c42f8393058e31042b58c870fb232fc4a647d988aa158c164868705f200743c1c7f309491986214811b0522216c2b0855f0cc11dfe13b89648c5315842af885b0c521986330883b115609dc17089648cc3216c20383fd05e918a622a862908f31fa423c462985b60b7c1728277113d185622a82c7188215ac643884f0927158c09184930599131e17c84a484df185430e4177819a054a08dc42910b615842af840707fa260c227811b12be0bcc330883b04de31a4314800b098e05dc493466190b6260c2868471035214443c388328237216c4c18291080e0ff408d84710efe0bd40d4411b90b6260c22784290522109c08d8c690c3a18a43168279066a131c4c2827705b611e4631885b1306099c1318927022604ec330894a8eff) (ReplayFast.packedGroup 6 0x30437f83ff04ba14342a488150776084c05f874307aa08c406186af018a1a542ab80b7081209941b7824d0bbe19f432c855309be1a7c4088cf1084e09fc409843d10020c641bc85dc84ff030437f83ff04ba14342a488150776143c05f874307aa030c35780c50d2a155c05b84e106f6202c2b9850306320c44298880104fe201c14489748d3f02dc2ef863d01861abc0628695080a098418d85650bba109c1bd850910250dbe05f874307aa08c406186af018a1a542ab840504c202dc0e981cd03ae073c3b787d310261f1c34b881106361a7c284865509be13c4404855310160dbc320469f884e110c25888010c760de42b946978812099421f8cf08cff02fc060851f0a2606a2339c0bf0182144401dc03b0e9119960c581568cc30a543de465f800e002c17443dd87ba02c232ac1e509a2142a0cac19500cd18ae1a0834304bd18a617782d68be7119c2f9461f88ba14b230dc363072e336a30ac45d0a8214aa304c13d05ca16922fac2ab0519138e0db84da85a311a43f842cf85a20b3c27145f382de04d22f7c46505b117b620782d5093a04d22f0c2c507ae0b5a2e0c1b701a511e629884788b4b1a1c22c8c5e8b27163c3f3457f842614ea0f0c0c5018603b400a802710e907660f081d901d110d60a48435026515d634580690cfd15a60ec80d28acb062418d84b086db075c1bd807d0f96016a1b4c36d07e20da2198c39706610d7e27c84f706be142a2b1c14f029a095a25dc21f0afd099e144826704ee0f1413c432189760c846784561883e1ae22afc465060e0b522aac359065d145e0ca80d08a2b107c07e82dd107e1d8c0698171003a14540f180d28a2b007c2c985cc89df0e241c2827889cf11b411c823302690ff6236849301aa0344099821507f9127e236837d89c60b520c8c49f09520644678426784ce0f6c13c837d04bd138e13d82d704ee0e0c1eb83bd063e097a263c8550a75126e099813101a2035424982150935130e233813087fb11b41fe8131093708d40c68256892703540f080d0891b042c069447781fa087223ac41f02e603aa10ec0d1043a034a21ac21501a9101e27b84f90702142a1b9c42501d50c4e27e837308690b361c982cc82d305a4233841f080e0c4a222c135042e04c221bc1610336039a215c467083e12a2166c2cd08173314199440781ce04c411981db07e9100e1ef84a887fb11b409943f58326085c12b43bf818a030c07e801e873f031405f8169008d0e461ac8c8e86ef1234247821f0792151a1b9c5f10c550d16212828a864701d414385890bd108de11b831787b202c2179c5a309de235a170c3810a1105060f485ec812b0eec68e8cad0b8214f404a81f102810b262298122858b0bbc41642c3844212242a442ad836a0692150ccf10a9210dc658429f896a104c24f401d803a1ea2147c01d0f7509ae00e832284cf00741b94151803a0542131c01d19d9097e00e840a84af00741354211866a31f20d4c5b70eb500ee0438704803b007401d8cb483071edc3dc85110f6900763c6801c827f0f541188cfe823b1b3403486a4823733942a840cb8e161d3c0428802803b007447b409d88a2032a032c6bd0e4e0224392405186b610c2022c393007100762b08563007600742228045055a0194028884d003a01942b085630076111402282ad0f9d0196631801d06ee019420383fd10b6011402882f30ac600ec2b08445055a111c28688e50abe100c1fa809d12ce14c41cf834512c20e4c41a885d10be212423a84c30f4e1a4c3e6409d91ca019463182df000a101c1fe885b008a007402882f30ac600ec2b08445055a1434472855f07ea222c298839f11060e4c41a4065803a0114028885b0ac600ec2b08445055a182444340399882321c6348c7b023a0b1200ec8e508aa00740c1845510b6099c131825f04ae2634635879c803b216c00e88e508aa099c131825f04ae0e4c4a6898d0f3a0b94330401d91ca027400e8455051e3104622812511d6027442d840707fa0bd4022870700ca099c033811904be0554131813f01a2045408d8cfb0071046e08c826704be216c0aa813f01aa2394161840707fa0bd400e838b007615842af8511023606740d480eb0822126c423411b90b6158c2af8697103200c408d88aa83530464133825f10b6055409f80d5007606743fe80eb082215a424d84e30421019608c826704be216c0aa801d071615842af826303520194288839110761e6c08b811501aa1ff40ce856909c61f72147c8e508aa0b843d6409d853e239422a809d18b1060e4728045007631042068c8718fe0b3408ec2f919020a3a04ec8e505c2046402288e510b6101c1fe826704be060c16d870702aa019c15081ed013a33ec08e8038813b115404e42a184ce101c022818305b61c1c033811904be216c0aa855f07fa178467d8039092604720c1c65511c9047647588e510b6099c131811d03da1dc44328117022a318c3fe8554823b115462081831952148a04ecc4100db32a4622812508ee148a022c06d008a2394150894f08b230ec036804511ca0a844a7845918aa239403682a1008a253c1df8999062e1f62022c09d0076158c2b0844701da04740ac804505f2127c22688a2850707c4093411d8ac6131c022c04511ca0efc2b1803b0ac21114148842b08b225f448e82830bc6321c08e82cc808b)) (q (ReplayFast.packedGroup 6 0x11c429884ab098a1424285865509e213343978733007608340e7822d0c6513162388531017e1d1423980c50d12109c2218721002a017415d863b096112ae05f80c50d120304361840907fe00bc2df873a88e31024132847088e702fc06286890812099418d83190e8a1ce4238c43d19e10bde08880bf018204fc36183b1018a1a241b780b7081209942b983ed0cda16cc2ca82f70e8a33c434b843d0e421ce40e9865885ef044405f80c1027e1b0c1d880c50d120dbc05e840504c2097420483ff0956062429a84bd0a96142c283803b084e105426e847108e61cec03284c50e7e0bdc39781cf0cb216fc39c42f784ba10241ff826502ae0bdc06682750891131605f80c50d12097413284c50e5e055c06380cd0e4200540e980f68a6b02fc062868901821b0c12e83ff0afe1d242a584cf0e5e073c352413f818a030408880870d0614d4380831b031202fc36b8557027e0f3c1b780bd080a098405b825d07fe154433c867b0dea12c421386030a9200ec1d7857306f6143c28584bd0cea347433d80b701820ebc29d8573041a0dd437584d10df914d605f80c10dae155c09f80c50222021c34183cf06de02f42048265018633c421381530aa200ec29486770cf619f41d7899f19d214d42878697087a154c36c4535818a030434180b703ae0dec28185730a6a0c442ef86fb02fa126437343b3801e016a09fc0c1017e1aca088c0bf01820ecc3a186b301820ecc37f80bf0e8610241328111102233c40a985b704260eec06186af027e204c1bd81d70b5e031434a80bd016e1b5c1ea85510cf619f42b985df062205f4263c80709321ed21e9c3d50efd054e12e83ff0f861522088c0c307661abc09f881306f6075c2d780c10dfe031434a80bf0e86098405b825d07fe09940c4831b010616dc2a486b5015a082c10780910f8e1e3c3ed800d002a1dbc0668693022e054c20c8cd6815b02b418d81890bba093404982bb0f560444052807a815b0624056408383120dec0eb8213010602b605680a9049a1eac03d408384260eec18d818906f6075c2ee80a7010504fe2d783b301861abc06086ff018a1a5405f8743017a101413080b704ba0ffc2b283d303a6073c3b787c70d2e204436b831b07aa131c2a58507028216dc26f880107760de409f44c781861abc06086ff017e1d0c05b84bd09a2133c40485b7076a0dd426345af817e03042d1c5570dad0f4e1d986b50aca0f4c06186af01821bfc0628695017e1d0c05e840504c202dc12e83ff04ca09342ea87e70f56190468e85af10021aac3b780150c6220242d1854b0a1616dc213843d0776137407b8811018e11cc0ab878e8d570ecc35a856507a6031434a80bd0d2e1aac18d88108d6b02fc3a180c10d6708c436b456581820ecc37f80bf0e8609741ff820b04261f1c2b285b68d57030c35780c10dfe031434a80bf0e86101405b824d0baa1eac68e8641100205042d18809076a0dd42ee80a900f519063d583790cb1168e25e84cd0b6e0eec29d43d3818a1a540c281890ede1a5c40843b3817a031405f80b70182060c1d98085040e1a341e983e307d60f9c1ba837906f61d4c3a68759092a1b5c29985930bbe06140c487230d3e1d5a2c9c405017e074c0e787230e6213440a04533880a098405f867d0cde153c26f8507097a13343554495817e030424a43d3817e0ecc04280c107a61c8c36b818303a6031405f80850d1a081c05b8557045214ca1e9c0bf07660214062868d030602f405b80c104ba0ffc2c983d3048207340eb81cf0e6e1d6439886970eae0c6c36b854d09be13c43aa83d10a9e19ec2b9827f0acb133c2a5454d817e0214062868d040e1014130857d0a12168c13f875b084e12f429d866b0dea15921e9c0bf01820f4c24ac2290dad0f4e1d980850b26031405f868d017a02dc060825d07fe15340be81890e5a1d5c24a869f09321d343a886d70a5a0c641e985490aa209fc32046ab8a761d6a2a6c0b7076602142c982070fce163c0c1854d00fd1a96007807e8d3f1024132844119e1196600b807e8b2702fc2ae855b0eae1a5c3ac454d876602fc0428183018a003c3464533802a06142c9807e876703041d9871907fe09743018548876702fc06086cf044e060c10483b30e2e075c1bd87e10ab203040628685017e1b3c05e80b7081209944cf86d707aa14cc2138cf10e2a06243fd4533817e030436783d50ab2031434280b70a9a1c540c4831b0bbe177432c85330a05153605f80c10d9e0f542ac80c50d0a02dc2a886770cf619f467485df0a0605f429986e90ae61264188870e876708242ac852f017e03043678227018a1a140c180bd080a098405b840904ca14a436b869f19e21424285871509be12f40c4854d0cea19f468e85df0a76073c1d986ed0d471344388469f817a030406286850d3e223400b80150e12110c36d469f818a030c34f8443003d1a7e06280c30041154e0138015111914c606280bf0d1206243a2450f817e03043a380870e0500ee05f80c100750dbe05f80c101861a8c04386a885131c5c042875884ff02141dd875a830702fc06080c30d56021435340bd87fe09742868549018a02fc060840904ca030c36b85570cfe19cc3a18695102a1bfc35783d5077609fc0c4818502fa20443b7818319e210fc220849910262004403837b002e0c6401f80bc84ff) (q (ReplayFast.packedGroup 6 0x164042868d040e02f423780c1062a0c6c06584790906121c0d48065005a025202cc8cf017a031405f80b70182030c3a186af0d2a024404180970512156c1bd86d7046202b4408845b00b2201c03dc4970821016605b88cf017e1d0c062869501861abc04b82890ab60dec0418091018202f436b8231015a20441ea807b08de0c4401f805903021e3c24281a9077615cc336853e80b317642ee85710126016204bc08300f60244062869501861abc46780bd08de101413080b70d6a025c438850b084e1314408860d087a1dbc01380151111025e46786b5010601ec04880c50d2a030c35780bf0e8602f423780b701821b5c2ab80971022062405685df07ce0dd433788090a7e133440a409788e602f2041c07b0122031434a80c30d5e02fc3a188cf017a11bc05b80c10496075c0e782890f8e1b5c1ea8083099e13440d4880907760dd429f80b90cda00b401785730f1e032c18d84871021020e06186af03ae0a240e6837103a61dbc12480bd080a098412e83ff0c1a0bcc4088547010606a203dc0c30d5e02f4202825d07fe12f40c388150a8e01ec0e681d706e20bcc144407b818a1a5404b878f0302024446780b700f60fac1f380a10b421ad4126407b817a09741ff84bd030e20542a3845d018a1a5404b878f005a060406186af119e101405f80c1081202ec400807b07d20ee41da87db01962024006801504ea1dbc68982be80f7031434a80c30d5e025c3c780bb100200b40c084bd012202fc3a188cf080a02dc050859b0b3a168400a858f0ede01ec0a080a70512156c126418783aa0a2425f880909821f1c06186af03ae061c0628695012e1e3c0168181097a024405e846f080a098412e83ff037a0d3c06382750286200432085c483ab12f40628695012e1e3c0c080831022156404880c30d5e233c2028261016e142c35a860d087a1dbc40081d30c8209320c3c4bd018a1a5404b878f0302020c408802d01861abc20282611006061c144850b0c1a10f40f0876e830f031434a8315012e1e3c0168181097a1014130825d07fe130425f87c7101206f41a780c704da17ea04bc4bd018a1a54202826104ba025c0d48187030a06243b788110c1a0a242608d150f8d061e04b81a9018a1a5405f8743017a020c408848710060c5401781870ae2016401e803f098d061e0628695017a025c0d480831022121c40180910b3e061a041c3bb0ab2031434a80c30d5e02fc3a188cf017a11bc2028261016e0304041831b0512142c35a84270d3218ec31e86f5057611c43b7814110021b5c1bc83d50c25025e04880c50d2a02f424284891022200c01783b903aa167c04b41d5818a1a5418d8189017a11bc0ea4091919e02f41228247041e024410582130f1e1f1c40a8485102214d406286950636030c35780bd08de101402e87db05760dd41bd863b10120a2425984270ca914d606286950186003c35745318a7e0c5442a44c583120c6c40d44b18182031434286ff119e02f40c081890dc2121423c433d890619ca173c315005e183c2fb82e680af02fc06088cf017a1854255811b010e1b5c1e68557018a1a241d8836f097a02dc26684cf0e7e015c397411b919e12ac1b780bd0c2a12f423780c5017e02dc06086830d860f3c36b85570236133426786fd0dd60eac02bc375039e23d41cb833d0c16185c44985950c1e015c03f411b817e03043618231079e00ec33983af023614da255c0bd0c2a233c05f80c10dae147c47a411b8236198a0d5c0bf0182233c36b86cf044e060c25e80b703de19fc26786ed039e175467081aa88f302fc0608715010a1d5a239c2a1081511c600a81d300ba02442ef440b880a098428484b501790a264678289102506a646780bf018206a21f2c14b025d0a2605f80c105110dc646780bf01821f4c39980870ddd0a8622d8ca6845f116c2d4420d860e17ba0eac6f5095d02f605e88ce82ef102c16541538726316209fc44f08f1044608885190a261d72088c1770e8502f62028261018a02fc05b80c104ba0ffc06180bd022204fc04580890d421a040a986d10aba062418d81d50dae180c11485490aa21b5433a867919ca0ebc1048d1d0dea176c29d84b106f612f4213850b0da507560608111017e08b20a9c111017e03041168111027e022c044822f041a02fc060840904ca33c40a986d504120ebc2ac8427018a1a0406186a1017a02dc2b986110cda16cc2f5853b03aa1b1400b82a304da0a843698697004e14a444642a1897a02fc060840507fe12fc1a786ca83ab12f405f80c10812099467881530daa109c062868101861a84130825d08e21a7c36986bb098200540c281d50b6a1b02117c0bf01860304350837906f61b1423886d2841b04fc05f811101160224060840904ca33c40a986d504121564062868101861a8405e80b707ca0c4418c86c90d8a126423886d70d7e1b4c114817d03ae1fea09fc111017a031405f80b70182097420483ff04ca0dbc09f86c30d1216bc106850f03ae0dc41f2831b06220c643a2873d0e72126415086d70e5200ec117817d04261fea1b8c11106de0834287837b016e02fc060813f0d860ec42d786d7079a0fb40eb80c50d12003c17bc59500fd08362d780bf027e04440608473041a0bdc116c3cd0dad083605f813f01821b0c088836f080a09841ba837106f21cfc3a087390dae) (ReplayFast.packedGroup 6 0x2f4237853f0cda01a405f80c30d520314344840504c2190439c844300a901a601e88cf007e021c05f80890e8e02f4060872100d2185402b86d70ce623d2034c8cf007a00fc04480c3017e021c35480c50d1200540c28747017a11bc20282610182141c285841500b201a402e802d005e0194240873a80d302fc062868904c210142858059084e030c3548015030a0ffc2bd82bb0b1e17ac31d863109661cfc3a2843d0e720de42d8405986360c643a2843d0e7100fe01e88cf017a11bc2028261018a030402c811b0a1600fc034836f0d0601e4035831b06321c0421e86f680d7031406086830db200540c2806b00b501e606280c10d061b6400a81d3017e1b0c13084050a16109c23780a5096a1c0434c863b0f5601e2035c0c501821a0c36c8015030a02fc36183cf04c210142858427016e0ffc061857b057615b42f5863b09661c0421e80270dee21ac1bc82a307da09b41d5834f0df901a61308405007a046c2858427119e02f405f80c101161aec03484b50da101a605f80c30182233c01e808b0d4203143408015030a074c05e846f06361a6431d863d057615bc02e800701ed00fe467803d00b20984202811b0a16109c05e846f007e050403580c501820dbc341870100d21bda035c261080a00f408d850b084e233c05e846f018a02fc06080c301161a0435086d10d8a01a60c4831b0d320de400b863b0576174402e80090545016605f80c10a1e022c369403f807a101413080c1007e1c0c08d860c807f00f4467840504c202fc060808b0da612ac306403d919e02f42028261018a030402c86ff0d0a00f40c281890db611e401f8289087e01561508508807f02f402c803d119e030437f80c50d0a062423c803f03021b8423e81850db605f43748249017e1b3c06186a704c209541bd805500fa01a403586f30e26037c27981c880ab016401e84b103520304062868503021b8405e88cf0dfe062423c84870e160edc123846f0b1a347404b853c80a70294055870d00f900fe06080c50d0a061436d817d0dd2030c353826104ca003400b805500a61c24220811502e6224201ec0bf0182016436780c30d4e031434286ff119e02f41308265007a00fc0528085048a081410186e10dda11fc049828906f6020c03e800d002a005c36d8709019a344c08b40838182016401f80bf0d9e1bfc46786d7010602ac113858a810b02fc06088cf00b200f401f86cf0dae155c04180ab014a1bfc11380c30d4e101413080b7012a028414480850ba61f9c672858f0a9e01f426f83750a0e133438840a186f6075c2eb40958182016406286850186003c35340838182031402c8685017e1b3c01f88cf014a00f437f822701861a9c05b825d07fe14340f785470dae155c0d5828906f6075c3f3858f001e01f201fc03d0106030402c86ff119e02fc367822701861a9c0628685016e09741ff803f0a1a07bc2a386d70aae06ac14481d70bb215c41d9403f8182016406186a7018a1a14007803d0106030402c86ff017e1b3c11380c50d0a02f42028261016e016c15d803f012a0a2428380850afa185437688730406093204ac0c1018a01643428083017e1b3c06186a7080a0fdc1b6806b06ce1c4a01fc0c1018a0164342808300b615dc67282bb0dfe02fc367822701861a9c46784df007e0a241b680a90a9e1b5a01fc03d0182016437f80bf0d9e089c05b8085012a0934101803e812b030446780bf0b45021606180c100b21a9c0e7803f81261bb201ec0830182016437f88cf017e1b3c11380c50d0a02141f080970dae00f404a805b0aee00fc67284a6812b030c06086a7018a003c342403f812e030402c86ff035208242ac80bf0d9e089c06186a7017a11bc2028261016e15e415d8d1d049a14e40eb84bd0a0e0a2201ec059018202fc36780c50d0a00fc387803d0dd2233c36b809701061bfc05e846f09320f4c4218478810b030402c86ff035202fc46780950109025e05f80c1119e06a402c86ff012b144c36b40858182016437f82090ab2020c05f86cf044e030c35388cf017a11bc2028261016e14f4331866d0cde33942ef81d7039e0a2437686d707aa153c2b984df06ea1a8c28340838182016437f80bf018a1a1446780bd062a0c6c18880cb08f21c3c23d807a80b3233c02c8095010a12540414085818a02fc4678059010a1a3405e855d0ab211e43ad84830e9e00bc4364095818a02fc4678059010a1a340c48479017a03040c08065090e1d3c0178485035214a408888b0810702fc4678059010a081c0c180b7018209741ff808307c60f9c1ba837b06f21d4c144874d0b261b5c2ef85330a1a19fc2668546810702fc4678059010a060c05e846f0182020c0e681d7039e1cdc14487310dae024c0d4827f0cfe1374336866319ca02541e8875509e2102c2a68478812b031405f88cf00b2021434680b70ae60c6c2a7847909be102a049c0bd04ba0ffc26780918c3e151a041c0c5017e233c02c80850d1a081c0c180bd08de101405b80c1081217642ef85d5049a170c2fc86f50cde1eac320874d010602442ee827f07720ed4065807f0ea6120c006827508f20afc21384c48123233c02c8085017e081c05e846f07c212bc23c80910352044429e4091818a02fc4678059010a1a3410380bd08de0304242848300ca1d3c016865f0285020e06280bf119e))))) (q (q (q (ReplayFast.packedGroup 6 0x39e0cc80e683df20843eb41e781fa15820f0c5e90c0e02f20eec5f302de08dc02640e781ce03ac0ed811683ab000c4e741cf80162c3a0e6c003139904ce0ff8132837b0a74328403b86b20e5464740238076008a0d5c359192a15520d4c23d016106261ac822a830f0d64142418586a234220c1c7e30d0d050e0f2850a81bf0a540a140cd819a114406f4181846608d41b9417d846a03aa0b4c10301d102060ee808082cb05ac2224143852e26fa0a0c3950595046e32b807e82230ef41e282d681ef03bc06540df88b22a52066ca9d08a62a4a065c1c101b602d413440bd850e02ee17c876b05b102e61a683f9069502de05b8455089e2a7205bca9f08a22a92056c39308aa31f2055ca9b089e2a62050c3f1074501b6229806c812f10841af4095877e1452049c4510b9d024610980b8805f104c017402d863a00b2045c1db0ad1022617785e0810f118c653408588c20f92041c45f0c5101f62318d0c80f305a423a406b827a0b22034c16b085501961dd861880bb08ec1ee405b884a0a3202cc3890281015e1e482c280ab11b409a40538ffe0d5c3bc403f836e315c0f6863e807b052c06a403b83ce0202018c221078e1522017c4b5088d00b618f827680570ea41f783a6802f0594075401586ba0a12007c40f05d609dc18f82d4801b02fc06088cf0dae00fc467803d001a022405f80c30182022c35081d706f60314340855b017a11bc05b851f079a08a400786d5075e082429e866d0cde15cc2ef83150636060436386d1090e0192007c00d045200f41e6851f007e233c04480bf0186030404586a103ae0314340855b017a02dc00783ad0d8e120c24486d100ca062410287fa801f02f4467803d001a0224045800f04520f3428f803f017e030c06086a106f6156c05b85db19ca153c26f84e10d9a10141fb8366801f030406280bf0d020c5418d86c709061b42006c03f0ab600f446780c5017e02dc060836f06f6075c00a808707621a2436b83cd00ae00f405f80c1119e02f40068615002a021c36b83cd018a1a241d8803f06de0dec2ad846f016e003c01782e7073222c2007c03d119e005404380bf0e72030405e800d0dae0f341d884bd007e0dbc0eb837b0ab611bc20284090e76003c00b826d005611ec241803b0c6a109c66182b8805702fc0628689016e1d1418d8054802f02fc06088cf017a003430a803d002a021c36b80c50d120ec425e803f06de075c1bd826104ba099412a80170e7e09d44b58673091201940168cf2802f01fc19f86170b19003e05f80c5001e1a2200ac8cf007a0dbc06280c10d06003c05f80c1119e02f400686d7007a1b0c1e780c50d0612f401f836f03ae0dec2ad846f016e005400b87010056091c0c086dd090e121437c8531007500ae06080b706de031434180bf0d860f3c00b8701046201e418a806b067a1be200bc189063601e200ac8cf017a003430a803d071a23d2006c03f119e00f41b781d706f6156c05e80c5016e030403483cf010e1a0c006870103120c6c00a86dd002e01e41d783ad0076122437c4017818200f44678069010e0314341800f06dd005601e88cf00d2021c1b78031017a233c01e801500d2021c06083ad0df20eac37e80c50d060034380831b031200fc1b781d706f611bc00b80a500fa16442b8802b00b900c606080c5001e1a0a00bc0c501821a0c18d8189080a0ffc02d82bb0c761a64214834f04ea1bda00ac0c5018200f44678069010e1a0c0068701063606241e7803f06de075c1bd855b016e0fb42b6800f00a6016a006c0c1007a233c0348087079e00fc1b7837b0ab602f423780bf016e021400a86d900b20fb430985730ada17e433680170dba003437c84830106024401d4017810a0304237826104ba121401d862f1a2a1baa006c0c501821a0c2028409030200c402e82e9001a005c13686f708820afa041c08508de030424384830dc614f401d4059807a233c034808701820314341803f06de075c2ad80bd017e0c5437c84870dba060436b823100b201aa00ac0bd119e00f40438085018a030434183cf007e0dbc0eb837b0ab602fc05b8083062a1be4241803b002a024628886d6802b021c06080c50d0602dc1b783cf010a020c18a86f9090600ec24386e3002a0614237806b0a7a029c334858f00f9021606083af075a00ec24186f8810700540c2807980a60fb42b6805a80d70314060868308de02dc1f483150df2121c24186e30076177c337853c80d3233c01e80bd018a02fc06086890d861b5c0348059062a0c6c39d8745090e120c0328529005a22c2034c8cf007a02fc06086d700b20f3436183b1007e0dbc1bd855b017a11bc05b825d07fe15cc33684dd012200ea02cc25d07fe14342a3867280af005c18c805585ee0fb201fc03d119e02f4237840504c2031405f80b70182030c01f80870762022434486a90e8e01a402a81410a16183439c842700b21d141bc855d0d3218ec116857280ab00f4467803f010e02fc0448747076202f423780c1097a015c36b803b079a19cc109853f0cc6339402a82430aa1015625e803f119e00f40448087017e1d1c02b803b04260ec405e846f0a7e19ac37a866319ca030436b8673079a01a40628689080a098402a82410a9e137c2848427087e0164259874480ab12f401f88cf007a022404380bf0e8e015c01d82130762) (ReplayFast.packedGroup 6 0x71c21184f884ff334c03a40a1877a02841a4427399de0e8a138c4a9094a104c678424982923372023c0470492012a120c0ff01a508ce25a822b891e122c11083c70a8d039e20e80e6840f119c66441eb88320d320ecc4570d1d075e229836c83a70024120416588ce05920b1c457050504ce23581328113117c0444079873e01e201dc2fb0075057621280448237058c12b410583360c82078c19304420552054c419020a03a2048c38b0bdd01fe0048a408073021c55d4031806209b41164031807201fc0058abf158e00c4564809108b211441d78ac2806300e403f8ac7006211a413f8ad303d616ac0548ac304e62b3414a8c8d07160b641838a750f8a03c2054c03900fe2b1c13f8ad303d616ac01880a901e3075c56040a9997617f203fc0a9040e01fa054c03100fe11a42268039028e2c7203fc0a9066e0cec0ec80310a1a002c13f815d0236001413881eb191a192c1ca8adf16622cac03f8aef139a0ba4597407f830e17942c28c8d071e0d640e0804f0fae13b403980f1014e01fc2a8411b82ba09fc0548337067607641ac842719aa07ac00282710c9632340c383950bca2cc457785850382013c275807303a6046c281415d84fe02a4018831b083e05720ebc41f06350576018800903b202440f585ab0c9609c4646838b030e17942c28c7b06360b64136849d0a4a32cc0ae845303ae150411541d78676287a0aeca2102ba2ba2054ccc903b200c428685550bfe312c2c186450546001413f81d7046602441498453053e02a4579822f15e90a7e5a0822f168d075e002800903b215542ff86451866160c018850d04660a4c51081d701522ba20ebca21196605642fe8a0e81530d640e087d709da13ac03980a9014e075a13fc0870061075e0eb855084e71f0c018412181a6035407681370242036211ec291030d08661ab832e840f113404841eb8be231fc0c382710aa9077623681dc81730e5c161407787e60e8a018c03100ee2b54561845700722b1c553809186b20864218407783b202441ac81eb00ee081c05c821990c6312c138818681731134208841f08362be405c8b4c840f115c3b4407783d60764048803100ee2c2a0f5c09103b2155463f81eb081a002422b8a2283d700c410c409180622ab455e88cb08ae0e5c0f88c7d081a31046418335047a16646228ca9011a0494291852f09c62aa409d81390121076601c80091429062622d8490806332f40184147872a09cc63e413588363302018c467199200c203bc39703b100c62338039006201dc0a38b2515a62aec5a68b3106b204d20a3c039028e2ac45538abd15660d5c09a4147807207041ad814715922b545638393031207661388c8c828f0d6c0e08039028e02e40c4c32f086208cc2ff8291052e160c619836700e6081c06d4147964e2c7409ac36308aa188a03bcaed15822aac0ec818915dd00c601c836904fe00c45928ad315762d341ac839706c60e446468c7b05f20a546348b41089e0a7c5a3403184da08b401c826d03820d6c018807715aa2b1c6608413159a0a5433087ff191a179428d82e280ef00e403b80b98676002c1388c8d009e0e5c0768b4b0b822b9a03bc35b164e0d8c2ff81dd0b060d3c53e403186b6070419785ff0b0630cc32280730bfa036c275807702b203b427d8445026204d40d181a103f21f940f580b902220d1c26b84050062051c12b427f80722bb45608aab15f20e5c646829515e6104c66040cb86b6032a139c27318b100e613f800b001200e41368a0d0456224c1af43af959e233c1af43ad838a315a13fc41d04fe00e442c8b04871b029430d427f82f609fc42c8039165909fe1c6827e8753107442c43a7896a11221bdc4d7091a0dea073c0e7096a0c421c6c4590e69075e0eb807e86f70e142844379979211545e8437386e22fbc22a8bfc86e3115c22c8c1c811f0294047435f88c20d7a1b7c36d0b722ffa1b6c45708b230821b3c9d508aa27321afc14b09350b7e22a83931905076657c845515dd05ee20e8cb482bb0d6c3eb85fd03820d8c27680a7014a02a406d855102f619e42e3815c80ff01fc2ca867c8073107401c4045877e076201cccb5049a00e456482df08a2172c0228ad48073093413a845100710d3e05287d680730b7c01c434d81fe0c521a5c0d5067b136401884d6863711a420841d988ee20fc07e82dd01d2034c0c5823903b2095a18cc009141d0c56069819f01d10c46185817309490bde0dd80d485e714bc27142e981fa170210cc0091421026610c80988597114416542e78012280a16bc5c70b3d039e18581730ac20b5c073804a85af0c2c0b985610096006c1454039872a00e2165c45315fd01762f3817308ea0c2c02e804c83bb0c1c0ee42c9872a114462d42c386b21c720fec1fd026905be0b78135009a07b464942bf86b218e215dc2fb0e550a8e14a818685130cec1e5427f8012282a13ac009142d09960058212849b002450c424b827a3332124c3df0161091e0038a12848b090451c424388a608aa120c00715b508f619d8ab8846f0cec2aa4233830e322c2aa423180122bea116ca0900122aba115ca1d00122c52114ca2300122c6a113c44f09c9084e0048a0c841f0cec5a24197832e33c2067c115019d082e00289ce8413114c22b8bd6840f03b440f420588a604ec38d4203889e10320eec1dd05b1)) (q (ReplayFast.packedGroup 6 0xfd620d83f487ef107c5c743f5883e2e521f7cabf000e282a02cc1c701d201641b243bd86b2214208bc065022d0c461ad885283af0ef4294410582be0c440828560830b075c0c2885287db0fb463e40ad872602b41f6c33518ca09ea113c227159632c456483e915a90fae17c81d687d3054c3c980ac87cf0a741924227844e2b121f2c35710a50f3e1a8885286c30d5c428425f88aa11445d4422780162afa10ac25f04ed045e0e38423042a005c0c4811703d213da0cdc3cf044e066a0c2c2f903090a3621082ab05190c0e210828d851a0c0c1b0819a85eb100417a431386ae0a7418987ae87c71ecc3ff43e186ae1972158c39d073609e4011c2b5056100860118020850f0d6c625858318660a1c17c80a886130c2468443df88ca0b4c0f1c30103c50ca619483b28457117c11543dd87de0fc41a4421f89b2135410f854887b7064c32d42b18562031218fc1c1063d0f2617683c880f701ec245426f84de1ecc19243d5800e00044e143d186c6180462284a902b2058a082c44102090e0e1c18c2908ae2fda1c1c44f08a62ff21bfc007141d02d60e08c51016a13b21beca1900122c421b7c0f901f6030a1b2c279071e09da195c1f901850c9e2f18601030d0c7e052815b01b90c2e1ab85c883eb04441c180c482c305840fa80c285af17fc21786528553115c22a8a4e85470d5c3b4428b85f614820f0c35703c101d6052835900e908ce24480f0844308842448664844f0dfc1b2409185f202420f3c1f1044d078e18280c483bf31140ec8b3280270be400941a989ae136c1c281de831f08ec0584189884a05fe2fa82ab06060df4145407d883601f20a9c45502a505e622d823280e301c406a409583ce02520b7c1610545057e185817e814f119c0b7407184f612ec0c44065882e06a2021c04d0092010c0f1818e80870c7c415401382e60132008c0010bfe312c1ac8c330b06010c0328a0f050a0a1c009801105f203640388159014602940268a0280cb010c00080030bfe312c1ac87af0c02107c06b8cb1040e01940f58a1a80cb0d646548c450b2e2b64573845702c607c40ec839706de186c0bc808d0a46029c0af82d700c9010e0018abf0bfe312c1ac87af008607ac56640438bfe0d645608c330b06312c14282870026004417c80d900e205640518043009a29d2140cad316620e5459d41e3864e09da0dac7bf09b506c60d881b5018506561778cf50765040e0ec81f10205009e01381e30ebd019e0ca8067065609da05fc10f056e02fa0d4c2a90501012e02481a900950cee55c8ab506762aba0bac175009905de0bb839d08750f3e1f9840106c90f3623482d287930bac062426f84de132a18fc31f065601221dfc1c10d610a06146828b05020df20c3c1870522189c2aa41d788aa075a1ddc45505f6075a1d7c26900ea162432643a7874e0016004800513510e9e4e480011425082e1058b10803b06bc00e40f58be2317407a43898712141a1bec3db03350a9601682a502fd020615b80810fbd0dbe05283590c350dae21c869a864b13f44254215884a03a20c8c0d50926063410a407d88c601f40c884b906490d1608e831d85de157a12fc34500b60c7412f435f83b6030a159c2b304f106561938194842b085411a80c282fb05f412b4315884a0c5208ec2c5010604741d942cf827a024c28c812483a307443ff42af88260e9a147c3db0951040e2de85990119037606e882100e90406080810301850a0618e82af04ed075e1c98c608237075c2dc836f08a22fca006c00d02350666006819884d700341af4267801a18aa131c00d0ac5098600682ce84bf00341334257801a0fd212ac00d07f90796006849e839700341be401d801a00720cdc00d051d05de006826a82a300340a8411d801a098a062c00d04bd030e0068256818311541c9817681531f5c14085fc810302a404087ee817f0344069827704f2121c224844b082a0e1426881e50a0d01be0a6819b01a100a62118410801b0ebc20283f7018a030c1e483bb1126000443c81cb005200341b54029800221e406183af018a072c47088c900de00a41ae800d11e100a60008879077e098412a8029001a0722014c0c501821bc4014869080df232406280bf0182030c037811d005215d2006c41b197a1044232800c87770eec4498001075e232406280c310f2239c0e5835911c10eee1d7840507ee0314061889300020eec43c81cb06c90f26469800711250eee06280bf01821a2c01486cc877303b462442cd88aa0b321d7c3af001223721d7c3af113905ae0b584c2876f052c06843b588d216a209cc13918cd0ece17782768287071c0a143a585ca04f409f400d810e003212ec41f10b100361fb825d07fe095410083a500190ec62108410875f00244494115832604521cfc2ab055204521c7c3c506910db607d81af01a50d9e2778508869f06dc26c4107820e145c013419981a60fd406a40178846071c00b4081870e02020a1cc2d05060e040a140678332019a1a6c34d18260e645cf434d872a0e4c5d04337828a0c8608380d0809f03cc14e804e85d3116c25b837685c7150422e8526823705b408d42c385860b8c1ca839718110b8e605839918090b0e5ce8b9b07262e62151c467083e10dc250429f853e2e2c5c3839317090a7e6718399072e2f2214ac1c301c50a4e23681308507) (q (ReplayFast.packedGroup 6 0xeec5d742998832008a104c2091766113c5d8427f857e111422b8bca83a30d5c0e884f507c220a4274829b05320ce417e87b0847b0d545944223881a03d417f8a608347294452a8a57054628a20bcc17914a6113c52b417988ae114c537416388962fbc2298c1a828310b4580413b82f209ea063ca01089e27fa04dc41f196900ee001800703aa26c401d89aa80f3103462e8c7f00f22c7204cc2230132026c29540139996004a051c2ff161d01e60a083950f3101361ac840d086217c409d402b800e2872009c079018e004c02684750346071c580836901ae004c1fb80a303e20ff40158bc316c60a7c5e7835d1015028e59e8013818e01e401880a300262c3205cc423038e199c0b1401380620134051841f044e1044226845b002602e458d4013814601340188bb700262efa051c0790145058e0b185bd18fe0f3c14140a381460fa411e401387260134015847308ea06fc0d181c706d2004c5ad8b6503e21924405423d809a044c0268ade81470134599841f044e0e5442c811b07d9004e1ac82cd04fe028c009413b866a08f413c40b9806204ec05c8b6e827700c40f88b1502761d82198c331031f32740ec4173800e288a026c173083e11d41838465009a100c0c74477877a2d6a239c41f044d0fde1fb8226880304ec53640bb86b231a428e8c7b01750fee1fd8401069109fe1ac827e80db01b4300447199ee09ea1b5c0bd04050aee1ac82ba864f09e41b584d882233114193408981122b7a048c0f30625022656b809101120094227800f089a020c5714089801e2b9a041c2ef010602241d1811104f5024656e8adf15c232e4232840d012202f45b24091881a31fc1ac851d01220cca109c0a50425047e08f87ae830b31fc0c240e788aa0fb2063c0e7018d11be45187910e3d117e1728152889711642288bf688930e640f88608888f0aa452b4445857e2eb2165c2cb165911065be844f16f510fe2278c068873002c58d416780122c4c5758b190382059a0f3c39903cd102e1ba8a0e87ab10e41ea840a83a709940e98a12887b00044db42e785ce29ea21bc437000626da21bc9b900022812215c9c100022822213c9d50002288a20ac9e7000229321e9c9d3000228821e1c9e50757000452543758002271203fc07f177d0456069811501a90cfe228845518190cbe22c845517c90b5e0e084550c410b3e20e8cbe857f116422a8bb2848b114422a8b7e83fb114422a8c2a83df06cc1b74167962e197458c416188b211545ee4097838e025a03dc45b00f5057e0028a7a820b059c0b040c7884a041204dc3c3013500e60638038816b115416740a7814a0912039c073001e00e456f40738b96012c03980b500722d3c1ca803116ba021c5b28357192218e436f82f905f618045ad8597014e2a2a05ac04b00e60fbc01c8437072a0d640e081fd0c720b5c646407380722b72025cae100730ff41f7804b02be01cc05a87c300720e54143842b01de32cc0ac860501b101ce0af81ef0b9601ca123c35b18a2331c31c407380621434039842683df1f0c2e58b2082bf001c50440f7872a0fb205ac15f0062003c2868ab3072201ce07781c106b6314405a81ef01ee16ac1e9858718fe19d4039832f0666185c1ba83ab067d057e3e1800f1655012e0af82470096001c5088007082a116417f415f848e10140018007007226a4155815e850f0a1c2ff82be81530d6c31c872b0bfe0be42c18c3301510f061ac86de875f0d5c1ac8b748193056c064403980720fba1c8c087166100e63e1800f07220ebc003803915022a0c0778a09010e07f4543403985f600e455a80a5048a02c60438b3a80730bec1ca80b1192200e21d7c3af0b9629f21d7c3af0b962c7a1d7c3af01de0f0405281ef0b96109e0438b248783172c55843af801e1f0c1c88ab7014a0ebc1ad87d7191218e21dac41d02fd0ebe3e180870b9630521c8ca7f16562ca4559808701de029459881ef83de3142191c5f10f5d0c7e59282a1164509161ae81c10645084e1ae81c1075d07f615f81e1998e3142064c0c9114504ce0038a208227001c50b40b185f60e4203ec00d03fa030a035c46300bf180c29383c10a95012e0038a17001f003c0f08ae0801f01f40078abe804b084c122400f83c22b8413284270266078406b8469076a0c7c2088245063a003c21c855f060e083404382ed073a0ac4062802300960e1c02f802501da044c12880b1009a056406c85ab0b4e02f46228a3f00d62f5221cc3d5141910be20680bd98fe17c41ab80bc863f04cc0f081dd15b104ce0f08ae103c229dc21381e1026610bc0438a25147e0d6418f442f884e09940f0842f086f021c572442f826607841ab8adb085e2b8c1778781076510be229813d0e3d04ce09981e115b1109e0bd81e115b910560438a2083c3001c50c807d876a001c1238427082a11a450d80ef14120784510831d00f90b1604182c507160be4648442d88a62cda215c087168101f62af830700f9109e099842683c307846508c50844317c463f83e2826711a418d81ff026632cc2f682210a4d109e2138429800e280a213c3b5082a102412380071432021c0ad8a1b085a328420b8a2088330e741ef42478016091a20bc6070bd20f8e1f18218882b05ec202440b800626a2064c0c90e3d10260038a10880b001c50a43ff873a32da1fec0071431) (ReplayFast.packedGroup 6 0x109c01a810d074e034c06a83450fee093c22b804301d2040a086c3a7021a00d208dc9cb0223000450a410d868a06cc06b81010402094c0868043841a0c1c18b8042821f11c413b410d88ae027c081c43d1405022e1fc83850a92138a02bc24d00ae06dc01a8b1101aa034c1a280f103fa138c65c810106f6273a02bc24d167a00d422b8b391622286402b831d03e5015e59e8b37024e04f4540813f05b6157a01ac03500ae086a01ac057006a09d45874035806a015c04580b380620df2045c459036e2c4458d839301aa2b1409b81f103b20cc42dd833501660bcc2914037872e2b2201ac08b00ae00d413a805701162c3c01ac035006e002450f403785be0024511403594262c6c0a98393006a00dc0818ac4819f06bc246408b80ae0df2038c1af021a034a02bc071076a015c0ea407180ae044457e40578222035c08d80710b8206dc06a8193019e2c74032816f09ae015c383808a819f06dc06a85c10306043c06785c101da2c9c5588a1502d6117c18f418381ae060c032808a830706dc2e080d7069a060c117808a8307035419e81e9022a110c13c8277066a0b6c0c1408b836e022c08a406980d22c720efc9ef135e117c4fa416f83d201941cf830306cd033e14687070fa2015c1bd408b84a2022c0678c5682372ca4088837103ce2b2c58f8b3d07323194383411182222bfc0888b011616026c5564111823606dc06a813702de2b245948b33156604440ec416f823606dc06a813703be08f40b78ad507822af20b7c09b072605bc553423d9446026c50441df836e035409b8a19167a2b2c1cc816f82de00d4081411b80e22bfc0388b01158606d407b407180e22ca45648a171666073c1cb81f11882077c2cb8033011901c608d807108b203dc22c80ad15a901c622c8b3d00e22b2a0f3c1fd139d046e08d81e71592285c0ef813d1659077e0ef8c4083cf079c11e825d01ee2b3a12ec0f715a20e9456a425b800227420f3c1e7048b03dc505423d847a2cf42248b36847b2e9c5d283a51745079e5358a6914ce079c517423581aa0f6c069422787ba10ec13d40b585ca18746208c590c5a311405a414d829a0ba2038cc410ce2311416d81d9026e01c20eac1d5138d081e0618263064108060aa8206819f080412c82010366033a111ca1f00122c5a10eca1500122c3210dc2311421082613d8279056a0f22013c10f095a0d4c15b85810fbe16b401342078ff203420fec001143107ce04f8a8081e703cc1f3407d85de065403e83b304f60af4194822a83c30bc41a1827a83ab000450841cf88ae116459941cd82f62bf20dacb0b08aa2bfa067c25b042e033a00fc0d1043a13fc00f402f821e00ba0d8cac908aa27820d1c33f087e30220c4c451089e30720c2cba7089e2e8a0adc1fd02b505fe0a280d1031a04b20bcc17b16e105be0f883990b4905ae0f08310805f0abc1c4802e82d3106c2034093858e15ac12581ed08c6310431282e518b2024c1c5864e82cb003425440db81b603640df8159047d04ee09d845108aa305a0adcc23089e307a09dcc0f089e304209ccb7117d62fa45f380cb17d9049e1c1809e82330b943384117860a0034252410582b6114c23740e981aa034c09b83b8812f0db404b40b999a20b2a047c11315bd01fe2048ad880b3101456e40138026000a012ca7700b22b7420e802502fe0f5202ccae1017203a405c808700b20bec160808f053e324202cccbd00fe0b0402c407f877601fa080c413196902e600180b881d32b941ab830b0bca31ec31c83ee817309f4044408f87762f62041c2c1011101f6177813a80b309fc1aa401788d601f2001c0030172005c02c8a8d197a020a02cc0170172000c08c80831522045c5458a8f04ba332c104804c802f02e404181170006332c65e8017175632e414d4017800602e40418cbd04ba332c10481c70846005c07480eb197205640b8829f044e13dc141838103d20d4402c80c303620ab40f6821b024e136c2de83350b3231fc047832d16c50336206835d064502e600180248107000c0418a76813711541de4083800602e40418bc301362f24665837906a9020e041800315c9020e00180b9019a332c0418b5f16ce0a2c5b040838006020c12e820916be2d3c1518b66819b02e40018ccb040e0404239827f019a0aec15f80291795040600180cd05fe0b1410440cd97062eac0148bc6817306241ea4081848a110201dc235020a0802001c00b000500a60f881568007074c001802900762a0400180290076081c6658373047900ee01d8081197a29fc53a8a790172332c5444081840e0334665840d18fe29fc54483e5150d00ee003803b083e081c1508cb104460aa4223845914c500ee01d8081083e081c09c81c71996005c0b480eb01d2046c0b88165020104e61038007083e088c658811a8053001c0148a18823b0bfc54340298006001c08e841f040e119418d817900520b1c2b581a305fe28d409c8a70807710dc04d803b08e50596141840706a20ab40d8821b0369033612e80cc827307c40ec81390801000e001840482af0d6c1c64069815a2c9a001c00303e6000c034817b0b962c3c197840d039e061458d4069800607cc0bd8ccb161e10e41f580688007062466581d502f6000c0e683e913a9020e233816b02ca020c0b78156857f09fc5d68bb308ee2eba14dcbad1766)))) (q (q (ReplayFast.packedGroup 6 0x543438b788013033c103826303ee06cc2a28224800b00640028469003607fc21a817f0012315c2e084e706bd006e00280190036035c00ec7c308d2329c0db80d501a60104021401b807a086c01e824300360064002817b007a11a400e404381aa034c08a82590fed00f600d8005003232e43e1817b08d2035c01e8049034e010c0278453039a2c1c58180471611013e2348b3f168a2c8c5a380478442190c26584c9066a14bc104839d0a49010e00c8005197205ec3e1801b007a14342068863008617c43228047013e23640e68b07160607445844047823a29f2021c20d07160844158403d805a00f4229825b143900b61e982ff0235006e002801901ae006c65c846903ce159c024401b803207b40fd81f7046a06bc0618b0103ce0c8409b814118cd001600c800508d607fc21a801b18ae32cc11c817f06be170200dc019000a002623581ff086a017a002c0050f860062002c00515fe00240028043003232c420d85c101da2b0c58482471559001600d8009036e035c02380050059006e016826d0032002400d8004805b00d40168b0f00322c6404e8b14808f033c2e0804701a900b601a8009036e034c07680b9005a2cc41df8ab2805b002401a8043036e02e406980d501ae01040db80e901a61f0406b811503d2076c1a78c57007e07b42de812118ba056425282f9005a18dc133830d14e9010e01a8009036e006406b80d501a6172c58f8b3516762ad402789cf0083033c023401b836e010406785c101aa03c412b84e309ae14140eb83468013035c00480350092010c01a80190b96006c01ec03d138d006e0b18be7003627a2021c0350012035c02480b90012010a024c0cf01aa034c023c7f707b6093c0e481a48087035c06a80d3022a04dc0ed81ad034901060fd81c50349002602381af036600642e5804100122bfc05c80491585002600c81b3035e01042e5804700862cc405c8a17163a0024051404388b2103462e8c7f00aa010c1e582c9041d015622c8acf0126282a024c1470085011e0d781b3003201040b18b0100322cec594804701262cda023c09d14cd010e2068c7f01ee18e41d78b0c808301ac0ce8168807b2c1c57e8b0901222c0a01ac0870031006e5fc8bf501e62fea00cc0350036006402081b7007a0cdc06780d502920cf4061808b03f20eb42844041803606dc00c803d01ae007e06a80d3022a07a419e401b8032006c00f80278296033c06a81b3040e07e40b68084803f006c00c84610296035c01e80d106ee01bc25a87f88037006401380cf003e006c020826d0452115413a4041849a01042068c7f04da088c144827480832b2456a82df15a1009e002801a803b08b405d821c8037006c00c80cf003a007e02082490019007600d801d03460b0c2068c7f06fa31f41998ac506760d641ad821d1632108439a8b0e803b00740138043003a007a021c2ab0e0e1f441b283c505e9007e00c8cbd003e010c040815b016e04ec20b81c10b1201d412f8ac8808701a42068c7f10c6312c021401f803e06240c2808102b602dc09d8c270426309200fcb1f003e1032021c3e3009a2aea00fcb2901ea2a0200ec01904920cdc2f981f9003e1234061401b8036011c00e83a6808309241498055028a0caa00ec019049209540a2801d00e2030c0fc800d00a90076020801902da006412a804102520514124801d0186034c0ed81a48083006412a8145049201540f681f9018606bc06980ed026a010c0bd846d00820774236805707a601240558001144e055c52f405795a600045168a3306d628da020c041018e012605e85ab18a210aa021c17b0032015412a8145049207e406181af01a604d4076846d0086015c0884043808202ec030404193e227b44ec80cb13e5006e02383a70032006c06880d5092606cc0208109018600340fc812c8083006c06a80d701a21fe400c818d0085006e01a801901ae0104069811500ce1f0412881db003604a40d2401b844e0124250841d0035010600c8149035e00340208019028a05240d780c301420714052808102b60b3c09d8221009e2d0c1018b3e814b01040008245142d028600c8227029205140d780a10185010600c8149035e003402080a5059e0062052c1df13d501060d78019028a0524061827d03f2089c0cd80af038a08ec020406185fe276a020c1bf0be6018402b815b016e02040d88357014e029402080dc815f089c050c1f90be602bc11f4057809a10aa023c047162200640f282db04aa04dc0fe89fb13f204fc4fe404982560692021c4670085011e0fe89f7136627e44fe811913bd010e00f812e806b33f400c401b894a011c00d401f835e06cc006846703f2030c0a28130803700b41874019806a006400d8b0b1422073400f8b0519722c241628230803f0734004820315f617c463f81871559006e5808019806a05ec00d82290036006402b81b701aa00c45868aaf026e2b140c786b6803700640db803501ae03540698193068a055411a824f04b20ab465c81c8803300d40bd801900ae00d400f801b0451007e23280d7060e00c45868aaf14262b1465c8b1b075e0f4422b841302cd006e22b809f05cd006600d8b2700ae010c01a8cb900322d345448105058a2d2200dc04300ae00d400c8457013e29f40268a7280330c741068307014209cc13c83d90092006c00c801e8087) (ReplayFast.packedGroup 6 0x107c5418017053a06f417c84a30041008e001800d01f605c413180d5000600340b881ee801b008c0018ccb01a6034400683b7029a0542011c41f02e2070c072401d803a26ea010c0170865002600b800300420c540768009150a085414881eb004600961928a828043000c20f80208047116c1d88a86804301140af401f802e0bfa00ec297053a2a5a00dc0d301aa053c1b74019800a32c200bc44d000a1042007c1c70846003a00ac1b701aa07ac3b2841f1996216419e8367038e003e62b80eb042e00ea006c76504c6034406a81bb06dd00260f0876508b6107c10a82a5054e1d8c0628309051e05c413182f701850016000800d083a00b420d81330002003400f841d005a00dc0048005001e103c162842f0056113c00d400d8012007c0008037083a106c006826d002a00e400b8b0b161206d41b08afe802f073c0104015800a2b7c56c8459005d003601b8009001a007c0008005002a009456f85f303fe2b9c04d8aa8802b104c01c801516862ccc0778ad5048e2af200ac03506ae0ccc2ff8c4b0ffe0a4413b82db0182044a006c41b003e00dc000800515ca2cc401c8b4d0502039a004c001083a001402c4001883e000456b841f06fd000600680430012005c00f841d0826000417783b3032a01f40f083df00ee0af2000c009002e011c01b841b0826107c00083f513ba2e445c98b9706ae047a000c001082a01041e140018002278a004c01f001209e400b8037083609ec177841f04120c14148840f008e0b641c58c8d16d22d445b5804116d9002600f840f003a00541a0800907920b52004c01d115e0fcc00f8413083600740048367002a107c00b834500320cf40cb81bb19f2129200ec017003e103c00e82ef032a08ac24b8022803b0f7400f83fb002e103c00e849d00460fe41d182d880470d241c78cef05a5007600f8037066a011c20f840f039607d41e48387020e007416c82f903562aaa00ec01f081e09841384017803e0124025801719de0e74104802304ee0bac1338054802f007c013841f002e00740274017803e009c2078055002e149429684d30469015600f8027009e103c02a826119de043c1a48cf705d60e1c083827100ae149c280819101a1015e34e87ed01a901562078525078e0b42027c27904f60ad40bb82ed05a1007600b801c802b0c0418280148097107c0068aee8093003420f8aef008e00dc00f841b0826107c0248a47149626b41ab87af0bca31ec20d841f14960d5c10c8333066a0e2c13d82ed05de292417f84531486005c1684049883e0dd2013c2ef0766065414c839b0a8601ec1e6400d883e1074576800d006e107c2098af3138a106c20f829d07560d5c3ff85e518f6191a006c41d083e2bb420f840f00921164228802700962f6c0678435001a32ca025c41f009211641358ae8804f11542288161004e2f8a024c01f006e0bfc20f841b15ed00de01b83fd0092106c59d800508262b8401c8b29167a2cd416b8ab48093001420e841f0105011e20e841f15d9010e20f8aee8083113c1514037883e2bc200fc41f03a6001418c800515d500060008a488017001403f4007806e002c01b802f0082001c00f83b50192281a020c02f006e0104003801f076a00e452e840d18fe05ec2f383cf14b101061fe8037805e05ec002802f006e2b7c002841d0e6a2afa01bc02f000a10740258bd1179228f442c80b5179900be010800504c900860028021004a03240028429004900860178021006e0d140208ac700722c9c1028b22808300dc1a2804100720014003801b040a2872020c041009a2a9a020c037159600e41a28b3d040a2cda01bc037163e01e4563403787fa0014047803901ee2b2456a83bd154d00be00280d7005e2ed4044800517722d741ac8b81072a0a1c5de803705422efc5dd803d83e21adc03680c0805f00b40028abf005e2f0c5e08b5f015200dc0568bc6805f001455f802f009a03dc5b04037800a01cc04387c317a500d61c98036805f0014570402d8582001406b8088804300140e9401f800a0f5200dc17315cd005e12a8149028a079417682eb002e06e43ea81e909b20d0413381e307fd006612a814903ca0bb417580190fea006a00cc25503ca0bac0cb801902920bb400f81b906ce045c133821e803711b42098165060a078c13382b2803309540a481e505d6002408b801584ce0822004c10b0fa9001600c8005002a09ac0044015836e150426b82e303f6034c0f48198801300540598009002a05ec0028cb90032040422e8b11043a088c1168b1316320ebc0e08269017a192a004c0050036033c00c8009005a00ba004c01b002a001400c83a908ba0264004825303f614b4293854307420fcc1f883d907ae0ae4010817500c500b622e883c80370e9c00ac005068a001400d80bf002a00d400c845d0752026400481fb0a5a149c67783a1021e0f5c244848301a212940768159027203642d58b0104422c2200dc1d5002b005400d8019000a11741d48099001207ec2968527071633bc1d083dd07ae09ec16d84890906034425280ed02b203642d58ca118ba1a1c1c884171639006e002822f0752005401a83d3005a116458e8b2b165e02444e640158032001422e83a903ce026400481fb0a5a149c1c58cef07420fc41ee83d906ca09ec14882db091203440768b1f01b616ac05885f118ba)) (q (ReplayFast.packedGroup 5 0x4414a80fd085500460b8800080130dbc06180d10316038a001c02700220024010802b0002332c02e817b000600a401f8b3280230024000801302ba002c1e940098032009c008835b003a0024593401d804e007c0104011804200ac00080130016009c00c801d072e07c459286b70c0200442cb8c45011a076409b803305ba26d200ec01d183100860138031155e0004009800b004e00c458c802706b600c4016802f188a31ec1b183330c720e2c01081a116362c3c234852c804300ac0008013004e00c406a80d3161e04dc01281ed00422c6a015c21b0056009c00e8aac8057000400981eb00562fa40ae81d4805700ac01e8afd0002004c0058315042a03b4148803500722c2201ac0070002004c00581eb06da0d9c0138c0106b600d2003c001000e004a01ac0010026009c017803518f60cd41b1834f0032300a01ec17916e5001e00d8181001d0006000800715d100060038ac1003201140038001068a2be401e8027000e07c45558af5141e1adc64e824a8003001c5778001007b010c0038aec8003001c555802706b20e54000801915ea00f457c404380860116003802700622baa021c0071556009c003840b051a1f4419a800d15ed00ae01f8027804e001c57840278026002c59d80271601006e00985c101f206dc06a800b06da07ac00d80c304ae03c40d482ac804f009c10580130d5a0b7407e8042804704dc0114027802607ac00a8027008a03b40154045802603440698043826e067c011c02301c500ae59c80391669009e00981eb06da0a4413c82150ebe173459a8b1f053a273a005c0270055001e003800a80130e5c004400180022162011c02d02b231140114017849e09640d98198800f005c0034041802e09ba01fc01701ed00e600b8324806f005c01f4035802e10c2017c01718d100b600b8c40804b005c0924023802e048a00ec0170099003600b80508013005c38e4003801229f45398003001a00ac00e802304820092015c36d0846071c06981a502fa035200ec00914fa29cc1ac800d0046000c1b6802b03d6005c20684310be20cd414284d901be0d9c00e402b86b2000c1208017150a103421888570be20cd4142829104f20072006c003036e29cc0048a7d001a2a02013c1b703d6050a006c00d150900964de8aa11546005c0664023812a000a006c01718d231ec11b804d14f500260018019001a1094004804500462a140af80170006085418a8065052203b40128a86804700341b681b703d60d2c170869b00b500361b6800d03d6025a010c1a501c20c6a007c1c318ad00360db800f01a900260048a7d0046000c00680ff01da107c022845b136e) (q (ReplayFast.packedGroup 3 0xc40038ac500160cd413c829100722b42005c0270012003400a40078006009c0188ac50002006c0e1801306da093c0088cd9001e00ec0758007002a034c06a8009001607ac0138367064e135c19a8233101a09dc3008291188a014c01b8afc802b0004009801101a603b43568009000607ac013803116a62d5c4eb8017002a2d6200bc03906260a4410a8b5480230004009800303d62b34001802700622b0c56280010026067c008802301a100460008013036e069c004800301da0104568400980060004009800b15a5000e00880030002004c004819f0d5a10aa004c01306da00240d980170349004600180010026) (ReplayFast.packedGroup 1 0x2001465f40018002004c0f58003159a002401380010026004406980ed0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20898 : (runProg 6 (evenMask 217) (s20898,get4 s20898 0) p20898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h70 h73 h74 h89 h114 h119 h121 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20898 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5712,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1516 u77 77),Z6883,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2481 112),Z7685,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3701⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5996,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7046 u10 10) u74 74) u105 105),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2770,Z4751⟩,⟨⟨Z1021,(R Z6270 u75 75),Z1021,Z1021⟩,⟨(R u119 Z2006 119),(R (R (R Z7231 u10 10) u74 74) u105 105),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3075,Z5144⟩,⟨⟨(R u32 Z1215 32),Z6608,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2274 112),(R Z7401 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3399,Z5413⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z5752 u127 127),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1560 96),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2615 113),Z7811,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3769⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6068 u70 70),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1834,(R Z7152 u105 105),Z1834,Z1834⟩,(R (R u119 Z2835 119) u127 127),Z4904⟩,⟨⟨(R Z1064 u17 17),Z6356,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u112 Z2064 112),(R (R Z7259 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3125,Z5197⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z6688,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7460 u77 77),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3456,Z5486⟩⟩,⟨⟨⟨Z310,Z5823,Z310,Z310⟩,⟨(R u32 Z1628 32),(R Z6958 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2673,Z3847⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6144 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,(R (R (R Z7189 u10 10) u74 74) u77 77),Z1871,Z1871⟩,Z2959,Z5060⟩,⟨⟨Z1119,Z6432,Z1119,Z1119⟩,⟨Z2176,(R (R Z7281 u10 10) u74 74),Z2176,Z2176⟩,Z3189,Z5262⟩,⟨⟨Z1380,(R (R (R Z6748 u10 10) u74 74) u75 75),Z1380,Z1380⟩,⟨(R u112 Z2377 112),Z7531,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3528,(R Z5585 u127 127)⟩⟩,⟨⟨⟨(R Z400 u70 70),(R Z5867 u127 127),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u96 Z1653 96),(R Z7014 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2714 113),Z3870⟩,⟨⟨Z971,(R (R Z6198 u10 10) u74 74),Z971,Z971⟩,⟨Z1931,(R (R (R Z7208 u10 10) u74 74) u105 105),Z1931,Z1931⟩,Z3005,Z5097⟩,⟨⟨Z1175,(R Z6544 u105 105),Z1175,Z1175⟩,⟨Z2232,(R Z7312 u75 75),Z2232,Z2232⟩,(R u112 (R u96 Z3309 96) 112),(R Z5312 u127 127)⟩,⟨⟨(R u96 Z1450 96),(R Z6792 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2456 48),Z7600,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3644,Z5682⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5733,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1523 32),(R (R (R (R Z6901 u10 10) u70 70) u74 74) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2485 112),Z7747,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3708⟩,⟨⟨Z628,Z6018,Z628,Z628⟩,⟨Z1796,(R (R Z7052 u10 10) u74 74),Z1796,Z1796⟩,Z2780,Z4773⟩,⟨⟨Z1028,(R Z6296 u77 77),Z1028,Z1028⟩,⟨(R u119 Z2020 119),(R (R Z7236 u10 10) u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3103,Z5152⟩,⟨⟨(R u32 Z1221 32),Z6628,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2285 112),(R Z7405 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3430,Z5448⟩⟩,⟨⟨⟨(R u2 Z258 2),(R Z5760 u127 127),(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u32 Z1576 32),(R (R Z6934 u70 70) u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2645,(R Z7826 u105 105),Z2645,Z2645⟩,Z3794⟩,⟨⟨Z737,(R Z6080 u70 70),Z737,Z737⟩,⟨Z1847,(R (R (R Z7174 u10 10) u74 74) u75 75),Z1847,Z1847⟩,(R (R u119 Z2839 119) u127 127),Z4926⟩,⟨⟨Z1070,(R Z6376 u105 105),Z1070,Z1070⟩,⟨(R u112 Z2073 112),(R (R (R Z7265 u10 10) u74 74) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3154 u121 121) u127 127),Z5224⟩,⟨⟨(R Z1329 u25 25),(R (R (R Z6714 u10 10) u70 70) u74 74),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7482 u77 77),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3503,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5845,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1636 32),(R Z6966 u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2677 u114 114),Z3855⟩,⟨⟨(R u2 Z895 2),(R (R (R Z6170 u10 10) u74 74) u75 75),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7194 u10 10) u74 74) u77 77),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R (R Z2968 u50 50) u57 57),Z5065⟩,⟨⟨Z1126,Z6460,Z1126,Z1126⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7286 u10 10) u74 74),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3208,Z5266⟩,⟨⟨(R Z1411 u75 75),(R (R Z6754 u10 10) u74 74),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2388 112),(R Z7539 u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3564,Z5608⟩⟩,⟨⟨⟨Z518,(R Z5872 u127 127),Z518,Z518⟩,⟨(R u96 Z1657 96),(R (R Z7019 u70 70) u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2724 113),Z3876⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R (R Z6208 u10 10) u74 74) u105 105),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1950,(R (R Z7215 u10 10) u74 74),Z1950,Z1950⟩,(R (R Z3020 u51 51) u57 57),Z5110⟩,⟨⟨Z1186,Z6564,Z1186,Z1186⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7327 u75 75),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3326,Z5359⟩,⟨⟨(R u96 Z1457 96),(R Z6822 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2462 48),Z7654,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3651,Z5693⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z5743,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1534 32),(R (R (R Z6905 u10 10) u70 70) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z7775,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3759⟩,⟨⟨Z679,(R Z6030 u70 70),Z679,Z679⟩,⟨Z1818,(R Z7088 u105 105),Z1818,Z1818⟩,(R Z2785 u114 114),Z4843⟩,⟨⟨Z1036,(R Z6315 u77 77),Z1036,Z1036⟩,⟨(R u48 Z2039 48),(R (R (R Z7250 u10 10) u74 74) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3108,Z5173⟩,⟨⟨(R u96 Z1236 96),(R Z6652 u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2309,(R Z7417 u77 77),Z2309,Z2309⟩,Z3436,Z5462⟩⟩,⟨⟨⟨Z263,(R Z5788 u127 127),Z263,Z263⟩,⟨(R u32 Z1582 32),(R (R Z6940 u70 70) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2650 u50 50) u51 51),Z3823⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6098 u70 70),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1857,(R (R (R Z7179 u10 10) u74 74) u75 75),Z1857,Z1857⟩,(R Z2865 u55 55),(R Z5028 u127 127)⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6398,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7270 u10 10) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3163,Z5242⟩,⟨⟨(R u89 Z1337 89),(R Z6723 u70 70),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2352 48),Z7507,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3512,Z5526⟩⟩,⟨⟨⟨Z354,Z5855,Z354,Z354⟩,⟨(R u96 Z1644 96),(R (R Z6975 u70 70) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2687 49),Z3860⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z6176 u10 10) u74 74) u77 77),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1911,(R (R (R Z7199 u10 10) u74 74) u77 77),Z1911,Z1911⟩,Z2988,Z5069⟩,⟨⟨(R Z1142 u70 70),Z6476,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2189,(R (R Z7294 u75 75) u77 77),Z2189,Z2189⟩,(R Z3235 u55 55),Z5287⟩,⟨⟨(R u32 Z1426 32),(R (R Z6759 u10 10) u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2407 48),(R Z7551 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3613,Z5657⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5943,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u2 Z1727 2),(R Z7036 u70 70),(R u2 Z1727 2),(R u2 Z1727 2)⟩,Z2748,Z3880⟩,⟨⟨Z998,(R (R Z6226 u10 10) u74 74),Z998,Z998⟩,⟨Z1967,(R (R (R Z7220 u10 10) u74 74) u105 105),Z1967,Z1967⟩,Z3035,Z5132⟩,⟨⟨(R u119 Z1192 119),(R Z6576 u105 105),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2249 48),(R Z7334 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3335,Z5371⟩,⟨⟨Z1486,Z6853,Z1486,Z1486⟩,⟨(R u112 Z2473 112),Z7662,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3665,Z5698⟩⟩⟩,⟨⟨⟨⟨Z185,Z5748,Z185,Z185⟩,⟨(R u96 Z1548 96),(R (R (R (R Z6910 u10 10) u70 70) u74 74) u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2605 113),Z7796,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),(R Z6048 u70 70),(R (R (R Z718 u70 70) u74 74) u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨Z1824,Z7140,Z1824,Z1824⟩,(R u119 Z2823 119),(R Z4875 u127 127)⟩,⟨⟨Z1042,(R Z6332 u77 77),Z1042,Z1042⟩,⟨(R u48 Z2048 48),(R (R Z7255 u10 10) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3115,Z5185⟩,⟨⟨(R u96 Z1244 96),Z6672,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2315,(R Z7445 u77 77),Z2315,Z2315⟩,Z3447,Z5476⟩⟩,⟨⟨⟨Z267,(R Z5813 u127 127),Z267,Z267⟩,⟨(R u96 Z1603 96),(R Z6949 u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2662,Z3830⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6116,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1865,(R (R (R Z7185 u10 10) u74 74) u75 75),Z1865,Z1865⟩,(R u119 Z2876 119),(R Z5056 u127 127)⟩,⟨⟨Z1101,Z6416,Z1101,Z1101⟩,⟨Z2142,(R (R (R Z7275 u10 10) u74 74) u105 105),Z2142,Z2142⟩,Z3180,Z5258⟩,⟨⟨Z1348,Z6734,Z1348,Z1348⟩,⟨(R u48 Z2363 48),(R Z7524 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3521,(R Z5541 u127 127)⟩⟩,⟨⟨⟨Z377,(R Z5862 u127 127),Z377,Z377⟩,⟨(R u96 Z1648 96),(R Z6993 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2700 49),Z3864⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6185 u10 10) u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7203 u10 10) u74 74),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R (R Z2996 u114 114) u121 121),Z5077⟩,⟨⟨Z1148,Z6533,Z1148,Z1148⟩,⟨Z2204,(R (R Z7304 u75 75) u77 77),Z2204,Z2204⟩,(R u48 (R u32 Z3280 32) 48),Z5304⟩,⟨⟨(R u96 Z1440 96),(R Z6770 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2431 112),Z7566,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3617,Z5669⟩⟩,⟨⟨⟨(R Z586 u10 10),(R (R Z5962 u10 10) u74 74),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7041 u10 10) u74 74),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R Z2759 u50 50),Z3884⟩,⟨⟨Z1016,(R (R Z6236 u75 75) u77 77),Z1016,Z1016⟩,⟨Z1977,(R (R Z7226 u10 10) u74 74),Z1977,Z1977⟩,(R (R Z3051 u121 121) u127 127),Z5139⟩,⟨⟨(R u32 Z1203 32),Z6592,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2260 48),(R (R Z7370 u75 75) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3393,(R Z5389 u127 127)⟩,⟨⟨(R u89 Z1503 89),(R Z6864 u105 105),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2477 112),(R Z7670 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3675,(R Z5704 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5720,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u32 Z1520 32),(R (R (R Z6884 u10 10) u70 70) u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2482 112),Z7686,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3703⟩,⟨⟨(R Z617 u74 74),(R Z6004 u105 105),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7047 u10 10) u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2774,Z4757⟩,⟨⟨Z1023,(R Z6272 u75 75),Z1023,Z1023⟩,⟨(R u119 Z2009 119),(R (R Z7232 u10 10) u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3078,Z5145⟩,⟨⟨(R u32 Z1216 32),Z6612,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2279 112),(R Z7402 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3424,Z5415⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5757,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1561 96),(R (R (R Z6916 u10 10) u70 70) u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2616 113),Z7817,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3771⟩,⟨⟨Z724,(R Z6072 u70 70),Z724,Z724⟩,⟨Z1844,(R Z7156 u105 105),Z1844,Z1844⟩,(R u119 Z2836 119),Z4910⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6364,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u112 Z2067 112),(R (R Z7260 u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3130 u57 57),Z5203⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),Z6704,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7469 u77 77) u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3488,(R Z5487 u127 127)⟩⟩,⟨⟨⟨Z320,Z5826,Z320,Z320⟩,⟨(R u32 Z1629 32),(R Z6959 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2674,Z3848⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6148,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1873,(R (R (R Z7190 u10 10) u74 74) u77 77),Z1873,Z1873⟩,Z2962,Z5062⟩,⟨⟨Z1121,Z6444,Z1121,Z1121⟩,⟨Z2179,(R (R Z7282 u10 10) u74 74),Z2179,Z2179⟩,Z3192,Z5263⟩,⟨⟨(R u89 Z1397 89),(R (R Z6750 u10 10) u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2378 112),(R Z7532 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3531,(R Z5586 u127 127)⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z5868 u127 127),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1654 96),(R Z7015 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 (R u113 Z2718 113) 119),Z3873⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z6200 u10 10) u74 74),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1932,(R (R Z7210 u10 10) u74 74),Z1932,Z1932⟩,Z3006,Z5100⟩,⟨⟨(R u119 Z1178 119),Z6548,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z2236 u105 105),(R (R Z7313 u75 75) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R u112 (R u96 Z3310 96) 112),Z5353⟩,⟨⟨(R u96 Z1451 96),Z6813,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2457 48),Z7626,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3645,Z5685⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5738,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1531 32),(R (R (R (R Z6902 u10 10) u70 70) u74 74) u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2487 112),(R Z7753 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3715⟩,⟨⟨Z634,Z6020,Z634,Z634⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7054 u75 75),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R Z2781 u114 114),Z4778⟩,⟨⟨Z1029,(R Z6300 u77 77),Z1029,Z1029⟩,⟨(R u119 Z2022 119),(R (R Z7237 u10 10) u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3104,Z5160⟩,⟨⟨(R u96 Z1229 96),(R Z6632 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2295,(R Z7410 u77 77),Z2295,Z2295⟩,Z3432,(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5776,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u32 Z1577 32),(R (R Z6936 u70 70) u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2646,Z7848,Z2646,Z2646⟩,Z3799⟩,⟨⟨Z739,(R Z6084 u70 70),Z739,Z739⟩,⟨Z1848,(R (R (R Z7175 u10 10) u74 74) u75 75),Z1848,Z1848⟩,Z2840,Z4932⟩,⟨⟨Z1077,Z6380,Z1077,Z1077⟩,⟨(R u112 Z2074 112),(R (R Z7266 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3156 u121 121),Z5229⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R (R Z6715 u70 70) u75 75),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2349 48),Z7503,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3505,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z5852 u127 127),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1638 32),(R Z6969 u70 70),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R Z2680 u114 114),Z3856⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z6171 u10 10) u74 74) u75 75),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R (R Z7195 u10 10) u74 74) u77 77) u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R (R Z2970 u50 50) u57 57),Z5066⟩,⟨⟨Z1128,Z6464,Z1128,Z1128⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z7291 u10 10) u74 74),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3210,(R Z5267 u127 127)⟩,⟨⟨(R u32 Z1414 32),(R (R Z6755 u10 10) u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2390 112),Z7545,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3566,(R Z5624 u127 127)⟩⟩,⟨⟨⟨Z519,Z5875,Z519,Z519⟩,⟨(R u96 Z1658 96),(R (R Z7021 u70 70) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2725 113),Z3877⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6212 u10 10) u74 74),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1951,(R (R Z7217 u10 10) u74 74),Z1951,Z1951⟩,(R (R Z3023 u51 51) u57 57),Z5116⟩,⟨⟨(R u119 Z1187 119),Z6566,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z2240 u75 75),(R Z7330 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3328,Z5360⟩,⟨⟨Z1463,Z6848,Z1463,Z1463⟩,⟨(R u48 Z2466 48),Z7657,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3654,Z5694⟩⟩⟩,⟨⟨⟨⟨(R u2 Z157 2),Z5744,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u32 Z1535 32),(R (R (R Z6907 u10 10) u70 70) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7781 u105 105),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3760⟩,⟨⟨Z680,(R (R (R Z6034 u10 10) u70 70) u74 74),Z680,Z680⟩,⟨Z1820,Z7110,Z1820,Z1820⟩,(R Z2786 u114 114),(R Z4848 u127 127)⟩,⟨⟨Z1037,(R Z6316 u77 77),Z1037,Z1037⟩,⟨(R u48 Z2044 48),(R (R Z7251 u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3109,Z5178⟩,⟨⟨(R u96 Z1238 96),Z6656,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2312,(R Z7418 u77 77),Z2312,Z2312⟩,Z3437,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u2 Z264 2),Z5808,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u96 Z1599 96),(R (R Z6941 u70 70) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2651 u50 50) u51 51),Z3827⟩,⟨⟨(R Z774 u77 77),(R Z6100 u70 70),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1858,(R (R (R Z7180 u10 10) u74 74) u75 75),Z1858,Z1858⟩,Z2866,(R Z5046 u127 127)⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6400,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7271 u10 10) u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3175,Z5247⟩,⟨⟨(R u89 Z1338 89),(R (R Z6724 u70 70) u105 105),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2360 48),Z7511,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3514,Z5529⟩⟩,⟨⟨⟨Z359,(R Z5856 u127 127),Z359,Z359⟩,⟨(R u96 Z1645 96),(R Z6977 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2688 49),Z3861⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6178 u10 10) u74 74),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1918 u97 97),(R (R (R Z7200 u10 10) u74 74) u77 77),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2991,Z5070⟩,⟨⟨Z1143,Z6484,Z1143,Z1143⟩,⟨Z2192,(R (R Z7297 u75 75) u77 77),Z2192,Z2192⟩,(R Z3236 u55 55),Z5293⟩,⟨⟨(R u32 Z1430 32),(R (R Z6762 u10 10) u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2409 48),Z7555,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3614,Z5658⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z5951,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u2 Z1730 2),(R (R (R Z7037 u10 10) u74 74) u75 75),(R u2 Z1730 2),(R u2 Z1730 2)⟩,Z2749,Z3881⟩,⟨⟨Z999,(R (R Z6228 u10 10) u74 74),Z999,Z999⟩,⟨Z1971,(R (R Z7221 u10 10) u74 74),Z1971,Z1971⟩,Z3045,Z5133⟩,⟨⟨(R u119 Z1193 119),Z6580,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2254 48),(R Z7335 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3337,(R Z5372 u127 127)⟩,⟨⟨(R Z1489 u25 25),Z6854,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2474 112),Z7666,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3668,Z5699⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z5749 u127 127),Z186,Z186⟩,⟨(R u96 Z1549 96),(R (R (R Z6911 u10 10) u70 70) u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7798 u105 105),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3764⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),(R Z6056 u70 70),(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨Z1826,Z7144,Z1826,Z1826⟩,(R u119 Z2829 119),Z4889⟩,⟨⟨Z1044,(R Z6344 u77 77),Z1044,Z1044⟩,⟨(R u48 Z2050 48),(R (R Z7256 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3119,(R Z5186 u127 127)⟩,⟨⟨(R u96 Z1245 96),Z6680,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2329,(R (R Z7446 u77 77) u105 105),Z2329,Z2329⟩,Z3452,Z5479⟩⟩,⟨⟨⟨Z300,Z5814,Z300,Z300⟩,⟨(R u96 Z1604 96),(R Z6950 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2664,Z3831⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6120,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1866,(R (R (R Z7186 u10 10) u74 74) u75 75),Z1866,Z1866⟩,Z2892,Z5057⟩,⟨⟨Z1102,Z6420,Z1102,Z1102⟩,⟨Z2144,(R (R (R Z7276 u10 10) u74 74) u105 105),Z2144,Z2144⟩,Z3181,Z5259⟩,⟨⟨Z1351,Z6738,Z1351,Z1351⟩,⟨(R u48 Z2364 48),Z7526,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3522,Z5573⟩⟩,⟨⟨⟨Z378,Z5863,Z378,Z378⟩,⟨(R u96 Z1649 96),(R (R Z6994 u70 70) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 (R u113 Z2708 113) 119),Z3866⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6188 u10 10) u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R (R Z7205 u10 10) u74 74),Z1924,Z1924⟩,(R (R Z2997 u114 114) u121 121),Z5083⟩,⟨⟨Z1160,Z6535,Z1160,Z1160⟩,⟨Z2205,(R Z7308 u75 75),Z2205,Z2205⟩,(R u48 (R u32 Z3283 32) 48),Z5305⟩,⟨⟨(R u96 Z1444 96),(R Z6777 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2432 112),Z7573,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3618,(R Z5671 u127 127)⟩⟩,⟨⟨⟨(R Z588 u10 10),(R (R Z5964 u10 10) u74 74),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7043 u10 10) u74 74),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2763,Z3885⟩,⟨⟨Z1017,(R Z6248 u75 75),Z1017,Z1017⟩,⟨Z1990,(R (R Z7228 u10 10) u74 74),Z1990,Z1990⟩,Z3052,Z5140⟩,⟨⟨(R u32 Z1206 32),Z6596,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2261 48),(R Z7372 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3394,(R Z5407 u127 127)⟩,⟨⟨(R u89 Z1505 89),(R Z6866 u105 105),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2478 112),(R Z7671 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3677,Z5705⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5723,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u32 Z1521 32),(R Z6887 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2483 112),(R Z7741 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3704⟩,⟨⟨Z621,Z6008,Z621,Z621⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7050 u10 10) u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2775,Z4763⟩,⟨⟨Z1025,(R Z6288 u75 75),Z1025,Z1025⟩,⟨(R u119 Z2017 119),(R (R Z7233 u10 10) u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3081,Z5146⟩,⟨⟨(R u32 Z1218 32),Z6620,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2280 112),(R Z7403 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3427,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5758,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1570,(R (R Z6918 u70 70) u75 75),Z1570,Z1570⟩,⟨(R u113 Z2617 113),(R Z7818 u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3773⟩,⟨⟨Z735,(R (R Z6074 u70 70) u105 105),Z735,Z735⟩,⟨Z1845,Z7166,Z1845,Z1845⟩,(R (R u119 Z2837 119) u127 127),Z4915⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6368,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u112 Z2070 112),(R (R Z7263 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3152 u121 121) u127 127),Z5211⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6708,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2345 u77 77),(R (R Z7471 u77 77) u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3500,Z5500⟩⟩,⟨⟨⟨Z335,(R Z5827 u127 127),Z335,Z335⟩,⟨(R u32 Z1632 32),(R (R Z6964 u70 70) u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2675 u114 114),Z3852⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6164,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1892 u33 33),(R (R (R Z7192 u10 10) u74 74) u77 77),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2965,Z5063⟩,⟨⟨Z1122,Z6448,Z1122,Z1122⟩,⟨(R Z2183 u105 105),(R (R Z7284 u10 10) u74 74),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3193,Z5264⟩,⟨⟨(R u89 Z1399 89),(R (R Z6751 u10 10) u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2385 112),Z7533,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3533,(R Z5597 u127 127)⟩⟩,⟨⟨⟨Z404,Z5869,Z404,Z404⟩,⟨(R u96 Z1655 96),(R (R Z7016 u70 70) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3874⟩,⟨⟨(R Z984 u81 81),(R (R Z6204 u10 10) u74 74),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1934,(R (R Z7213 u10 10) u74 74),Z1934,Z1934⟩,Z3009,(R Z5101 u127 127)⟩,⟨⟨(R u119 Z1181 119),Z6552,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7318 u75 75),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3320,Z5357⟩,⟨⟨(R u96 Z1452 96),Z6816,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2458 48),Z7651,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3647,Z5687⟩⟩⟩,⟨⟨⟨⟨Z141,Z5741,Z141,Z141⟩,⟨(R u32 Z1532 32),(R (R (R Z6903 u10 10) u70 70) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7762,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3756⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6026,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1815 u67 67) u97 97),Z7083,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R Z2782 u114 114),Z4779⟩,⟨⟨Z1030,(R Z6304 u77 77),Z1030,Z1030⟩,⟨(R u119 Z2023 119),(R (R Z7248 u10 10) u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3105,(R Z5164 u127 127)⟩,⟨⟨(R u96 Z1232 96),(R Z6636 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2305,(R Z7414 u77 77),Z2305,Z2305⟩,Z3433,Z5455⟩⟩,⟨⟨⟨Z261,(R Z5778 u127 127),Z261,Z261⟩,⟨(R u32 Z1579 32),(R (R Z6937 u70 70) u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2647,Z3810⟩,⟨⟨Z740,(R Z6092 u70 70),Z740,Z740⟩,⟨Z1854,(R (R (R Z7176 u10 10) u74 74) u75 75),Z1854,Z1854⟩,(R Z2862 u55 55),(R Z5001 u127 127)⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6384,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7267 u10 10) u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z3157 u121 121) u127 127),Z5230⟩,⟨⟨(R Z1333 u10 10),(R Z6718 u70 70),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2350 48),Z7504,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3506,(R Z5507 u127 127)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5853,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1642 32),(R Z6970 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2681,Z3857⟩,⟨⟨Z920,(R (R (R Z6172 u10 10) u74 74) u75 75),Z920,Z920⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7196 u10 10) u74 74) u77 77),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2984,Z5067⟩,⟨⟨Z1134,(R Z6468 u105 105),Z1134,Z1134⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R Z7292 u10 10) u74 74),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,(R Z3233 u55 55),Z5272⟩,⟨⟨(R u32 Z1419 32),(R (R Z6756 u10 10) u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2404 48),(R Z7547 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3589,Z5645⟩⟩,⟨⟨⟨Z522,(R Z5879 u70 70),Z522,Z522⟩,⟨Z1712,(R Z7029 u70 70),Z1712,Z1712⟩,(R u113 Z2726 113),Z3878⟩,⟨⟨Z989,(R (R Z6216 u10 10) u74 74),Z989,Z989⟩,⟨Z1955,(R (R Z7218 u10 10) u74 74),Z1955,Z1955⟩,(R (R Z3025 u51 51) u57 57),Z5122⟩,⟨⟨(R u119 Z1189 119),Z6568,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z7331 u75 75),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3331,(R Z5362 u127 127)⟩,⟨⟨Z1466,Z6850,Z1466,Z1466⟩,⟨(R u48 Z2471 48),Z7658,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3658,Z5695⟩⟩⟩,⟨⟨⟨⟨Z158,Z5745,Z158,Z158⟩,⟨(R u96 Z1546 96),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2603 113),Z7785,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3761⟩,⟨⟨Z695,(R (R (R Z6036 u10 10) u70 70) u74 74),Z695,Z695⟩,⟨Z1821,Z7113,Z1821,Z1821⟩,(R u119 Z2817 119),Z4854⟩,⟨⟨Z1040,(R Z6320 u77 77),Z1040,Z1040⟩,⟨(R u48 Z2045 48),(R (R Z7252 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3113,Z5183⟩,⟨⟨(R u96 Z1241 96),Z6664,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2313,(R Z7421 u77 77),Z2313,Z2313⟩,Z3439,Z5464⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5809,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u96 Z1600 96),(R (R Z6944 u70 70) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2652 u50 50) u51 51),Z3828⟩,⟨⟨(R Z775 u75 75),(R (R Z6104 u10 10) u74 74),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1859,(R (R (R (R Z7181 u10 10) u74 74) u75 75) u105 105),Z1859,Z1859⟩,(R u119 Z2867 119),(R Z5053 u127 127)⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6402,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2136,(R (R (R Z7272 u10 10) u74 74) u105 105),Z2136,Z2136⟩,Z3176,Z5252⟩,⟨⟨(R u89 Z1340 89),(R Z6729 u70 70),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2361 48),Z7522,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3515,Z5537⟩⟩,⟨⟨⟨Z365,Z5857,Z365,Z365⟩,⟨(R u96 Z1646 96),(R Z6980 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u49 Z2698 49),Z3862⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6182 u10 10) u74 74),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7201 u10 10) u74 74) u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R (R Z2993 u114 114) u121 121),Z5071⟩,⟨⟨(R Z1145 u70 70),Z6488,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2201,(R (R Z7298 u75 75) u77 77),Z2201,Z2201⟩,Z3264,Z5298⟩,⟨⟨(R u32 Z1431 32),(R (R Z6763 u10 10) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2411 48),Z7559,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3615,Z5661⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R Z5954 u70 70),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1749,(R (R (R Z7038 u10 10) u74 74) u77 77),Z1749,Z1749⟩,Z2750,Z3882⟩,⟨⟨Z1002,(R (R Z6230 u10 10) u74 74),Z1002,Z1002⟩,⟨(R Z1974 u70 70),(R (R Z7222 u10 10) u74 74),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R (R Z3046 u121 121) u127 127),(R Z5137 u127 127)⟩,⟨⟨(R u119 Z1194 119),Z6582,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2255 48),(R Z7360 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3339,Z5373⟩,⟨⟨(R u89 Z1497 89),Z6855,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2475 112),(R Z7667 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3670,Z5700⟩⟩⟩,⟨⟨⟨⟨Z187,Z5750,Z187,Z187⟩,⟨(R u96 Z1556 96),(R (R (R Z6912 u10 10) u70 70) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7802 u105 105),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3765⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z6062 u70 70),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1828,Z7147,Z1828,Z1828⟩,(R u119 Z2832 119),(R Z4902 u127 127)⟩,⟨⟨Z1057,(R Z6348 u77 77),Z1057,Z1057⟩,⟨(R u112 Z2058 112),(R (R Z7257 u10 10) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3120,(R Z5189 u127 127)⟩,⟨⟨(R u89 Z1281 89),Z6684,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2335,(R Z7452 u77 77),Z2335,Z2335⟩,Z3454,(R Z5480 u127 127)⟩⟩,⟨⟨⟨Z308,(R Z5815 u127 127),Z308,Z308⟩,⟨(R u96 Z1606 96),(R (R Z6952 u70 70) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2671,Z3832⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6124,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1869,(R (R (R Z7187 u10 10) u74 74) u75 75),Z1869,Z1869⟩,Z2946,Z5058⟩,⟨⟨Z1105,(R Z6424 u105 105),Z1105,Z1105⟩,⟨(R Z2159 u10 10),(R (R (R Z7277 u10 10) u74 74) u105 105),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3182,Z5260⟩,⟨⟨(R Z1359 u74 74),(R Z6741 u105 105),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2375 112),Z7529,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3524,Z5574⟩⟩,⟨⟨⟨Z379,Z5864,Z379,Z379⟩,⟨(R u96 Z1650 96),(R Z7000 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2712 113),Z3868⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6194 u10 10) u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1927,(R (R Z7206 u10 10) u74 74),Z1927,Z1927⟩,(R Z2998 u114 114),Z5091⟩,⟨⟨(R Z1172 u55 55),Z6536,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2209,(R Z7310 u75 75),Z2209,Z2209⟩,(R u48 (R u32 Z3284 32) 48),(R Z5306 u127 127)⟩,⟨⟨(R u96 Z1445 96),(R Z6780 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2434 112),Z7577,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619,Z5678⟩⟩,⟨⟨⟨Z590,(R Z5968 u75 75),Z590,Z590⟩,⟨Z1765,(R (R Z7044 u10 10) u74 74),Z1765,Z1765⟩,Z2764,Z3886⟩,⟨⟨Z1018,(R Z6260 u75 75),Z1018,Z1018⟩,⟨Z1995,(R (R Z7229 u10 10) u74 74),Z1995,Z1995⟩,Z3054,Z5141⟩,⟨⟨(R u32 Z1209 32),Z6600,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2269 112),(R Z7376 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3395,Z5410⟩,⟨⟨Z1507,(R Z6868 u105 105),Z1507,Z1507⟩,⟨(R u112 Z2479 112),(R Z7672 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3684,(R Z5706 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5727,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1522 32),(R Z6891 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2484 112),Z7743,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3706⟩,⟨⟨Z622,Z6012,Z622,Z622⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7051 u10 10) u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2776,(R Z4767 u127 127)⟩,⟨⟨Z1027,(R Z6292 u75 75),Z1027,Z1027⟩,⟨(R u119 Z2019 119),(R (R Z7235 u10 10) u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3101,(R Z5147 u127 127)⟩,⟨⟨(R u32 Z1219 32),Z6624,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2281 112),(R (R Z7404 u77 77) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3428,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5759,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1575 32),(R (R Z6923 u70 70) u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2628,(R Z7824 u105 105),Z2628,Z2628⟩,Z3774⟩,⟨⟨Z736,(R (R Z6076 u70 70) u105 105),Z736,Z736⟩,⟨Z1846,(R (R (R (R Z7173 u10 10) u74 74) u75 75) u77 77),Z1846,Z1846⟩,(R (R u119 Z2838 119) u127 127),Z4916⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6372,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u112 Z2071 112),(R (R Z7264 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3153 u121 121) u127 127),Z5217⟩,⟨⟨Z1307,Z6712,Z1307,Z1307⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7473 u77 77) u105 105),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3501,Z5501⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5835,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1633 32),(R Z6965 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2676 u114 114),Z3854⟩,⟨⟨Z883,Z6168,Z883,Z883⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z7193 u10 10) u74 74) u77 77),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R (R Z2967 u50 50) u57 57),Z5064⟩,⟨⟨Z1125,Z6456,Z1125,Z1125⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7285 u10 10) u74 74),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3207,Z5265⟩,⟨⟨(R u89 Z1401 89),(R (R Z6752 u10 10) u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2386 112),Z7538,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3540,Z5603⟩⟩,⟨⟨⟨(R Z405 u70 70),(R Z5871 u127 127),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1656 96),(R (R Z7017 u70 70) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 (R u113 Z2720 113) 119),Z3875⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R (R Z6206 u10 10) u74 74) u105 105),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1948,(R (R Z7214 u10 10) u74 74),Z1948,Z1948⟩,Z3018,Z5104⟩,⟨⟨Z1185,Z6560,Z1185,Z1185⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7319 u75 75),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3322,Z5358⟩,⟨⟨(R u96 Z1456 96),Z6817,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2461 48),(R Z7653 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3649,(R Z5692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),(R Z5742 u127 127),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1533 32),(R (R (R Z6904 u10 10) u70 70) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2511 113),Z7771,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6028,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1817 u67 67) u97 97),Z7086,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R Z2783 u114 114),(R Z4812 u127 127)⟩,⟨⟨Z1031,(R Z6313 u77 77),Z1031,Z1031⟩,⟨Z2025,(R (R Z7249 u10 10) u74 74),Z2025,Z2025⟩,Z3107,Z5167⟩,⟨⟨(R u96 Z1235 96),(R Z6648 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2308,(R (R Z7416 u77 77) u105 105),Z2308,Z2308⟩,Z3434,Z5459⟩⟩,⟨⟨⟨Z262,Z5784,Z262,Z262⟩,⟨(R u32 Z1581 32),(R (R (R Z6939 u70 70) u77 77) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2648,Z3813⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z6096 u70 70),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1856,(R (R (R Z7178 u10 10) u74 74) u75 75),Z1856,Z1856⟩,(R Z2864 u55 55),Z5007⟩,⟨⟨(R Z1090 u81 81),Z6396,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7269 u10 10) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3158,Z5236⟩,⟨⟨(R u89 Z1335 89),(R Z6722 u70 70),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2351 48),(R Z7505 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3510,(R Z5508 u127 127)⟩⟩,⟨⟨⟨Z353,Z5854,Z353,Z353⟩,⟨(R u96 Z1643 96),(R Z6974 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u49 Z2686 49),Z3859⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z6174 u10 10) u74 74) u77 77),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1899,(R (R (R Z7197 u10 10) u74 74) u77 77),Z1899,Z1899⟩,Z2985,Z5068⟩,⟨⟨Z1139,Z6472,Z1139,Z1139⟩,⟨(R Z2188 u74 74),(R (R Z7293 u75 75) u77 77),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3234,Z5280⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z6757 u10 10) u74 74) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2405 48),(R Z7550 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3593,(R Z5652 u127 127)⟩⟩,⟨⟨⟨Z531,Z5934,Z531,Z531⟩,⟨Z1723,(R Z7030 u70 70),Z1723,Z1723⟩,Z2734,Z3879⟩,⟨⟨Z993,(R (R Z6224 u10 10) u74 74),Z993,Z993⟩,⟨Z1956,(R (R Z7219 u10 10) u74 74),Z1956,Z1956⟩,Z3034,Z5127⟩,⟨⟨(R u119 Z1190 119),Z6572,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2243 48),(R Z7333 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3333,Z5368⟩,⟨⟨Z1476,Z6851,Z1476,Z1476⟩,⟨(R u112 Z2472 112),(R Z7660 u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3663,Z5696⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z5746 u127 127),Z159,Z159⟩,⟨(R u96 Z1547 96),(R (R (R Z6909 u10 10) u70 70) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2604 113),Z7790,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩,⟨⟨(R Z697 u10 10),(R (R Z6044 u70 70) u77 77),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1822,Z7131,Z1822,Z1822⟩,(R u119 Z2819 119),Z4857⟩,⟨⟨Z1041,(R (R Z6324 u77 77) u105 105),Z1041,Z1041⟩,⟨(R u48 Z2047 48),(R (R Z7254 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3114,Z5184⟩,⟨⟨(R u96 Z1242 96),Z6668,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2314,(R Z7422 u77 77),Z2314,Z2314⟩,Z3445,Z5473⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5812,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u96 Z1601 96),(R (R Z6945 u70 70) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2660,Z3829⟩,⟨⟨Z777,(R Z6112 u77 77),Z777,Z777⟩,⟨Z1860,(R (R (R Z7182 u10 10) u74 74) u75 75),Z1860,Z1860⟩,(R u119 Z2870 119),(R Z5055 u127 127)⟩,⟨⟨Z1095,Z6404,Z1095,Z1095⟩,⟨Z2138,(R (R (R Z7273 u10 10) u74 74) u105 105),Z2138,Z2138⟩,Z3179,Z5253⟩,⟨⟨(R u89 Z1342 89),(R (R Z6731 u10 10) u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2362 48),Z7523,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3519,Z5540⟩⟩,⟨⟨⟨Z366,(R Z5861 u127 127),Z366,Z366⟩,⟨(R u96 Z1647 96),(R Z6981 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u49 Z2699 49),Z3863⟩,⟨⟨Z936,(R (R Z6184 u10 10) u74 74),Z936,Z936⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7202 u10 10) u74 74),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R (R Z2994 u114 114) u121 121),(R Z5072 u127 127)⟩,⟨⟨(R Z1147 u70 70),Z6492,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2203,(R (R Z7301 u75 75) u77 77),Z2203,Z2203⟩,(R u48 (R u32 Z3274 32) 48),Z5303⟩,⟨⟨(R u32 Z1432 32),(R (R Z6764 u75 75) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2429 112),Z7560,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616,Z5668⟩⟩,⟨⟨⟨Z565,Z5960,Z565,Z565⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7039 u10 10) u74 74),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2754,Z3883⟩,⟨⟨Z1015,(R (R Z6232 u10 10) u74 74),Z1015,Z1015⟩,⟨(R Z1976 u70 70),(R (R Z7225 u10 10) u74 74),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R (R Z3047 u121 121) u127 127),Z5138⟩,⟨⟨Z1195,Z6584,Z1195,Z1195⟩,⟨(R u48 Z2259 48),(R Z7364 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3392,Z5388⟩,⟨⟨(R u89 Z1499 89),(R Z6856 u105 105),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2476 112),(R Z7668 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3672,Z5702⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z5751 u127 127),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1558 96),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7810,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3767⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R Z6064 u70 70),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1832,Z7151,Z1832,Z1832⟩,(R (R u119 Z2834 119) u127 127),(R Z4903 u127 127)⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6352,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2061 112),(R (R (R Z7258 u10 10) u74 74) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3121,(R Z5192 u127 127)⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),Z6686,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R Z2342 u105 105),(R (R Z7454 u77 77) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3455,Z5484⟩⟩,⟨⟨⟨Z309,(R Z5816 u127 127),Z309,Z309⟩,⟨(R Z1624 u127 127),(R Z6957 u70 70),(R Z1624 u127 127),(R Z1624 u127 127)⟩,Z2672,Z3842⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6136,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1870,(R (R (R Z7188 u10 10) u74 74) u77 77),Z1870,Z1870⟩,Z2958,Z5059⟩,⟨⟨Z1114,Z6428,Z1114,Z1114⟩,⟨(R Z2162 u10 10),(R (R Z7278 u10 10) u74 74),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3184,Z5261⟩,⟨⟨Z1360,Z6742,Z1360,Z1360⟩,⟨(R u112 Z2376 112),Z7530,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3525,(R Z5576 u127 127)⟩⟩,⟨⟨⟨Z385,Z5866,Z385,Z385⟩,⟨(R u96 Z1651 96),(R Z7008 u70 70),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2713 113),Z3869⟩,⟨⟨Z967,(R (R Z6196 u10 10) u74 74),Z967,Z967⟩,⟨Z1930,(R (R Z7207 u10 10) u74 74),Z1930,Z1930⟩,Z2999,Z5093⟩,⟨⟨(R Z1173 u55 55),Z6540,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2223,(R Z7311 u75 75),Z2223,Z2223⟩,(R u112 (R u96 Z3306 96) 112),(R Z5309 u127 127)⟩,⟨⟨(R u96 Z1446 96),(R (R Z6786 u77 77) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2436 112),Z7588,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3620,(R Z5679 u127 127)⟩⟩,⟨⟨⟨(R Z591 u10 10),Z5992,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7045 u10 10) u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2769,Z4745⟩,⟨⟨Z1019,(R (R Z6268 u75 75) u105 105),Z1019,Z1019⟩,⟨(R Z2002 u55 55),(R (R Z7230 u10 10) u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3074,Z5143⟩,⟨⟨(R u32 Z1210 32),(R Z6604 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2273 112),(R Z7391 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3397,(R Z5411 u127 127)⟩,⟨⟨(R u89 Z1510 89),Z6876,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2480 112),Z7681,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3699,(R Z5707 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20898 ok20898)
