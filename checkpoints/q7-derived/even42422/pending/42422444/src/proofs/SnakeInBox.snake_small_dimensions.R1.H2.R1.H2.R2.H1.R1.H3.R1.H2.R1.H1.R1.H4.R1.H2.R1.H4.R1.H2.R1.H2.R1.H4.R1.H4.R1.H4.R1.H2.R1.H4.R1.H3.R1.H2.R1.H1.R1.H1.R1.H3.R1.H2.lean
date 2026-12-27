import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s26149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6051207670890045292552) (lf 57349) (lf 57349)) (node (lf 3288670225) (lf 115454224154650) (lf 3288670225) (lf 3288670225)) (lf 6241869909) (lf 3260743)) (node (node (lf 112710479126669) (lf 9076437672385918910476) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622809) (lf 9224263839749136498724) (lf 16711622809) (lf 16711622809)) (lf 13503584177088541343790) (lf 3383707)) (node (node (lf 30238650327059) (lf 909805195020681230) (lf 30238650327059) (lf 30238650327059)) (node (lf 14228750536) (lf 1107996566926999602) (lf 14228750536) (lf 14228750536)) (lf 69827377979483) (lf 927833893154439208)) (node (node (lf 99517413531813) (lf 1098960780235325462) (lf 99517413531813) (lf 99517413531813)) (lf 7583965201) (lf 3293449) (lf 1080977171206242382))) (node (node (node (lf 2617319431) (lf 738665109035188232) (lf 2617319431) (lf 2617319431)) (node (lf 1378133375302656018) (lf 108858899480602) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 1761439) (lf 3277139)) (node (node (lf 81605370723245044522893318) (lf 738667308058443788) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8389107771) (lf 9003083054849314373668) (lf 8389107771) (lf 8389107771)) (lf 16175186096) (lf 963859940119330832)) (node (node (lf 10330573028833030774792) (lf 9224110705267177717774) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12101460473106039095304) (lf 7748542346939895201862) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 9298289549712696230074) (lf 810743601377476654)) (node (node (lf 11879653541) (lf 945838390623125526) (lf 11879653541) (lf 11879653541)) (lf 1531287651155116117) (lf 3244315) (lf 1144052854756982908))) (node (node (node (lf 79791760605864921497911300) (lf 1107960283042988040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 134148204101658) (lf 1499191) (lf 1499191)) (lf 958501) (lf 3211631)) (node (node (lf 79724190736521) (lf 909804095509250060) (lf 79724190736521) (lf 79724190736521)) (node (lf 9298010295745849426076) (lf 1107994367903711270) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 139104933028021) (lf 1144003925751349272)) (node (node (lf 1286173) (lf 7748524301755060109326) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 9076897071433748742214) (lf 1679437) (lf 1679437)) (lf 115457138711704186634747966) (lf 981883685752750132)) (node (node (lf 7315234853) (lf 7748542320551616135190) (lf 7315234853) (lf 7315234853)) (lf 118211661586583) (lf 3260711) (lf 1071934784021995534))) (node (node (node (lf 122891) (lf 945830695786921992) (lf 122891) (lf 122891)) (node (lf 3825655849) (lf 1107975676205776932) (lf 3825655849) (lf 3825655849)) (lf 16846282987) (lf 3449251)) (node (node (lf 14295441555) (lf 1098955282677858316) (lf 14295441555) (lf 14295441555)) (node (lf 17114325175) (lf 1099009158747635750) (lf 17114325175) (lf 17114325175)) (lf 9372063017957968363734) (lf 837759151492251678)) (node (node (lf 270367) (lf 1071934784022609934) (lf 270367) (lf 270367)) (node (lf 113813078204559) (lf 1071972167417954386) (lf 113813078204559) (lf 113813078204559)) (lf 1056881) (lf 927843788759089210)) (node (node (lf 7449468967) (lf 9076897045045469675542) (lf 7449468967) (lf 7449468967)) (lf 1794139) (lf 3309875) (lf 630578717172793352)))) (node (node (node (node (lf 155655) (lf 7453160220494521352200) (lf 155655) (lf 155655)) (node (lf 11879702697) (lf 135247849373722) (lf 11879702697) (lf 11879702697)) (lf 6241820749) (lf 3539273)) (node (node (lf 918820095555379338) (lf 9002686724887965515788) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8254873651) (lf 9002920925262728740900) (lf 8254873651) (lf 8254873651)) (lf 140203907735727) (lf 3506559)) (node (node (lf 84023517438318590189256710) (lf 1098956382188814350) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1630279) (lf 1098993765584617522) (lf 1630279) (lf 1630279)) (lf 1702428837122097210) (lf 1116985077504344104)) (node (node (lf 30239724216359) (lf 738672805616582678) (lf 30239724216359) (lf 30239724216359)) (lf 12470404365078758055954) (lf 3293455) (lf 981901277938794580))) (node (node (node (lf 4764852231) (lf 738665112927502344) (lf 4764852231) (lf 4764852231)) (node (lf 33538661834789) (lf 1126008766681628698) (lf 33538661834789) (lf 33538661834789)) (lf 1144034166482518174) (lf 3391829)) (node (node (lf 783713206245908618) (lf 738667311950757900) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107757) (lf 9224480012531250675748) (lf 8389107757) (lf 8389107757)) (lf 16846348531) (lf 756694357796782104)) (node (node (lf 32437673631771) (lf 945833992576614414) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646729) (lf 9224281872839343685702) (lf 1646729) (lf 1646729)) (lf 114852675792889672658419804) (lf 927837191689322542)) (node (node (lf 828759099802157192) (lf 1107967979624382486) (lf 828759099802157192) (lf 828759099802157192)) (lf 2007253) (lf 3391773) (lf 7896017195049270280216))) (node (node (node (lf 110512261243017) (lf 74774038855688) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633258023) (lf 1108016358136594458) (lf 65424633258023) (lf 65424633258023)) (lf 16577847527) (lf 3342703)) (node (node (lf 96766755192968) (lf 1098955282677383180) (lf 96766755192968) (lf 96766755192968)) (node (lf 8523341883) (lf 1098989367538040870) (lf 8523341883) (lf 8523341883)) (lf 1117027414004367540) (lf 837759151358033948)) (node (node (lf 10478164998020239958028) (lf 9076689875064563744782) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13758972044) (lf 8781596046065551425610) (lf 13758972044) (lf 13758972044)) (lf 140204578889967) (lf 837769597188259894)) (node (node (lf 97318390243469) (lf 9224281846451064619030) (lf 97318390243469) (lf 97318390243469)) (lf 16577650839) (lf 3457321) (lf 891802894830452772))) (node (node (node (lf 614411) (lf 1098953083654602760) (lf 614411) (lf 614411)) (node (lf 8120639541) (lf 945846087204618276) (lf 8120639541) (lf 8120639541)) (lf 7584194605) (lf 3219847)) (node (node (lf 14295474329) (lf 675618011176157198) (lf 14295474329) (lf 14295474329)) (node (lf 516129) (lf 1126034055449444390) (lf 516129) (lf 516129)) (lf 9372063017957162926262) (lf 954852741804097566)) (node (node (lf 1351843) (lf 9003083042754686468110) (lf 1351843) (lf 1351843)) (node (lf 16040714439) (lf 9003083080138081812562) (lf 16040714439) (lf 16040714439)) (lf 3227907) (lf 1080966176089964602)) (node (node (lf 131404458745999) (lf 90163309215770) (lf 131404458745999) (lf 131404458745999)) (lf 67626072694859) (lf 3424567) (lf 9076428662987640897544)))) (node (node (node (node (lf 1335435) (lf 9224047651573859532808) (lf 1335435) (lf 1335435)) (node (lf 11879686289) (lf 115454224252954) (lf 11879686289) (lf 11879686289)) (lf 6241755165) (lf 3293515)) (node (node (lf 25840603766799) (lf 76969169600524) (lf 25840603766799) (lf 25840603766799)) (node (lf 12752224443) (lf 8781596025174830497828) (lf 12752224443) (lf 12752224443)) (lf 9372026984762366017710) (lf 756694357259911184)) (node (node (lf 118208171548823) (lf 738668407570071566) (lf 118208171548823) (lf 118208171548823)) (node (lf 1468216364308684806) (lf 134148204101682) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 140204713140443) (lf 837764099630121004)) (node (node (lf 1324087979945549830) (lf 738672809508896790) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 1089990970954121427) (lf 3211543) (lf 1117010366271782998))) (node (node (node (lf 1122313) (lf 9224110701968642834440) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136868) (lf 1107996566926999578) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1990887) (lf 3391835)) (node (node (lf 927837191354310794) (lf 9224110704167666089996) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107357) (lf 7248166950) (lf 12685107357) (lf 12685107357)) (lf 68727597867093) (lf 819744752580083736)) (node (node (lf 50029859659795) (lf 1107963581577871374) (lf 50029859659795) (lf 50029859659795)) (node (lf 1486237360156401674) (lf 9076743949046417866822) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 114852675792886373586534460) (lf 1116988376039227438)) (node (node (lf 163830319906826) (lf 945838390623223830) (lf 163830319906826) (lf 163830319906826)) (lf 47834326425623) (lf 3440927) (lf 8043618180232095678508))) (node (node (node (lf 109962438312073) (lf 7453376393276635529224) (lf 109962438312073) (lf 109962438312073)) (node (lf 93696104730989123407855638) (lf 1126035154961088538) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16712081609) (lf 3482023)) (node (node (lf 3422740499) (lf 9002902897670079692812) (lf 3422740499) (lf 3422740499)) (node (lf 8523341871) (lf 1071972167417741350) (lf 8523341871) (lf 8523341871)) (lf 69827109511255) (lf 981874339434151964)) (node (node (lf 10551816850933027127318) (lf 9002920913168100835342) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 61028197556295) (lf 1098989367538319434) (lf 61028197556295) (lf 61028197556295)) (lf 17114816703) (lf 954863187500105782)) (node (node (lf 96768634421388) (lf 9224317875248083648534) (lf 96768634421388) (lf 96768634421388)) (lf 5973401673) (lf 3260715) (lf 130849265991713))) (node (node (node (lf 111060205011083) (lf 9224470989938833129480) (lf 111060205011083) (lf 111060205011083)) (node (lf 12416639145) (lf 1107975676205875236) (lf 12416639145) (lf 12416639145)) (lf 68726792233005) (lf 3342715)) (node (node (lf 116558702772370) (lf 7453160223793056235534) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564861) (lf 1071965570347876402) (lf 1564861) (lf 1564861)) (lf 113643749955258445950812216) (lf 1116982328389730334)) (node (node (lf 3020234789) (lf 9224470993237368012814) (lf 3020234789) (lf 3020234789)) (node (lf 1071970524325265550) (lf 9224480037820018114642) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3318163) (lf 927851485340483656)) (node (node (lf 130854635823246) (lf 90167201529882) (lf 130854635823246) (lf 130854635823246)) (lf 12765696388745191374922) (lf 3408193) (lf 639585917232857096)))) (node (node (node (node (lf 2483101701) (lf 909801896485797896) (lf 2483101701) (lf 2483101701)) (node (lf 16174686353) (lf 135247849472026) (lf 16174686353) (lf 16174686353)) (lf 2089179) (lf 3359055)) (node (node (lf 43433863536651) (lf 1098955282677186572) (lf 43433863536651) (lf 43433863536651)) (node (lf 1548349) (lf 1071946878650515492) (lf 1548349) (lf 1548349)) (lf 111225898279995991998988336) (lf 819744752043212816)) (node (node (lf 963870386017198226) (lf 738668411462385678) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 126458200129735) (lf 1108016358136594482) (lf 126458200129735) (lf 126458200129735)) (lf 9372081034555501134042) (lf 981879287706239020)) (node (node (lf 22542605918217) (lf 9224110709665224228886) (lf 22542605918217) (lf 22542605918217)) (lf 1089990970954113170) (lf 3375385) (lf 1135026963804553306))) (node (node (node (lf 22541666230281) (lf 945830694041731080) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702859460773) (lf 1098993765584617498) (lf 134702859460773) (lf 134702859460773)) (lf 1990819) (lf 3408225)) (node (node (lf 82208726765350394861289480) (lf 1071933684510408716) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091061) (lf 945864778902454310) (lf 16980091061) (lf 16980091061)) (lf 8389566517) (lf 963859940656201752)) (node (node (lf 50031738707987) (lf 78072573739022) (lf 50031738707987) (lf 50031738707987)) (node (lf 1053962173398221003) (lf 1107994367904022598) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16980590780) (lf 837768497676632116)) (node (node (lf 3288703013) (lf 1107967979624480790) (lf 3288703013) (lf 3288703013)) (lf 12618104419557713690646) (lf 3309861) (lf 9371873826633658515502))) (node (node (node (lf 1812045835) (lf 7748542312855034740744) (lf 1812045835) (lf 1812045835)) (node (lf 135252279746710) (lf 945846087204519972) (lf 135252279746710) (lf 135252279746710)) (lf 136355549855944) (lf 3252619)) (node (node (lf 5570453523) (lf 945832894810177548) (lf 5570453523) (lf 5570453523)) (node (lf 12819325087) (lf 130849266565158) (lf 12819325087) (lf 12819325087)) (lf 1684415537923153974) (lf 774708756708950046)) (node (node (lf 10671546511) (lf 8781596013080202592270) (lf 10671546511) (lf 10671546511)) (node (lf 12322920481182758551566) (lf 9076870052035007725642) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1148555360443678910) (lf 1116992774085738550)) (node (node (lf 3288719399) (lf 1125982378402873366) (lf 3288719399) (lf 3288719399)) (lf 8120901717) (lf 3522861) (lf 1098987169387544646))) (node (node (node (lf 81000834017453136196747268) (lf 639588116256112652) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622745) (lf 891802893421166628) (lf 12416622745) (lf 12416622745)) (lf 62129856700463) (lf 3441021)) (node (node (lf 1237015) (lf 738668406630465550) (lf 1237015) (lf 1237015)) (node (lf 1548465) (lf 945866977925742642) (lf 1548465) (lf 1548465)) (lf 16712130745) (lf 810740302842593320)) (node (node (lf 3557138469) (lf 82466727739414) (lf 3557138469) (lf 3557138469)) (lf 5436448841) (lf 3482023) (lf 1144024267454660680)) (node (node (lf 7583703087) (lf 1125990074983677978) (lf 7583703087) (lf 7583703087)) (lf 16846119123) (lf 3522881) (lf 639585921125171208))))) (node (node (node (node (node (lf 90117) (lf 675614713446580232) (lf 90117) (lf 90117)) (node (lf 7583703081) (lf 7248068634) (lf 7583703081) (lf 7583703081)) (lf 6241869901) (lf 3293511)) (node (node (lf 112711552868493) (lf 6051207673089068548108) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 7748542328248197529636) (lf 1531963) (lf 1531963)) (lf 1648386740299874350) (lf 3408255)) (node (node (lf 47830836371475) (lf 945833992576516110) (lf 47830836371475) (lf 47830836371475)) (node (lf 1671368) (lf 1126010965704917042) (lf 1671368) (lf 1671368)) (lf 69827377979451) (lf 963862690173468712)) (node (node (lf 94569275629730) (lf 1107967979624284182) (lf 94569275629730) (lf 94569275629730)) (lf 1728595) (lf 3178765) (lf 1135020366734786638))) (node (node (node (lf 4764803079) (lf 7305649318299359805448) (lf 4764803079) (lf 4764803079)) (node (lf 1378133375436873746) (lf 1071965570347876378) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 2089167) (lf 3293523)) (node (node (lf 96217938927759) (lf 7305649320498383061004) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074925) (lf 9076870031144286797860) (lf 4094074925) (lf 4094074925)) (lf 16577896691) (lf 1080953530431176720)) (node (node (lf 10268893321) (lf 78068681326606) (lf 10268893321) (lf 10268893321)) (node (lf 1646791) (lf 909835983628353606) (lf 1646791) (lf 1646791)) (lf 9372076526007534436538) (lf 819750800632234030)) (node (node (lf 12416524453) (lf 82470620151830) (lf 12416524453) (lf 12416524453)) (lf 16443416787) (lf 3277083) (lf 6641539518842936737816))) (node (node (node (lf 92919001391241) (lf 891787497708077064) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339772796967) (lf 135247849947162) (lf 31339772796967) (lf 31339772796967)) (lf 1958119) (lf 3244399)) (node (node (lf 97316511015053) (lf 945832893065084940) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564735) (lf 945866977925742630) (lf 1564735) (lf 1564735)) (lf 136905641074869) (lf 734173611149213724)) (node (node (lf 10478020867438799962124) (lf 891790798793261070) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 59928551710733) (lf 9224471024023693590598) (lf 59928551710733) (lf 59928551710733)) (lf 14093889002893577470014) (lf 1080962877555081268)) (node (node (lf 7315365933) (lf 909809595349286934) (lf 7315365933) (lf 7315365933)) (lf 135804116164759) (lf 3309863) (lf 1107967979624341526))) (node (node (node (lf 5033287691) (lf 8781596009781667708936) (lf 5033287691) (lf 5033287691)) (node (lf 3825655833) (lf 1125990074983694372) (lf 3825655833) (lf 3825655833)) (lf 16040943819) (lf 3473785)) (node (node (lf 14295474323) (lf 1107962482066817036) (lf 14295474323) (lf 14295474323)) (node (lf 12819226783) (lf 1108016358136594470) (lf 12819226783) (lf 12819226783)) (lf 9372063017957968363702) (lf 900809546275553310)) (node (node (lf 270365) (lf 1098956382189486094) (lf 270365) (lf 270365)) (node (lf 16040714443) (lf 1098993765584830546) (lf 16040714443) (lf 16040714443)) (lf 3162371) (lf 954865386523361338)) (node (node (lf 7449468943) (lf 9224470997635414523926) (lf 7449468943) (lf 7449468943)) (lf 51133398278219) (lf 3326259) (lf 630578717978099720)))) (node (node (node (node (lf 155659) (lf 675614718144200712) (lf 155659) (lf 155659)) (node (lf 11879702673) (lf 137447141064730) (lf 11879702673) (lf 11879702673)) (lf 8389369941) (lf 3195211)) (node (node (lf 918828891648401546) (lf 9076473701182937939980) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 67623924949019) (lf 9076707901557701165092) (lf 67623924949019) (lf 67623924949019)) (lf 132507191861423) (lf 3539327)) (node (node (lf 84023517546404981246148614) (lf 1107963581577773070) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 47834058006599) (lf 1108000964973576242) (lf 47834058006599) (lf 47834058006599)) (lf 1702429936633724986) (lf 1144006675268616232)) (node (node (lf 10846928735012546469894) (lf 7305649325995941199894) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1522263958689046546) (lf 3440913) (lf 1144030864524427348))) (node (node (node (lf 2617434119) (lf 8781388844198808289288) (lf 2617434119) (lf 2617434119)) (node (lf 64325524299827) (lf 945866977925742618) (lf 64325524299827) (lf 64325524299827)) (lf 663585) (lf 3359063)) (node (node (lf 927828394321764490) (lf 8781388846397831544844) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107741) (lf 108856349179942) (lf 8389107741) (lf 8389107741)) (lf 16577880275) (lf 774708756306296856)) (node (node (lf 50029859676187) (lf 78072573640718) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663051) (lf 945864780647383110) (lf 1663051) (lf 1663051)) (lf 114852675792889672658419772) (lf 963865988708352046)) (node (node (lf 3959808045) (lf 1125982378402299926) (lf 3959808045) (lf 3959808045)) (lf 1761367) (lf 3490077) (lf 7896026202248525037592))) (node (node (node (lf 92369178460297) (lf 1071931485487251464) (lf 92369178460297) (lf 92369178460297)) (node (lf 65424633258007) (lf 1126030756914511898) (lf 65424633258007) (lf 65424633258007)) (lf 16040911047) (lf 3375473)) (node (node (lf 96766755176584) (lf 1107962482066341900) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228309023) (lf 1107996566926999590) (lf 4228309023) (lf 4228309023)) (lf 1135041812513849524) (lf 900809546141335580)) (node (node (lf 12617752716) (lf 7748542316153569624078) (lf 12617752716) (lf 12617752716)) (node (lf 1695823) (lf 9002956974950468698186) (lf 1695823) (lf 1695823)) (lf 17114816759) (lf 900819991971561526)) (node (node (lf 103915460010125) (lf 945838392368316438) (lf 103915460010125) (lf 103915460010125)) (lf 135804116066455) (lf 3522857) (lf 945846087204503585))) (node (node (node (lf 9597722763) (lf 1107960283043561480) (lf 9597722763) (lf 9597722763)) (node (lf 8120639529) (lf 90167201644580) (lf 8120639529) (lf 8120639529)) (lf 68727060930637) (lf 3244411)) (node (node (lf 14295670937) (lf 6051207674188580175886) (lf 14295670937) (lf 14295670937)) (node (lf 499769) (lf 909835981346619442) (lf 499769) (lf 499769)) (lf 9372058511608756486326) (lf 963859941058854942)) (node (node (lf 1351717) (lf 9076870019049658892302) (lf 1351717) (lf 1351717)) (node (lf 13893165199) (lf 9076870056433054236754) (lf 13893165199) (lf 13893165199)) (lf 3260675) (lf 1116994973108994106)) (node (node (lf 104465417232526) (lf 891802890870751258) (lf 104465417232526) (lf 104465417232526)) (lf 50033349713947) (lf 3391803) (lf 5534662808028219293704)))) (node (node (node (node (lf 1335443) (lf 738665108095582216) (lf 1335443) (lf 1335443)) (node (lf 16174686381) (lf 7248166938) (lf 16174686381) (lf 16174686381)) (lf 8389369885) (lf 3342667)) (node (node (lf 43432789811215) (lf 891789696731136012) (lf 43432789811215) (lf 43432789811215)) (node (lf 137451705696443) (lf 9002956954059747770404) (lf 137451705696443) (lf 137451705696443)) (lf 8855513644349823500462) (lf 774708755769425936)) (node (node (lf 118209782161559) (lf 7305649321597894688782) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468220762355195910) (lf 135247849947186) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 140204713140411) (lf 900814494413422636)) (node (node (lf 1324087980348203014) (lf 8781388851895389683734) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 981902380739747986) (lf 3277079) (lf 1135024764781297750))) (node (node (node (lf 40133315338245) (lf 74770146443272) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416622757) (lf 1126010965704917018) (lf 12416622757) (lf 12416622757)) (lf 1892515) (lf 3539291)) (node (node (lf 1187857) (lf 76969169698828) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 130849266090022) (lf 16980091067) (lf 16980091067)) (lf 68727597867061) (lf 837759151089598488)) (node (node (lf 32437673615371) (lf 891790796242960398) (lf 32437673615371) (lf 32437673615371)) (node (lf 1486237360290619402) (lf 9224317901636362715206) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 139105067245757) (lf 1135002774548742190)) (node (node (lf 163831125213194) (lf 82470620250134) (lf 163831125213194) (lf 163831125213194)) (lf 65426781003799) (lf 3473695) (lf 6862999539014284247086))) (node (node (node (lf 900812294652559497) (lf 7748524298456525225992) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802505322647) (lf 90163309232164) (lf 135802505322647) (lf 135802505322647)) (lf 16712081577) (lf 3506545)) (node (node (lf 5570224147) (lf 7748542315054057996300) (lf 5570224147) (lf 5570224147)) (node (lf 8523341855) (lf 1098993765584617510) (lf 8523341855) (lf 8523341855)) (lf 69827109511223) (lf 1134996726765027356)) (node (node (lf 10551816850933027127310) (lf 9076707889463073259534) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 43435743043599) (lf 1107996566927278154) (lf 43435743043599) (lf 43435743043599)) (lf 17114783983) (lf 963870386754863158)) (node (node (lf 103365905588364) (lf 1071939182069121046) (lf 103365905588364) (lf 103365905588364)) (lf 8120901719) (lf 3309867) (lf 135247849373729))) (node (node (node (lf 1155085) (lf 639588114645499916) (lf 1155085) (lf 1155085)) (node (lf 12416639129) (lf 1125990074983792676) (lf 12416639129) (lf 12416639129)) (lf 1957999) (lf 3375485)) (node (node (lf 116560313385106) (lf 8781325797102559870990) (lf 116560313385106) (lf 116560313385106)) (node (lf 1564857) (lf 1098987168514752562) (lf 1564857) (lf 1564857)) (lf 13872528070710259286072) (lf 1134996726899245086)) (node (node (lf 29139809902597) (lf 9224480000436622770190) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436465225) (lf 1108019656671527020) (lf 5436465225) (lf 5436465225)) (lf 3326211) (lf 963880282359513160)) (node (node (lf 1450033) (lf 1071946878649925658) (lf 1450033) (lf 1450033)) (lf 12765696388745191374874) (lf 3440961) (lf 7305550239107557474312)))) (node (node (node (node (lf 2483134469) (lf 74774038659080) (lf 2483134469) (lf 2483134469)) (node (lf 32439284441139) (lf 137447141163034) (lf 32439284441139) (lf 32439284441139)) (lf 1794207) (lf 3457359)) (node (node (lf 25840603750407) (lf 1107962482066145292) (lf 25840603750407) (lf 25840603750407)) (node (lf 4094124085) (lf 1098968476817391652) (lf 4094124085) (lf 4094124085)) (lf 13577380161132323012656) (lf 837759150552727568)) (node (node (lf 963870386419851410) (lf 8781388847497343172622) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 126458200178887) (lf 1108019656671526962) (lf 126458200178887) (lf 126458200178887)) (lf 9372081034555501134010) (lf 1080958479508570156)) (node (node (lf 10920724719606218145828) (lf 82466727837718) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1744981) (lf 3424537) (lf 1144034163059310682))) (node (node (node (lf 40133852274697) (lf 74774038757384) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443220149) (lf 1108000964973576218) (lf 16443220149) (lf 16443220149)) (lf 133056612319394) (lf 3440993)) (node (node (lf 82209907429036952849072140) (lf 1098955282677284876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 108858899480614) (lf 12684992669) (lf 12684992669)) (lf 68727329169461) (lf 981874339165716504)) (node (node (lf 50031738707979) (lf 1071934784022134798) (lf 50031738707979) (lf 50031738707979)) (node (lf 1053955576194228362) (lf 1126008766681940038) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16980541628) (lf 900818892459933748)) (node (node (lf 7315267629) (lf 891795196839772182) (lf 7315267629) (lf 7315267629)) (lf 14430134471) (lf 3162407) (lf 7896026217641687826484))) (node (node (node (lf 106507) (lf 909801898767892488) (lf 106507) (lf 106507)) (node (lf 135252682399894) (lf 90167201546276) (lf 135252682399894) (lf 135252682399894)) (lf 136355549855912) (lf 3277175)) (node (node (lf 1237139) (lf 8781596011980690964492) (lf 1237139) (lf 1237139)) (node (lf 17114325179) (lf 134148204101670) (lf 17114325179) (lf 17114325179)) (lf 1684412239320891446) (lf 783715955963707422)) (node (node (lf 12819095703) (lf 9002956941965119864846) (lf 12819095703) (lf 12819095703)) (node (lf 12322920481182758518798) (lf 9076897073632771997770) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 1056895) (lf 1135007172595253302)) (node (node (lf 3288719375) (lf 9003083047152732979222) (lf 3288719375) (lf 3288719375)) (lf 8120901705) (lf 3195187) (lf 1107994367903711265))) (node (node (node (lf 112709673787531) (lf 7748272099076415275020) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622837) (lf 8781541981979301953572) (lf 16711622837) (lf 16711622837)) (lf 69826438094895) (lf 3506557)) (node (node (lf 30238650343447) (lf 78067875921934) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515697) (lf 111057922768946) (lf 1515697) (lf 1515697)) (lf 16712114361) (lf 819747502097350696)) (node (node (lf 3020201989) (lf 909809593067192342) (lf 3020201989) (lf 3020201989)) (lf 7583965261) (lf 3514795) (lf 1144026466477916236)) (node (node (lf 3288703017) (lf 3355754522) (lf 3288703017) (lf 3288703017)) (lf 16846119115) (lf 3547567) (lf 9002650693891923230728))))) (node (node (node (node (node (lf 155653) (lf 675614714251886600) (lf 155653) (lf 155653)) (node (lf 7583703057) (lf 130849265991706) (lf 7583703057) (lf 7583703057)) (lf 8389369947) (lf 3342663)) (node (node (lf 112711552966797) (lf 675616912469835788) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341811) (lf 909817291930681380) (lf 4228341811) (lf 4228341811)) (lf 140203907735787) (lf 3441023)) (node (node (lf 30238650327047) (lf 78072573542414) (lf 30238650327047) (lf 30238650327047)) (node (lf 1736904) (lf 115455969345586) (lf 1736904) (lf 1736904)) (lf 68727731871803) (lf 981877088682983464)) (node (node (lf 98967322140834) (lf 1125982378402201622) (lf 98967322140834) (lf 98967322140834)) (lf 50033618231379) (lf 3211535) (lf 1144027565989544014))) (node (node (node (lf 1543626759) (lf 7453223270889304653832) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 1098987168514752538) (lf 1482805) (lf 1482805)) (lf 1695903) (lf 3342675)) (node (node (lf 113811198713999) (lf 7453223273088327909388) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074909) (lf 9076897052742051069988) (lf 4094074909) (lf 4094074909)) (lf 16846332147) (lf 1144003925214478352)) (node (node (lf 12416393367) (lf 891790796242862094) (lf 12416393367) (lf 12416393367)) (node (lf 13490512009) (lf 9002920943954426413126) (lf 13490512009) (lf 13490512009)) (lf 2072701) (lf 837765199141748782)) (node (node (lf 11342749833) (lf 1071939182068547606) (lf 11342749833) (lf 11342749833)) (lf 1745107) (lf 3293467) (lf 7600842268271616311320))) (node (node (node (lf 110511187435657) (lf 909801896485994504) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424767508519) (lf 137447141638170) (lf 65424767508519) (lf 65424767508519)) (lf 2023655) (lf 3285391)) (node (node (lf 79724123619464) (lf 76973062111244) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228341815) (lf 111057922768934) (lf 4228341815) (lf 4228341815)) (lf 1135043461982863572) (lf 783715955829489692)) (node (node (lf 10478164998020239958042) (lf 8781541969884674048014) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12249124504285802504204) (lf 9224480031222948347974) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 14093889002893577404478) (lf 1116991674574110772)) (node (node (lf 7315234829) (lf 9002920917566147346454) (lf 7315234829) (lf 7315234829)) (lf 16577650887) (lf 3326247) (lf 1107967980363235350))) (node (node (node (lf 221195) (lf 9002956938666584981512) (lf 221195) (lf 221195)) (node (lf 8120639543) (lf 891802890870865956) (lf 8120639543) (lf 8120639543)) (lf 16846250187) (lf 3506553)) (node (node (lf 14295670931) (lf 1125976880844734476) (lf 14295670931) (lf 14295670931)) (node (lf 17114325167) (lf 1126030756914511910) (lf 17114325167) (lf 17114325167)) (lf 9372063017957968232630) (lf 918823944785068062)) (node (node (lf 270361) (lf 1107963581578444814) (lf 270361) (lf 270361)) (node (lf 13893197967) (lf 1108000964973789266) (lf 13893197967) (lf 13893197967)) (lf 3195139) (lf 963872585778118714)) (node (node (lf 61026049777679) (lf 9224480004834669281302) (lf 61026049777679) (lf 61026049777679)) (lf 67626206978123) (lf 3391797) (lf 7748263089678137262088)))) (node (node (node (node (lf 1161938600137375748) (lf 9002686722688942260232) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16174686383) (lf 108856349179930) (lf 16174686383) (lf 16174686383)) (lf 6241820701) (lf 3244363)) (node (node (lf 918828892453707914) (lf 738667307118837772) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8254873627) (lf 9224281854147646013476) (lf 8254873627) (lf 8254873627)) (lf 140203773255855) (lf 734170311808974864)) (node (node (lf 84023517546408279781031942) (lf 1125977980355690510) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 47834057990151) (lf 1126015363751493682) (lf 47834057990151) (lf 47834057990151)) (lf 140204713140467) (lf 783720904101576748)) (node (node (lf 1324087980348211239) (lf 7453223278585886048278) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1522266157712302098) (lf 3457297) (lf 981902377450422358))) (node (node (node (lf 4764917767) (lf 9002749773083725561864) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 111057922768922) (lf 64324987412517) (lf 64324987412517)) (lf 12987084339227268874272) (lf 3424599)) (node (node (lf 927837190414786698) (lf 9002749775282748817420) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107381) (lf 111055640870950) (lf 12685107381) (lf 12685107381)) (lf 16846315731) (lf 783715955561054232)) (node (node (lf 50031738724379) (lf 1071934784022036494) (lf 50031738724379) (lf 50031738724379)) (node (lf 50033081294923) (lf 8781596043866528170054) (lf 50033081294923) (lf 50033081294923)) (lf 114852675792889672658288700) (lf 981880387217866798)) (node (node (lf 3959808011) (lf 891795194289471510) (lf 3959808011) (lf 3959808011)) (lf 65426915254343) (lf 3359007) (lf 6715425577628246376478))) (node (node (node (lf 109961364504713) (lf 1098953083654127624) (lf 109961364504713) (lf 109961364504713)) (node (lf 65425170161703) (lf 1108019656671526938) (lf 65425170161703) (lf 65425170161703)) (lf 16577781959) (lf 3441009)) (node (node (lf 1204243) (lf 1125976880844259340) (lf 1204243) (lf 1204243)) (node (lf 8523341879) (lf 1126010965704917030) (lf 8523341879) (lf 8523341879)) (lf 1135043461982617780) (lf 927831143905607708)) (node (node (lf 1302559) (lf 909805197302775822) (lf 1302559) (lf 1302559)) (node (lf 44535523139655) (lf 9076743951245441122378) (lf 44535523139655) (lf 44535523139655)) (lf 140204578889919) (lf 918834390481076278)) (node (node (lf 846773498580074636) (lf 9002956946363166375958) (lf 846773498580074636) (lf 846773498580074636)) (lf 1108003719927611542) (lf 3195179) (lf 945846090358997028))) (node (node (node (lf 13624254603) (lf 1125974681821478920) (lf 13624254603) (lf 13624254603)) (node (lf 8120639513) (lf 1071946878650040356) (lf 8120639513) (lf 8120639513)) (lf 68727060930605) (lf 3277179)) (node (node (lf 14295670941) (lf 675618011981463566) (lf 14295670941) (lf 14295670941)) (node (lf 401441) (lf 945864778902454322) (lf 401441) (lf 401441)) (lf 2039929) (lf 981874339568369694)) (node (node (lf 29140078370853) (lf 9224443971639603740686) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405532684431) (lf 9076897078030818508882) (lf 131405532684431) (lf 131405532684431)) (lf 3285391) (lf 1135009371618508858)) (node (node (lf 130854635831471) (lf 909817289648668698) (lf 130854635831471) (lf 130854635831471)) (lf 67626072694811) (lf 3350935) (lf 6051171642093026263048)))) (node (node (node (node (lf 10872832138) (lf 74769341038600) (lf 10872832138) (lf 10872832138)) (node (lf 11879653521) (lf 130849266090010) (lf 11879653521) (lf 11879653521)) (lf 1794263) (lf 3391821)) (node (node (lf 43433863553039) (lf 945832893064888332) (lf 43433863553039) (lf 43433863553039)) (node (lf 16778756283) (lf 9076743930354720194596) (lf 16778756283) (lf 16778756283)) (lf 9372022478413690945710) (lf 783715955024183312)) (node (node (lf 819742003801809042) (lf 7453223274187839537166) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1468220762757849094) (lf 137447141638194) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 139105067032763) (lf 927836092177694764)) (node (node (lf 1384489) (lf 9002749780780306956310) (lf 1384489) (lf 1384489)) (lf 1089988771796639890) (lf 3293463) (lf 1144031964036055126))) (node (node (node (lf 40133852209157) (lf 891787497707978760) (lf 40133852209157) (lf 40133852209157)) (node (lf 134702591025317) (lf 115455969345562) (lf 134702591025317) (lf 134702591025317)) (lf 1990891) (lf 3318163)) (node (node (lf 9346855575561) (lf 891789696731234316) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 134148203626534) (lf 12685058221) (lf 12685058221)) (lf 66528305913909) (lf 900809545872900120)) (node (node (lf 50029859659787) (lf 909805195020877838) (lf 50029859659787) (lf 50029859659787)) (node (lf 113813212455051) (lf 1071965570348187718) (lf 113813212455051) (lf 113813212455051)) (lf 16980590836) (lf 1144009973803499566)) (node (node (lf 163831125229578) (lf 1071939182068645910) (lf 163831125229578) (lf 163831125229578)) (lf 65426780905495) (lf 3490079) (lf 9297996778346138517550))) (node (node (node (lf 1138699) (lf 891787500258377736) (lf 1138699) (lf 1138699)) (node (lf 104465954168982) (lf 891802890870767652) (lf 104465954168982) (lf 104465954168982)) (lf 16174882985) (lf 3539313)) (node (node (lf 3422773267) (lf 909804097791148044) (lf 3422773267) (lf 3422773267)) (node (lf 12819325111) (lf 1108000964973576230) (lf 12819325111) (lf 12819325111)) (lf 66528440148023) (lf 1144003926019784732)) (node (node (lf 10551816850933027094542) (lf 9224281842053018107918) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 61028197556239) (lf 1126010965705195594) (lf 61028197556239) (lf 61028197556239)) (lf 140204310388927) (lf 981884785264377910)) (node (node (lf 103365704188044) (lf 1098960780235997206) (lf 103365704188044) (lf 103365704188044)) (lf 5973401625) (lf 3326251) (lf 135247849472033))) (node (node (node (lf 24740152582155) (lf 6051171644292049518604) (lf 24740152582155) (lf 24740152582155)) (node (lf 16711622839) (lf 7453376408669798318116) (lf 16711622839) (lf 16711622839)) (lf 69826572574799) (lf 3391869)) (node (node (lf 116560313417874) (lf 9076473702282449567758) (lf 116560313417874) (lf 116560313417874)) (node (lf 1564849) (lf 1107994367903711282) (lf 1564849) (lf 1564849)) (lf 13872528070710125068344) (lf 1144003926154002462)) (node (node (lf 3557105701) (lf 738672804676976662) (lf 3557105701) (lf 3557105701)) (node (lf 7583965263) (lf 1126034055449444460) (lf 7583965263) (lf 7583965263)) (lf 3350935) (lf 981894680869027912)) (node (node (lf 3288719405) (lf 1098968476816801818) (lf 3288719405) (lf 3288719405)) (lf 12765696388745191309338) (lf 3473729) (lf 7453124191697502322696)))) (node (node (node (node (lf 1006706695) (lf 1125974681820807176) (lf 1006706695) (lf 1006706695)) (node (lf 1378133375436881971) (lf 909835981346619418) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1761487) (lf 3195219)) (node (node (lf 43433863667727) (lf 1125976880844062732) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 1107975676206350372) (lf 4094124077) (lf 4094124077)) (lf 13577380161132188794928) (lf 900809545336029200)) (node (node (lf 10330573028833030774806) (lf 9002749776382260445198) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1646665) (lf 1126034055449444402) (lf 1646665) (lf 1646665)) (lf 9372081034555501002938) (lf 1116987276527599660)) (node (node (lf 10920724719606218145800) (lf 891795194289373206) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12544308438262711230546) (lf 3473689) (lf 1144046257687216240))) (node (node (node (lf 40134926016521) (lf 1071931485487153160) (lf 40134926016521) (lf 40134926016521)) (node (lf 16443154597) (lf 1126015363751493658) (lf 16443154597) (lf 16443154597)) (lf 958573) (lf 3490145)) (node (node (lf 82209907429036952849072136) (lf 1107962482066243596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 1071965570347876390) (lf 16980091053) (lf 16980091053)) (lf 7852433461) (lf 1080953530968047640)) (node (node (lf 85232590957988797898440714) (lf 1098956382189010958) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1053962173263995018) (lf 9003083073541012045894) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 2089087) (lf 927840490224205876)) (node (node (lf 4094009381) (lf 9002902903167637831702) (lf 4094009381) (lf 4094009381)) (lf 16577650899) (lf 3211559) (lf 7896044233139708969014))) (node (node (node (lf 5033271307) (lf 9002920909869565952008) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 1071946878649942052) (lf 1515577) (lf 1515577)) (lf 131956832010408) (lf 3408249)) (node (node (lf 1728659) (lf 9002956940865608237068) (lf 1728659) (lf 1728659)) (node (lf 12819292335) (lf 135247849947174) (lf 12819292335) (lf 12819292335)) (lf 1684415537855774774) (lf 810737553727979550)) (node (node (lf 12819095695) (lf 9076743918260092289038) (lf 12819095695) (lf 12819095695)) (node (lf 13893198023) (lf 9224471026222716846154) (lf 13893198023) (lf 13893198023)) (lf 1056893) (lf 1144014371850010678)) (node (node (lf 4228243495) (lf 9076870023447705403414) (lf 4228243495) (lf 4228243495)) (lf 5973286937) (lf 3227955) (lf 1107994368642302022))) (node (node (node (lf 112710479093899) (lf 639588120148426764) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416524441) (lf 9002902910864219226148) (lf 12416524441) (lf 12416524441)) (lf 1648386740367253550) (lf 3539325)) (node (node (lf 47830836387863) (lf 78068681228302) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222612656) (lf 1071967769371164722) (lf 104466222612656) (lf 104466222612656)) (lf 136905708437688) (lf 837761900606865448)) (node (node (lf 3557072901) (lf 945838390623027222) (lf 3557072901) (lf 3557072901)) (lf 7583965257) (lf 3547567) (lf 963883580894396494)) (node (node (lf 3288702993) (lf 108856349081626) (lf 3288702993) (lf 3288702993)) (lf 138003407855819) (lf 3211591) (lf 9076437670186895654920))))) (node (node (node (node (node (lf 90119) (lf 7305586267904576503816) (lf 90119) (lf 90119)) (node (lf 11879702701) (lf 134148203528218) (lf 11879702701) (lf 11879702701)) (lf 6241869853) (lf 3424585)) (node (node (lf 774704907479523466) (lf 675616917167456268) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959840795) (lf 8781559996377811468324) (lf 3959840795) (lf 3959840795)) (lf 140203907735759) (lf 3473791)) (node (node (lf 47832447049751) (lf 1071934784021938190) (lf 47832447049751) (lf 47832447049751)) (node (lf 1736908) (lf 1071972167417741362) (lf 1736908) (lf 1736908)) (lf 69827243499579) (lf 1080956280485314600)) (node (node (lf 98967590576290) (lf 738672804811276310) (lf 98967590576290) (lf 98967590576290)) (lf 1522266157846528083) (lf 3244303) (lf 963886879429279828))) (node (node (node (lf 2617368583) (lf 7748371176069194350600) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579237) (lf 1107994367903711258) (lf 31339638579237) (lf 31339638579237)) (lf 2089119) (lf 3375445)) (node (node (lf 113811198828687) (lf 7748371178268217606156) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107765) (lf 9224471005331995918372) (lf 8389107765) (lf 8389107765)) (lf 16443662547) (lf 734173610880778264)) (node (node (lf 101165338640520) (lf 909805195020779534) (lf 101165338640520) (lf 101165338640520)) (node (lf 13490512009) (lf 9076707920249398837318) (lf 13490512009) (lf 13490512009)) (lf 68727732084845) (lf 900815593925050414)) (node (node (lf 12416524425) (lf 1098960780235423766) (lf 12416524425) (lf 12416524425)) (lf 16443416787) (lf 3375389) (lf 6715425574329711493144))) (node (node (node (lf 110512261177481) (lf 945830694041829384) (lf 110512261177481) (lf 110512261177481)) (node (lf 30239992635415) (lf 1099009158747635738) (lf 30239992635415) (lf 30239992635415)) (lf 1892551) (lf 3309935)) (node (node (lf 96766755192972) (lf 1071933684510507020) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341791) (lf 1071967769371164710) (lf 4228341791) (lf 4228341791)) (lf 1135043461982863540) (lf 819744752848519196)) (node (node (lf 85837127663781805736280076) (lf 9002902898769591320590) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758980237) (lf 945866979670638666) (lf 13758980237) (lf 13758980237)) (lf 14093889002893308969022) (lf 1144013272338382900)) (node (node (lf 90673421238059478307602444) (lf 9076707893861119770646) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14430036119) (lf 3424553) (lf 891802890870751265))) (node (node (node (lf 5033385995) (lf 9076743914961557405704) (lf 5033385995) (lf 5033385995)) (node (lf 3825639465) (lf 909817289648783396) (lf 3825639465) (lf 3825639465)) (lf 7584194637) (lf 3187075)) (node (node (lf 12147990681) (lf 9003083041655174840332) (lf 12147990681) (lf 12147990681)) (node (lf 516145) (lf 1108019656671526950) (lf 516145) (lf 516145)) (lf 9150697582724241866934) (lf 927831144039825438)) (node (node (lf 270353) (lf 1125977980356362254) (lf 270353) (lf 270353)) (node (lf 131405532717199) (lf 1126015363751706706) (lf 131405532717199) (lf 131405532717199)) (lf 3219847) (lf 981886984287633466)) (node (node (lf 131403519221903) (lf 90162503909402) (lf 131403519221903) (lf 131403519221903)) (lf 51133398212635) (lf 3424565) (lf 630578721870413832)))) (node (node (node (node (lf 1204363) (lf 9076473698983914684424) (lf 1204363) (lf 1204363)) (node (lf 11879686313) (lf 111055640870938) (lf 11879686313) (lf 11879686313)) (lf 8389369933) (lf 3260747)) (node (node (lf 1171471) (lf 76968364294156) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 945846088949710884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9372026984762366017742) (lf 734173610343907344)) (node (node (lf 100615985504407) (lf 738668406764765198) (lf 100615985504407) (lf 100615985504407)) (node (lf 1468220762757857351) (lf 130849266565170) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 140204713140459) (lf 819749701120606252)) (node (node (lf 1324083581899038726) (lf 7748371183765775745046) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 1522266157846519826) (lf 3490065) (lf 1080981569252753494))) (node (node (node (lf 4765048839) (lf 9076536749378697986056) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950966136882) (lf 1098989367538040858) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1925351) (lf 3359067)) (node (node (lf 927837191354318991) (lf 9076536751577721241612) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 115454224252966) (lf 12685107373) (lf 12685107373)) (lf 2007157) (lf 810737553325326360)) (node (node (lf 32437673615379) (lf 1098956382188912654) (lf 32437673615379) (lf 32437673615379)) (node (lf 1486230763086635018) (lf 9002956972751445442630) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 114852675792889672121417788) (lf 1080959579020197934)) (node (node (lf 163831125229612) (lf 909809593067388950) (lf 163831125229612) (lf 163831125229612)) (lf 65426781003847) (lf 3408159) (lf 7896017198347805163550))) (node (node (node (lf 109962438246537) (lf 1107960283043086344) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633159703) (lf 1126034055449444378) (lf 65424633159703) (lf 65424633159703)) (lf 15503794345) (lf 3457393)) (node (node (lf 1812127763) (lf 891789699281633292) (lf 1812127763) (lf 1812127763)) (node (lf 4228243487) (lf 115455969345574) (lf 4228243487) (lf 4228243487)) (lf 2023543) (lf 963859940924637212)) (node (node (lf 17044242358287) (lf 8781559984283183562766) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535523139599) (lf 1071967769371443274) (lf 44535523139599) (lf 44535523139599)) (lf 17114816751) (lf 927841589735833654)) (node (node (lf 103365905588388) (lf 9076743922658138800150) (lf 103365905588388) (lf 103365905588388)) (lf 5973401685) (lf 3244331) (lf 1107975676205760545))) (node (node (node (lf 13624270987) (lf 9003083039456151584776) (lf 13624270987) (lf 13624270987)) (node (lf 12416639157) (lf 1098968476816916516) (lf 12416639157) (lf 12416639157)) (lf 7315497005) (lf 3309947)) (node (node (lf 98966516727954) (lf 675618012786769934) (lf 98966516727954) (lf 98966516727954)) (node (lf 96718788214909369626001440) (lf 108858899480626) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13872528070710259515448) (lf 1080953531370700830)) (node (node (lf 24741763391493) (lf 9076897040647423164430) (lf 24741763391493) (lf 24741763391493)) (node (lf 16040714383) (lf 9224471030620763357266) (lf 16040714383) (lf 16040714383)) (lf 3293443) (lf 1144016570873266234)) (node (node (lf 130853696299150) (lf 945846087204503578) (lf 130853696299150) (lf 130853696299150)) (lf 67626072629275) (lf 3375425) (lf 639585916427550728)))) (node (node (node (node (lf 872488965) (lf 74770146344968) (lf 872488965) (lf 872488965)) (node (lf 16174686377) (lf 134148203626522) (lf 16174686377) (lf 16174686377)) (lf 1794255) (lf 3490125)) (node (node (lf 43432789794827) (lf 76973061914636) (lf 43432789794827) (lf 43432789794827)) (node (lf 16778772667) (lf 9224317882944665042980) (lf 16778772667) (lf 16778772667)) (lf 1974385) (lf 810737552788455440)) (node (node (lf 963857191877664914) (lf 7748371179367729233934) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 126457663258823) (lf 1099009158747635762) (lf 126457663258823) (lf 126457663258823)) (lf 140204578660539) (lf 963864889196724268)) (node (node (lf 26940786663461) (lf 9076536757075279380502) (lf 26940786663461) (lf 26940786663461)) (lf 1089990970819895442) (lf 3326231) (lf 1117012565295038554))) (node (node (node (lf 40134925950981) (lf 909801896485896200) (lf 40134925950981) (lf 40134925950981)) (node (lf 12685058213) (lf 1071972167417741338) (lf 12685058213) (lf 12685058213)) (lf 1925283) (lf 3375457)) (node (node (lf 44531361898505) (lf 76973062012940) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058205) (lf 135247849472038) (lf 12685058205) (lf 12685058205)) (lf 8389566549) (lf 927831143637172248)) (node (node (lf 50031738740763) (lf 945833992576712718) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410282221707) (lf 1098987168515063878) (lf 120410282221707) (lf 120410282221707)) (lf 139105000128700) (lf 819754099167117364)) (node (node (lf 1417261) (lf 1098960780235522070) (lf 1417261) (lf 1417261)) (lf 12618104419557713788950) (lf 3522847) (lf 8855364992568851546158))) (node (node (node (lf 1006739467) (lf 9002902895471056437256) (lf 1006739467) (lf 1006739467)) (node (lf 135252682408119) (lf 909817289648685092) (lf 135252682408119) (lf 135252682408119)) (lf 16711753897) (lf 3211639)) (node (node (lf 5570256915) (lf 9002920912068589207564) (lf 5570256915) (lf 5570256915)) (node (lf 12819325103) (lf 1126015363751493670) (lf 12819325103) (lf 12819325103)) (lf 69826975031351) (lf 756694358199435294)) (node (node (lf 105014031999119) (lf 945833994321805326) (lf 105014031999119) (lf 105014031999119)) (node (lf 61028197523471) (lf 9003083075740035301450) (lf 61028197523471) (lf 61028197523471)) (lf 17114783935) (lf 1080963977066709046)) (node (node (lf 1433647) (lf 1107967979624955926) (lf 1433647) (lf 1433647)) (lf 5973385289) (lf 3506477) (lf 1098987168514752545))) (node (node (node (lf 42334217805837) (lf 639588115450806284) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 7748524313849688014884) (lf 12416622761) (lf 12416622761)) (lf 69826572574767) (lf 3416479)) (node (node (lf 116560313417880) (lf 9224047654872394416142) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548473) (lf 1126008766681628722) (lf 1548473) (lf 1548473)) (lf 16712130805) (lf 783718705078321192)) (node (node (lf 2751766533) (lf 82465922433046) (lf 2751766533) (lf 2751766533)) (node (lf 5436465169) (lf 9224480053213180903534) (lf 5436465169) (lf 5436465169)) (lf 3449251) (lf 1135017068199903304)) (node (node (lf 3288719401) (lf 1107975676205760538) (lf 3288719401) (lf 3288719401)) (lf 14698569931) (lf 3506497) (lf 7748272096877392019464)))) (node (node (node (node (lf 1543577607) (lf 738665108229881864) (lf 1543577607) (lf 1543577607)) (node (lf 1378131176279400466) (lf 945864778902454298) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 2089175) (lf 3227987)) (node (node (lf 81605370723237347941498886) (lf 738667307253137420) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094124061) (lf 1125990074984267812) (lf 4094124061) (lf 4094124061)) (lf 16175194289) (lf 927831143100301328)) (node (node (lf 84628054252200188107210760) (lf 9076536752677232869390) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12101460473106039095304) (lf 1126035154961088562) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 9372081034554964132026) (lf 1144008874291871788)) (node (node (lf 10920724719606218129416) (lf 909809593067290646) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1531287650886656082) (lf 3490073) (lf 1144050655733727352))) (node (node (node (lf 40134926082057) (lf 1098953083654029320) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098981675520925860) (lf 130849266565146) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 892965) (lf 3514795)) (node (node (lf 82209907429036952849055752) (lf 891789696731332620) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 1098987168514752550) (lf 16980091037) (lf 16980091037)) (lf 139104933028053) (lf 1134996726496591896)) (node (node (lf 85232590957989897410068490) (lf 1107963581577969678) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1053962173398212746) (lf 9076870049835984470086) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 69827243729007) (lf 963869287243235380)) (node (node (lf 3020201997) (lf 9076689879462610255894) (lf 3020201997) (lf 3020201997)) (lf 14430134423) (lf 3227943) (lf 738668412871671822))) (node (node (node (lf 1812062219) (lf 9076707886164538376200) (lf 1812062219) (lf 1812062219)) (node (lf 3825655861) (lf 1098968476816818212) (lf 3825655861) (lf 3825655861)) (lf 136354878521512) (lf 3424633)) (node (node (lf 14161207443) (lf 9076743917160580661260) (lf 14161207443) (lf 14161207443)) (node (lf 12819292319) (lf 137447141638182) (lf 12819292319) (lf 12819292319)) (lf 140204444672183) (lf 819744752982736926)) (node (node (lf 104464276177038) (lf 9224317870850037137422) (lf 104464276177038) (lf 104464276177038)) (node (lf 131405532717255) (lf 9224480033421971603530) (lf 131405532717255) (lf 131405532717255)) (lf 1056889) (lf 900822190994817082)) (node (node (lf 3154436111) (lf 9224443976037650251798) (lf 3154436111) (lf 3154436111)) (lf 8120901657) (lf 3277107) (lf 630578716367486984))) (node (node (node (lf 95118293082253) (lf 9002650696090946486284) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622825) (lf 9076689887159191650340) (lf 16711622825) (lf 16711622825)) (lf 1648379043718479918) (lf 3359103)) (node (node (lf 47832447000599) (lf 891790796242763790) (lf 47832447000599) (lf 47832447000599)) (node (lf 14295867593) (lf 1098989367538040882) (lf 14295867593) (lf 14295867593)) (lf 2056315) (lf 900812295390167080)) (node (node (lf 10773132750418941878276) (lf 82470620053526) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 5436416017) (lf 3178761) (lf 981897979403911246)) (node (node (lf 7583703085) (lf 111055640772634) (lf 7583703085) (lf 7583703085)) (lf 137453652033738) (lf 3227975) (lf 675614712641273864))))))
set_option maxRecDepth 524288 in
private def p26149 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181a2f4c6610bd118be33b86308c2b19dc30a45eb8cee17aa2fbc6810c5d168e32285a2885b18ec21645638c6e10b2177c5f705dd00362b1800c8ae715cc00645658aca00320a8c16102a1054e0b08152817b059c05e415582c20552298c2a70a6102ee0b380ba830705a40c1418782d2061a314c2bb0c51171e33085c68cd3088c2ef81b28caf10fc5a345ef8bde0bba311c0d9071e187431186690c6a195c2f084dd09b6087c2a28269185117e617785fb0bf1305611181b50bbf30542ef4cb7889632da333c66713d532de1b6831a996b2e8c1c68bd786822f5a5cbc0c10151001e1d783e9172e001c0048bd586662f16605838e972f0ebc1f48b9700162f525cbc3af07d22e5a0f8c0d9178907be0f782f503e131f60178c7c996703641c5466f80522e5a308c50b0cde18422b5c56b001932c65c585da995f0fb41c64cad87da0e3a655c24107561962602cc050325162631a858899530ed418a4ca787da2dea2b4c5690019196e322865a8cdb19143364ca5862a328e5c585cc99430d4c32c4beb805e2fac5bc4c9f97520cca648c1930adf00342b785c28cb300bc64846438a7e19643218482993b06fc0d94b8f80d22e3a64dc50b17ee0e3a338c6350c460e3a2eac5d50a1617b43384c99862a17f600685fd0cd21592616c6691859325e02380aa992b10cc00a4c938a7e120a320c6690c8132465ee8192981b0eac18a4bf580d230325d3c343038a2fd40d94587814200345d38586991f08440634c8d88fe0cbc5ce864699172e0c0d74c8984320322643c2bf0a71126e2b0849a990b09ec26084fc990708440e94c5d855614ba2c6c42d0b1a055218fc3d7063d16de0a883f318ba16da640c3d501fa0472298c55d081612ec2984c7f894e03741d3839698fb17140c84c7b8ca6163e31f858e817708141c080ba98f30ea463bc329060931d61d4830498e7128c222843a8b5718fc2d54c71894610ea637c447087515f62be85b698db0a340d94c6b86460c120a4c163029131a6134816307be04722e4c6510b91166e330859a8be717cc1774c6786da112c632c323062d30fe61f82ee98c7110c22d4c6182ca048405f858b8b3619842c545a982c604ac2d481468ccb19942cfc63f0b3d317e03780148b1b16b431b45798af2163262ec57d0c65192e32585ad8d0216b262dc4dd0bb63166334865698af0e2c5da821e8bcf179c1174c558b822eb410f4c538246036c08c4c51834a0612623c3e9188d06160b48184989f03b4262465d87520c1a2f2c4b3054e08bc27a85e50cee1972626c3290605193e2bc864e8b9715f42e54c4b80da0052072c0e5002919d633b8674889f113c21d45e78bce198433c4c4980c60cba623c289176f03645db4c45871e188600686210c8a15aa5edc449091d199e225831a8b77173c30f457f808216ec333857e8b8b17145ed831298870f0418d4c4187d20e3261fc5770be5175e21685d7074130f621685470cfe18da61dc2dd187518e617786390be530ee10481ea98730b7412a4c3785f630d617981ea9867129421d4c31840e074a617c2ad052130b62fe83128be317c41774c2998520bba274c16903511396272843109d1197e25484e08c7b0a24111463989e615de2bb865e8b5310b42d486770c7118a6042814a8baf18e42bdc6770c5111c62bd863d0859103e154840f08e2071c1a285d70c2f18fc30b4c2b84be135c1778547185317bc33fc6810cfd16463348590984f2a5c1f58a8c984b19dc2f245a1827e187c32c85a0984719842f34c21895210ea60fc2f105ea073a60ecafb087a2bfa60dc2d5052130665538c17887a2a7a5e5cbcb0b21305632285d098272a24608c43d1509303e1a0832e981b0cbc5cf81b29817183430f466f8c6a19ba604c0a1180617fa603cbcd071d2ff61558bfc980b02842df8c038cb2161a600c4490875159e2fe85670c160cba5ffc4430a9213aa2a3c55b0a8d2ff62ae841305de05242f88bfb8cee16a22fac56109360bbc32786510be92fe61d283968adb0014001813f0b4615b4307833297ef187c335c6590cd518ae340862a8c33192c340861897eb2e7c5d14bf383622fc65d285cc97df08f40c34bed8b82164e3228592979f0fb45e74beb97b20c42301c6350c052fa61998be7973e06d25f2c06103be06d25f1c605036a15d62ba85d497c3174c2b8c00d0adf15c42b74b8f86662e7c5c74b95972a0c425efc5750b892f762e2831517b715d430245858cd216122dec5bd03252f6630186350b852f5e1cd830697ab0e3c5e9cbcd06292f46221843a979f0ebc18a8b7b179b17f45e5c6690c39183632c860c979309241114bc7868e0c1a5e2c249075e2eda5e1c221176a0e325e0c6350c452efe3228620977b00bc0c84bbb83c206c25dcc0db00292ede1c78223176b188c31a85e09767009c0f281928b7b16f42b385db04452ebe06e8bae976308b411045838cce160a5d7c3a501e92eb632285de97570cc45d4c00d0c1a2e9e32c8568974b2e040c74ba380d20cc25d0cb9d06652e7e2e98b9d8c6a18425cdc06706652e661a88b9786660c545cacb8b0c152e4e1438222972301ac00a4b8f80ca06d25c6c5d303692e2e33485fc8b9f19642e74b89805e2e125c3c1e116fa2e160c98b838b9a2e0633485bc96ff0d4418a4b7d80ca07840da4b7b81ae0e3a5bcc02f0325) (q (ReplayFast.packedGroup 6 0xc741248d3914dd0eb600984ad072a0e8c5378d4f13e9096e23084ad1a8629f20ddcd4519ee10fc180806909fe2a4453b8461088629a41248d5504b617fc30086050b9e196c5ef8b7903ae077c48b83ad065e0cc41a581bb19950eb61b78d1084b70c0421f8d4514d2096c6a985d084b70c0421f8cf714ee01a46a2802f1522110c2308d5518560d2c534824909fe344419881bb199a176c6a842598ea6070e12d82f304b106ee1a68249005e1f2c3e68069075a27bc1438d4f07ce06cc0da85db08e206ec0e181dd1702316434482ef0322151413584d89a23110c230846f0362075c6884c2b98560c426aaca690c1e354e5d68d5193de353e06a82871791353621e8994999b00bc5c08ccd16f1352e18e8cff075635261fc8d2a9a8f0aec0e74ccd83ae33326a2c43f14ba0c0452c8461095a10f452f8d438746110c21d80131a830fe41cb4d3f8506148a67bc43f19ed34e61d1830499ef34e421e844719ee2a8469ec3a318d534ee21e8a929a730c0467c8a909a6f09244024d3588ba116413f84fc9a67073c36c4d31863a0c0a697c0130875341e1a58d069a5b0e8c1834d2b895a0e62661ccc3071d34a60e288a09a4f0d442b38b7e9a4b03644f44d2386663486605838c9a3f10f448e4d1d86260c741824d1780460c4a689c4611865337621e8a7c998f0fac6634cbf8b12174a646c4fd08b5188e310838a88fb01a465f446980560432180c62300d2345c21f8d1d060211f466e8cc508d2174c5ce8d13065d11a666281e100d206c42348c8d1a270d444f54d03849e00ac0c94cdd83c201a41a0846f08ce06c42e685d30c822f0466e847e88fb0c0403483af1a2611f42e98b9d1a060cc223ec1e1075e344c03481b108d2340c5d1860b0c1e11f45df800900420e34411839b18ed344e1d78341060e10f41d48a7c860307840348d1306020e1c65fc32f191a184c2348c658aea06c21c3c323088e32fa196c30507522472180c069068211bc23381b10b9a174c3208bc108fe0cb41c3839b06460c0228fc44718c9147628f84350a3911f65c086410326135c23e4d1d887e347453d843d075e2a8468a8cc513e5347621f843d1542346e1918c749a33078c0d84d178c4601a421f8a5d1a1629541a883af087a297c68a832f0c16183c5c58bbf062a33ec0048ce5071534561a0865c9a17111c6854d13875633c62238cf09a03008c401430f86a20c3a679c591021930e61248c148ccf16d4177462399e630e467c8667087e11cc27f8623087a11bc6808d0d198a27a2686c06901b2092460a8b79050a170c6598bc119a70c746694d01805e118422181d7035634046868b8b062a0d2c688c54f0929343630e863f13d1340601780d90492088c66685da8c47070c0dd847300d213fc53280d90492188c6808c148c4709243e387c903ba188c681c3eb13d530e66798cf90cce10fc21e84610886340c2e685d317162e0462c8bc10c7e30e40178315069634440eb8d0d16f1344624a853d09ba343612489e8987317445d685d31782173462c8a6514fa03641248c389a0701a40d981b103ae07746818d0d1a1f0fac31f861d0c3e2e2c3068cff17fa2e8a686c9e9005e110c230847309fe03641248cb3063a0c141cd838b0c3a33365c58c59199a0c52659c24901b233fc63e8601175a2efc32d821f1966137426d82670a8a0f6427ac4f50aee1a12685c32319e2342620e83169a0f1a041974cd399a60c12682c1df004e064a681cd0114c9199e22183ab19e20ebc21f806914ca03641248d0308de34045e485e1173a0cbc5d1834b07d6199a681c6691a030a1c4f54b85970a06c267fc02f062533ee18e83290626008c40f4cf399f233cc21f8a5519f633f621e8c7514bd33ee18e8329103e008c1898601177e18fc4f34cf9888633de1918369062d33d621e8a5e99e70ebc679843f14a933ce1d5844319e30c8c18c4cef82460142676c1cf0e3d33ae12b8273022d33a61c58ce7863a33961cd830499c7173c0d84ce183be06c266fc0c1009d3376196830707360e1a66dc2b90a7532d65e08b9d07d6035c65a4cd9832a060a66bc303060e0c741cd8313179a32ca66ac5710bc2087a669c39b196533460168312999f0ebc1d9898a999b0d2c665c4dd0a7a1252664c3eb062e0c641a583ab198f0ccc605863e998b0fac31f8cc398162e8a660c2bd0a7532fe1a583168ca303640348650997b0a1c3344cbb850e32e611081b3195308940db818699030abc0e94c5d824603c261cc4a504460a0c31d4c2d99620c4a615c32f17fb0c74340c341060519de61685648cc306dc5f7465187d60a1c19982230c8b178c309463f87d62dea31dc4dd071e14f41f085228c6f0b3461545b782c216da2f2c55d0bc916a620385a88c6b09c461c4631805a32a21bcc16317f90c7e1bc831e8bf7059464045ed8aba317227ac55f09e913ce2af84f289df157c277414782c6051a0a2c1630289050e0b181428a87156c2a145458ab615122a0c55b0a8102e60b380b889e3157c278452b8aba14aa05fc167017d12762b0849c82430594090411d82ca047208fc165023d14b62ae852c8a531574294452f8aba14ba24cc561093117662fd85d88b6b18fc2da45738bda15ca2f1c5ed0bc5165e2f685968b4b18d42d245958c6a16522c0c6350b01186e328861a8c5b198431646078cc2) (ReplayFast.packedGroup 6 0x6ba6c1cd53093536061a38c4c9aff0d8419f4d7d838a35426bdc2d30a8935e633f85449aef03040264d758b5605126b9c1d7182935c613683df09e6198e24d864f0cc535be123802b0b7935b633585089ad70a340da4d698482138a5fcc0dd17f12e3e1f7828d171d359e0a681d70161359629f8c9a997f32fc0504d6380da0d1c19d4d61863a31261a98029172a3122664c0671991357e60d851c9abb092432c4be780d22f9c6ab4be980d22fa25e1c0d9178531960348c65065d17562ea81b49ab719b42e84d598e6a11d439745e584d217925d0cba10ba5355e034832e9aab016c3344d538c9e1a1a6a8c05b036135161448668818b031c062821500a1350e0a582b701e5350615d81d29a7f17f41884c39863a1172615c0d5187120e616e880784e6095a27ac20b01951366010802b100d11be1a8832e83bb07740dd818d1a1635042378aaf03c2119c1a88aec88df01a427a828701aa34fc0d2846f03c230e2237c069157220e41a88023065e30ac23784d90bfd35065008d17143d34fe14380d51a85345e0f08c0f86a2119a0c6c1bb03ba10f40c68d0b1a2e06540d28c0f03c2119c1a88a0d108632d40108d40981f07740348c0e9a2f01a40c181b7181e078423381b106a2174c65a8a0c981f2aac1d78351198e27ea0c6c0691a1632ec69f8195034a063468b881513fa17fc01183af06a218346078cd69a7f01a406c8cbb030a34fc11e8a069a87060c0c281b7044a11c261cc287187135062e1818e831b07840c64d3f83c2350a69ec3551a5b078c2334d1793fa20541d7802316fd33e606c8d4499b319d42f84ccd97c206ca0eeccf9199a07740dd843d095a336458b4cf9887a33340ee84ad037601a46858cf909ea345c19883e118fe2cf469689db01be2fe2696c02d1a7e2b8268bc3411a1b0e941834cf9887a291c2568cd98746334e182823d030a115c2644ccd83ba12b40dd8169196711845e843db84960344111424d849e23ba119c1b719b107760dd81dd04660934568816900d210f45b48661032a06941ed88628cc308f40c2424d8466093422181bb08c205a40348c3319f232cc0178d408897112c18b424d88c208cc66981ba84670774119824c87b700840c785bf0b9e1982126cd0d037601a46858ccd1a2e06540c6818f0b7e17042e7865b036a2bc41d783db049a0b2426e4d17837634340348d0b199a060c0db81b10b9a2e040c9824d04920f6c5784ccd805e3332330c661036134366858d17157908ce0ee82331a5a110c0dd83af08c205a427f8d0f186610f46868a1697df05a45f74d2d888606ec2308169186610f469e423383ba34b41194d4b97c206c2696c443037611840b48069186633e421e8af301b209240c681951a593516124821e831b0364124818d0b7e17042e78bad036232a410f4d43849234b2119c1bb19f208ca696c185030608940db821f0bbe06c2119c23313f907760ee8d0b1a5a06ec5688b2d160e00bc0348d3f146d34b66598d2d005e110c23081bb02d201a46198d41887a2c2451c8d3f8492353c06a82870bb619a45c081b719b20642696c1bb08c2334e2218169186610f45694cb3888611840dd816918661f3621e8b2e83bb342c3e68ccd1a2e07741ed4c598cb617021edc3af09fe10f41ed8d0f14290f6e669861d170231641d7824907b632ca68bc3af140a18fc662861d06821a045c58c4d063a345c41e4ccd8376288c65d8af08f9b06ec21e8d2d075e110c230816909fe30cc69e81dd005e333450b863f198a18741a08b8b0f9a0c0a666c3af0492334c666861c99a70ebc6698cb29a7b2ad465d8a069a5b10f422184611a1606ec0b48c3315e632ec51244db8052136a688c02b032111a606983b3049e11a267dc3af19fd30a6614854499970e6c1c6423399762aaa0d1c1a30466061211ac1a3046a061265dc0d900d232d42e985e1197513d630985750c1e2eb4180c0d5197506ee21e84f5060210fc0dd806919f6119c1a88a7d0746332c06680df13d6262c6888a6498cb31943094cfb860203740dd843f060213d40f08d2d087a12b40348a5514be0d441d1832f072a182c1d58b8b19f60c12696c43d068234b452f4d11850e092c60a44f5887a0c0421f81bb09ea344269cc2871829344669e8a5e860310fc0dd83011a2229dc1a8846703c22962324cd15065e182c5c5831108fb0c7463a446780d211f4233846f08fe06c42ba86489a2310fc1808a59037613d603481e109ea06c4237838708f913d603485d3173a111c27a4d07975a15aa67bc0cf0ae5332e2568d408f9b0c7418947cb8a461464159853a89eb0c8c683831689b70d4c61544d98b9e06ca238c1b304b7177c11041bb80d210fc67b8d45087a06ec256825b14f62a841d184d907c227cc238833106820c1a238c4710c1d13661d6860113e611c62388a6c84b7110c12d4471975a353a1edc02f16f206440ee84dd09b60f6c2a2826b09e90eb61c883ab060a0c7467f425b895a118421d8013087a096c1248a6f0746350212dc43d08c2096c23884ad087601a426c85ff0c0218142e78bad0cb62f7c1d68b790756075c26e853d092a0d2c197833308de0f8469f81b289b312b4230843b002601a43e5833107c213623e5c4ad08c210ec00983411a960c0a26cc4ad17f111c625684610876182c3078b8b175a0eb41d58cff199a))) (q (q (ReplayFast.packedGroup 6 0x30e22cac3b30b293b0613882568b2b16545e08469026a0e3a75fc3b3049615ac6ef8593175a043409b83da9d7b078c6b5447f892e11fa75dc02700be2ece2b78bb29d730d7418d4eb784922eca758ceb10ba53ad6033805f12953ace22088649a430fac6908e209d632f046574dc58056091c6e24e75889a39d2757c1e3036939c60158247051239c2756c3e905122fa2315c62b07713aae03483329d53009c14480611c0137661f480631bb12b361f58acc9d4f03044074ce383c2338a6b5c0651ad53a961258e7a9d47091c1258ad48ce30f843384cbd8382019465e4e4980c23922750c42309c13a7e06d89869d3b036c4dc4e9b81b626d274cc465067d3a162e98e849d2f29842518a5e9d1b128c7464e958a8e3a4e0aa8e918afa1a2a747c46518413a3627b84c897e708f45f98bee9d1732bc73ec61f1cfa18925f9c185036e06545f94e8983c206c4119818e9d0f13dc2704e858bc20c02741c3ef06613a061448a0a9cff093c0c84e7d8b9e178c1804e7b9306091c50445258a4a08942654b8780562e1a6afc54d1abe138a5c3c287048e2e1a648c02b048e3242724c0271c9138065f08be484c309847004e79838206c273bc069145939d61e283690635120629e84809c9315c47244d4b83c6352a5bec28716f939ce16e81ea9b5f0d846d74e7183c216f2737c1c11c7d36be6d7833e9c83037457c4e2180ce38826ebc06706a639046eb4e6d81b625e2337c3530cdd39ae06d897699e733cc1114e69876218fa733c0dd14012ec60e085df850e38fc2ef8bb09ccb043409b82229c7f019471f4e6381b62712730c30d0c7d397e06e80db131d397606d89909cb715dc7014b95805a17f4668432f972a0cba72cc61308dd395e02d8065112139560e281b29c97053c7254c0d86963032729ccd1179a36e2728c0c70095393e62a8190981300a460483109b370ed41258d9a9c9b00b44c34e4b876a0432724c5d319c1391e014805f0ae138b62ed8e2d0bc133ce67985da9c8b0a2c2d04e41805239025e9cbd30715390e06d89889c83017c2b94e3f850e06ca6c2c6050c4a361271ec24918f9301e1d88c0719a138ee1d783129c73036c4c94e3781b626da71ac0db13292ede30e8bb70b2204cc0864c5b8496316a717c02d1c5d18861f580670c4138ce10582fc9c630ec401683149c5f0ec45e98db887130fac67b8625071133461d88cd09c5b2e2c5e08d849c57105419f40878192021a714c23f056e03c2713c2ad047d2ed629385088f772ed41c547af85aa0bf23d6c41d067d1ea617084948f4f1eec3d680fd0f4d1e8e3d187af01f61ea2477c8ef050e23a23d1c10701fe1e8a712c93b045a25a2711c20b019138861f583309b73034c6dc4d8596f6361418a4e1f851a2df267bc06719ed387618a8d85071d34ae1fe8d2b067d386e1f5806717550f2e1e583189c3301a40d94e1787562ffa70ac065050e341c5d84e13848213aa708c20d03d51886310838c89b7018c26d430180ca0c02333c1650ccd18de2ad86368c73059431c4cad80c232b26cdc02d1b3530ae0328c2a9c03059c700456780ca159a2d0c0d70b4136c66d8833a9c0b07e47024c0188c23002701c3df1c0512661c084989be711146f94df1888a37c26e4c4131b9136f60148dbc9ba311846e84dbf87be36fa6cbc4651b2d2ffe2548bfe9b3312a46cc4e0f805e063a2f6c4130bd90c9e22383269c1b0bd417d82549c170ed41894e09840e07aa703c1f90935381623c849a9c0709b42794e01853a07f42fc4dff84921d226fec06d067937ee1d78cd68a1b143421d4c71889231c26fcc3671ba9126610284988b4f17dc2d34df7880a14141fa4df5834a060a6f9c4f708b137c627b845a978b2f141984d5d875e35726f7c35503c6319231cc26d07be18e26f6ccc70c0937ae6c185449bd30bbc2cf811c8ccf03ec131866702a9159e0f08c2a861f0d441828307063a0d042b3830e99c301846704de7819e04226f2c01b06891f3e3ea822d0f9d378e02880c89bc308440654ddf81b231126eec0650ae5331e0178572997f019c6634cad997e06d22d0ccad07da16825d3c05b174d376e19283189bb300741aa8c9e9baf184c19947cb88ca1f2a695c41d1a553756231833e97ef0e345fb85089a6334c41884dd3876635926e8c54917b5373e1d88247176d37360a281510b5a169a6e5c2d302a53726155852c9b8f13dc22f4dc59a0e088a193c327062d0756647804a83a3074417c81d49b8708141c0849a8b1709b41ef811f0b1602f26e0c091059e05526dfc26d09e136f6013801d106932be06b8cae83970d1c18141c98392072c17e4dbb88c60d9c19d4db987620e2a6dacdb51b720d541ab8aea9b732bf41a98af09b6f12cc4db4db5927624cc1a889349b67147429184a50a7536c620b833c9b5f105418d4d2387d2348a6d6c18704ee060a15ac183056a06126d5c3e9071d36a61f48bd49b4f105c20e83989b4b0ff46954da3843212826d0c425084e12526cfc20f055e0bf26cec0610ae520de011802f106d366e08683150b2e18126ccc4490a9213826cbc3fd0679365624780a50921364e23084431865364615e85389b1f08640654d8d8866116a600c4a91801362e0468089042203226c4c0f501e20a5e13c8126852b0a5417882969b0f00a41884d8587c20d2c19f41af8466) (ReplayFast.packedGroup 6 0x1d3c04f8e0f04c2338209fc169123e04fc4ae8ef1074611044b7413f927e3dfc0f78473027e106c3d481c311ea091c1d88752827f24fc06c8169123e00bc7c0877f0f1a0c2c1d88775027e23d27c0c3eb12153dfe21c8013086e10cc7bf81df03c224fc4b584951b42153c20f84190f5225cc1cc88f5051225741f48dce9eff10e4009843708661ca41a9835112d612542a7841f083225cc1cc872d07d225727bec013086e10cc08b88390236125413982e104ad3dee123874e9ef31d4c185874a827f01a418e8011086e10cc1a5835306a204fc3d483ab083e33fc33b85ff0b9e05ec0d881d7016212544b5413f829a056409f890a8f53004c00884370866045c08d883904e602c412b87a912d520e600981171072046a09fc06907d604fa7bbc31d137226a40348323137e00bc7bc89cf079a03647bb83070682312419788f506963dc4753c9a9005e05a44cb8011016202ac0eb8f731e6e3a9c4454f7782d2265c1d48f769ef305a44cb8ef107463dde22089e09de310e40098ef09eeb10e4009843307763d3418d4f378332006479b4f73837e006c5f08d509ee3053403489b902d2265c21c801308360e644c189cf07d6035c09fc287027e16947894f6f807600e439d84570df13db600980110ece04ac3704f6b8ede11ec3924f6982d23c7c0b48a73050e27e27b3c3ef1ecb0a343b34f638ba6169409e4f61857a05a410981ce9ebf0be41484089802205a41578f53011208440e74f5d837e22da7adc0271c013d6606c82209eaf077c77648cd919a2c541468a12919b0a241438a44863f0c2c18f489d9eae2334143889c9eaf0a3414488909eab01242744f5382d20742279c2931e3909ae13584f2817b081405e4c4381ba0e9477843c1888e310c1e08f4c97db00ac5f64f51805603441238bed83262fb40864f4f81b6048c08b4ce9875e03342ed85e117162f046744ed5978e358c1cd8ed49e9b105c1cc4f4b947a0a245084f49804e077c6564c5781b203bc07882250736315a6d7c4651b5d3bc677883949ac30c1c18283411ac12f765ee8e0e978b0fa45e24d6788d2359c6814df980de37e22f9c55b059a17ca6f0c0831bc117f601485fd1b0d3d1e16e80ae9e8b2b7c21e8ae89e870d2c7184d1d876a00b468e4f418d32062434a4f3f8736394a79ec077027936ee0378dba9e770ecc6224b8d8ae22e32674cce91c753ce601485708aff06642bf81908b8b2de401785c49e6f00bc2b78e0e97eb06fc5fa4f2b9e562f9279ac1df18553cce1a8832e9e63122c0f64f2f838a19a2683cd0704410f2e19183ca9e5b3384795cb831a092e865d081b09e53077c7074f2783c20d446324f25830a367c0c34f23842a032a790c927125a0d4449241818302132a78fc28d051227a2594c2b90a6d10ae1908a1d16522c82190c32116660fbc50f432187d60fa451442ed86160c82174c42b05da0ba423a8dea9aa7354c2a24f1d8d660052719c2dd1c65308e10881cc8cf31b8c00a42318cf2308c11846e18dc2005278dc2b105210206040814a9e3305b46134d41841e3502672cce51b711ebe13787ae84b70a1c12d8e3e9e2f035c2b84f1583c2063a789c2870ba6178471f8f1182f20882787cd4f00ca341a0eac12303a93c361d38f03094e10541ca4e4f830e060c11281951c9d38f60a580ee8f4f0ebc71e47a38f461e9a785c90312960fbc4af4c27984e27e44f783e913d9309e61383ef07da2a0a56bcae5140a0fbc5634acd959a2b5c50083ef15852b3656683ed07d227fa566cacd14153c264c98aa3076a29ea649c64119253c1e14d8f0584ce17ba781c4a7072d382e10f85db1716382a780c2dd041a0bf277fc4a707460e5277ec01301e53bee16f82569df3108c19f4ef78986117a77ac4150f593bce20f85229de310541cb4d35886634d2777c1df03c62b42776c72f0e1a11b43994bb380ae2eca775c2891039387630286251c39385606a8e148ccf0b2c3334d3981aa34e2690c0d71a4132f606a8cbc8cdf018c33745df81aa177a73bc0651ced2ec606a8bb09a5711946954e0586ea381276ec4471bb50f2e22683ca976f01bc5db4c9183be01846484ebf873603ca6efc1df182935be0ef8d6e99e7083c15e81d2992b0abc1484bb7992a36ba09dce7d1cd104d601683b101b2091c6ef8bb7027604d46794ddf848e00b41d880d90ad6377c76e8dc496f70fac5af45958766036401585951d7e17841ed8eeb0276164430e8b7a9dd70364015846902663afa69cc0671a713ba627b8d989dcf10742754daf80de36ba23fc47f1d853b961248d049dc7036c4d64ee1850e07c276ac34b17a52f263008605175a2f7c67c8ed517912f36017838b179a0c4a761c02f17162e041888ec31c1d3b7e06d898a9dbb164c09b810c976f00b41d88bb716f530862228c208f770ebc3dd838b0c3a18945c085e31daa33e276dc1a50cc13b66123821f1daa088a76bc02f03c206ba76ac22504360614645c19517791eee1d787bb179106be64582250442176c2ee8b810b9e06bc0c74c8b830a061c0ca81b71916063a769c45f1da3085c2504ecf88c631c26b2c3af1ac93b360ac80aa9d97128c27b84c48a4b2eb433682210a4a1422636c06518d92ca61f68b288b2b00ac2ca85709d9306546e34b9b87d62e6a763c21501912f2e5e5838a9d8b075c6b54ec3832a)) (q (ReplayFast.packedGroup 6 0x1bec02886ff13ba0f7420f842102421c2c36b8e250b320b3407d8de30b5a023c0aa4ee784f609fc37c84fb04ea0a047734f8d938a263411689ae90df08b44374e258d22012c38086a90df6004c00881150dae02ac07d8bdb81261faa4eec6a9002605a408c8ef1100b2004402822d1019186e38386910e02004421b81690e162f6c23a81ed0dee02b404a8e25123500ee13d827f0df20a0435482750df613ec21c801302d210cc77384f900760c6c08c87031de23e2426b870b08320e6465683e584920d664d683af136100ee27d84f904fe0a0413a827b0df23b9c38086a90df6004c21b843305f60bcc210841f082a045436b870b0e0a03ec165803b0dfe1144383848f08ea27744da8249134900ee2ad86d70e0200c40b2801108660c741ee803b06e611743488c89011e02c40aa81ed0b6616b42da84730c36158c3448d7b07ca0d62773c4390866108c77386a90df6004c0b48423084a107438581151d221c0c7c5c4d71f1326e44cb822d13c13e1e01d86fe9f0b092c12388409f0700f435a48118e021bfc18587028d3b00e401f869c8fff20444048f670ffd3e0620f85189eff04a44bc4f7d8dee05b43864f71861610aa78cc6fb007e1d2a778c6fb01fe1c0a753c71506161c5a748ce910ea603ec3754e9181fa03fc36f4d738d961b3c18586cc9a73029461b4cdf82d21bec5f18f190ea932b64ce89a9075e2682632c6a903121ab25f1c70f00fe1b1a4b9c285050e0a2425ac1511d22150a130c561040617ba0adc4b504d213c2092c013024a0d2c212841d02b609841b78973023627740f0846713ad25ce092826106de105c2118425083a056c4b9843900260e641a5824117c607845b586511491098609284170846109420e815b12e610e4009843718ca046c08b8be304e6077c12b82d50a460982632c12502b60d2c0b488f51eee265c0ef83030682275c0e08c6497c710e400984370386045c41c827304ae0b543928523050e0a245284973802625cc4dc8b3f8236252608b85d185aa201a0adc125083a10942118417069603e401581c30ba22cfc4a4815b127e2bd44b98369050607bc656872b020e1c8a4a4c1df03c225241b4896a967f174407c81c30872004c092841d082e0e642128423167e091c0ad875303be0ec44ae4b3f8ba210e40098125083a105c1cc8423069601a449f89731616077c1418be31c61174621c8013024a107420b839908460d2c034836f0ba22cfc4b98b0b16320a0c71881e117c52cfe2e8812506de03e40e184390026107420b8399084a108c123815b0ea607841d88b6a8ba304941b7836b084a108c20b8af5167e07840ad41258872004c219813f024a0c6c2e88cdf0836109c0ac8399038634e412387530e9e1d546b98a2707d62cc26b9c24701a201a421b843307620d4451d8b6b050e35cc24a4d39827e337c0ac81251ee1337e2e88433024a0c6c09f8069002202c441c8cdf137e3a9c06a898299bf0494008813f016220e40e181d70156082c2e8808f00d2034412386df182a0b1c143828902a616d434485430eba0b940f6854f14a117462198125063604fc034801102d229c457a8d3919be0a0c2e880ab016220e44dc8ef1019e2862778c02f1ee63cdc46580c1109d174621c84370836109c2e84d39802210dc21981d703c202c46d08b1899bf10cc092831b15ea00bc0b48a71027e01a400981b50b9a2e047078b79032a0664120884f19be26e40ac811a99bf01a40da85cd171605a453884390026004466f8b0b07320fe420d82950eca041c3704cdf81a633447b9831d19be232a092c13f002205a420a8421083e02c40eb812502b629c458fc43f162525ce21c84370ba3148c58f415b81f2070c0348439086e034412387550dbe1d7460a82830a0e04dc2918a50824b004409f84210162075c055820b083e10540348439086e056c291851905060b5c15981b505fa17342e88b81175a25cc1e383bf024a09045bc8af5166203641114973887210cc7bb831718860f32092c4210026049408a415b882a0a540ad8b1f13ca29441df828716e20fac3b3415b882a3d9c58f898305120efc3b383e9147504fe21c8437086604fc0ad8415083e25cc0eb81ef091e083473981eb05ae148c69c8ef11ece289c1e389829de32d141e389e49a7310e421b85231a722c7e58f8f67143134e621c84370a46091c3aa875d0e9234e42838a5092e7056c20f813f086e10cc24a8ef1129224fc4b58317078e07844b94ef1886610dc0ad841f092a04fc0ef872906aa2cfc58c8317078e25ce7bb81c3048e1c8a0adc13f0872004c21b8433063625240ef815b0e520d5459f84950a9e10645a283990e5a0fa4598415b827e10cc18d894903be2bd40f7815b038626fc068824712e6106c36f814f144d25ce57a80690872004c21b83990eaa2cc41f48c15168a0a0c2a78522827f3dfc09f81ef087210dc21983ab082a108420f848f041a07ac16b852304c20d4c33786e70f0a1d84283813714a109864b98f67121504fe7bf81ef08e6075c0178439002604fc1a9877d04c20e643bf8ef107d60ec44c1815b83de10dc2198f7d084e056c7bdce11091d3bc65858ef11efa0534656828714753bc658581c31ef6273a130c35303ae00bc03483e10832106c5f483330f0a20e437382c70c16184c2ad8547038616145c085750d16) (ReplayFast.packedGroup 6 0x16662cc8a79038a228a2ccc1c1037e233a27dc2f905720af40c381a889e73bbc494442d81b22eb45df866d04420e3425d850887bb036406b8a0e86f3036406b8a1684ff118c13ac3471b61067e1a881e117d1066e0348b848243035c622403d98b60f6a01dc27f04f609d41408013087213ec01d803d082e1094211841d02320e64090819f0d623c64228819a833f10e421984eb033e3a4435381070d71067e0b4819f06f200e435786c11f161ae21bcc1690d4a1a847c58696833f00c40b482fb1a7203241b5819f033206244cb873509ae1caa0cfc169195a261c4cd89a7033b08b439f419b806210e421984eb086e05a417d86b10eba1d4c3ab8e9100721a6469c80c91b2a1c8c1b58477195a06644c9412189f609d401e8423087210cc20e84eb05020464212827f04f613cc0b48121052610b43d18802824305a435887371d222012077c69d1f061a32025c4370866154c247403d807a00ec009827f04f609d4140825d05f613e4025811903360674228805101960a4c35887370e960f740778121028216745f185c902da07ec0cf419d83360a0413a811909f200f427d8599033a0a4e1bc8d37101d067617d804b050209d413d84fb007600f427c85990192032c12e82f70d621cdc3a78757033a028c1494599865234d224dc20303f61c6a0cec1690e6e1d5c39182031c0a194c32a85ab0b96067c0b6870f039a020c0398be30e9a0a942088148833700f401d84fb02d209fc13d82750502097417d82f303361cdc3a7842d00a211443ab820306ea06742e3864d0936381423981ed0e45066e02584f9007a09fc13a828105f6066c279c32900a10f9e394878108ee1e1208cc013022a108408c419b802603244198f851006056408a404b89f200f401d84fb002205a413f827b04ea0a04025819b106610b439b86ff1f0a30dc766880283370a0413f804b09f200f421c8013002210dc219827505ee0bcc0cd80ab0ac2108421381590836114418d8291067e0e6429187ff06f21d3c3a587531ee21d521bccf85049e213a0cdc03b04ea30dc7a08275007630dc1f3828104fe066c025803d09f605a413d825d05ee0bec1bb837908a213cc39b8723012a1fec3f6822d0fe113ce10081690dfe062439383dd024231842ce80730b9207347be819e86f30f9c21b843309260de439781890ead0f9e3a781890e510de60b483790e6e1c8c23c83e686f3004c0b486ff03120f9c23a8735083e109c08c8e9117b61b6a0cdcc650d6100f601d827f04ea0a040cd83790d621adc346803d0d6a114435e8561186e31942794561802210dc21982fb05e602b405581ed084e123a279c437086630dc249859908f2025449643798336192c01d84fb002610dc2198275050200e434e86990d3e13e422886a306f2107c210886f091e1a9408a868f186e11d407d8599031226921bcc0390d3210e4009801102d210cc18d81190d4203fc7c484d70d4a10642138399015632b461b81890b310b161e2831a83370bec01880c90c9600ec0098011086e10cc13f82750502097417b82f30336125c1bc86b10d6e0dd42b080b10d4e07b40b08473091e0b142a784f2858b080c162829b0be91586213873a86f30bec01880c90336125c437803b0406032c32584fb0872004c008843702d209fc13a825d05ee0bcc0b28293084e106c0518291067e0e6429185370be60de42b0877f0f1a1cb43cd84790c6d15865668199184d0de6039875d0e461d6c66f82d106f10a4e24b886f0076080c2b0808f00e613ec21c8013002210dc219827f04ea097417b82fb05e602c40f68473091e153c20c853705260cfc1cc85f30cce1d3c3a986df0eaa337c1ba83d50b51199e0b285610026004433386e70dc20dd416285f48be70a6c153876c83370bec01880c9011e192c01d84fb002205a413f82750502097417b82f30cf21ac435e89dd0d82156c166873b01621a9c0f6816108e614ec0e786bf0d560a9c0b681fb0be617bc2e3867f0b5a066c2a3824f02a91cee21c8013002210dc210841b01460a4419f83990d7631942918acc8cf313e417d80310192192c01d84fb04fe09d41408165007e1cec2288f190cf203fc07d877308421b8a33cc9dd0ef20b342ad8433062e10e400980110cf202c4393842102b2106c0c48773073232b233cc08f002600440b4825d05ee0bec05186790a76073c0aa87770e2616b415381fb0bdd277600882fb05e6109c0588743891207b239dc439002605a4219875710de0c6c08c878f01fe3e2426b879d08320e64656819904922622325c031007609ec13a828105f61abc7b7803f0d2e1cec064864b08a21d0a325c73d0d5e1cdc009843708660bec179849704060dd443781190e7e03fc32587210926062423c89a48c97023c0f680a308e61b7424d82cb0c960552437c011086e10cc17d82f3083e108424781ed01611bfe34b873d00221c840568189012a1fba2ccc6ad00721a52216c833107e08b440f43e7905621bc425403b84fe3b9c38084f909f600ec14086a902ca09ec37c82750df6004c008843702d2097417d86ff08a21c1c2b0837513ba04643818ef107aa3e2408f84d70b32166c38585ad085a1064213833f0e0a1b5c7c683e7059605424eec7070e021aa437d8013086e05a4219841f08421c2c24781150dae11d407d89b5134a09247c446ff8d52)))) (q (q (ReplayFast.packedGroup 6 0x3c1c380429f8e4a3c1c37b42618ede1d1c36a870b058e0a6c15f826704c23d84780823084c31e140b08dd10f3a09842d68155011e02740f7873482c7050c02584330cbe00ec27f81630ede1b5415f82fd041e0824118c71f02cf06ac39a4163886610e4275803b04aa03e426782d31c4a1a242da8155011e30ec36682bf028b13dc29d414382d210cc32f804b04f600ec2678013002213fc37086f50d861b9c36e82c9057e150c17e867f02861b5c10782090db206ac36d414383e6156c1648f0702ce0ba434782190ddd021e0098433087213ac32f803b04aa045c07c804b0a2a05a413d84cf002213fc0a08163010e050c2ad8145053e1b8416485430cfe08c407a429f899e10cc27f82d31c4a04a434487610b6a19e40aa8725011e337c0f7423181d6115c22886dd0dae1bbc1018f06828b13fc26780f9010e004c00884790dc20a7c16485430d062fec0a28411081a1b9417f86e88287012c37a85150ede04a4163829f086610e4275865f0076095407c81510b5e2fec0a1877b082237320a1c5150ede0a7c71180730285021e04387950dea1dbc3c28779058e04a418583d102a20ee431685b0810f0b54043875f04621b8a16ac6eb0eca08c60948478810f004c00883d1010e1b8437382c906163a1c2a1408787a211e471281290d0a1d84316830b0771012e219865f007610e427584cf086e13fc28d851905aa095407c804b082e08c478d8087096a104c3bb87930de61e0c1e8830b1d0e389225ac6c30d9e35cc3658e2507a23a1a209c4330cbe10dc21c851b0a3213ac16a80130076095408b804b082e050404384130556058c118855b01f2133c27f84b505a6389434186890cea16d42978155011e337c1488c9505f2023c0b484331ce61284776845d0cf202440d480430d3d12d637586e7096a1b8a043c41707f60a4464a82f9002211446e881ed069202c417f8c77010d08c621984370872146432f801309d600ec28d82d504aa045c025841701f2133c3ca86f50f421e140b0855d0522325417c8299055a0ac438f87470daa104c25a87791eaa1c2c133816d0ac608c417f878a8ac711b4228879c896b0f4418583730c56158a025c433087213ac21b851b05aa3d7c025447985a612d2025c04b08e610dc21984390a36146427582d503da128420b83e787ce356423d84790f39023621c8c42809710cc32f808d086e10e402585188c3705a4713404b8606114420b804a811b10dc219865f007610e428d851909d60b5464a801304aa045c07c84cf002205a418183071f22115c7c98c4d01d203ac20b808d05220be40f680cb015238bc30d8e291532246c7ab8a5c9f273d7c2504f91887221ba7b6cf6d025a04a43764f8f85ca0b5c28d4f8d8a42106428d435b86160d6a749c2d504ad05960b280fd0b19096e06a825a8d6305341d58e91020e1ac2366c6d50d8a19e436645419d2615027c5c3b3049e1d4a50fc3b5165a2bb450f8b8715713e1656a813f1699380e4df89c706a623d2628c1ff06fa1272332ce0307be199408e4053865231dc62881a500a53cee43a81c51231143e0698f3a8a1b143c2864c938f46078c64985cc9f0712ac1cc4f6398da0a347b14f7d989a31dc1948df518a20694041805381d6014a7b8cc5110053dbe11e80f49e8300bc7784bf183be33840138bf09e33082416e81ec9e07008c00b85709de33c545c186be9dcf09240c84ecd80c239e2764c12300993abe0078f0c9d0f1a1431683b89af3135c6bc427b857209ea717c7470e7a1b7433c87209c533df40b686d90e3e1c5433cc2cf0cf130a62ad8c289af30b342a34c3d8ab60b246bc8f068983156c26b8c3c84f709ec260823e9c4b0b4c2a14e2387f60d226f1c465067134c61a08d30900b072c4028bc69bb7105c20d80b0842f13dc2178df308be085c0d44dc386ae38ba6d8c3a31e05367e0378d2a9aff10d426442c5889a0b126a8c6811c41172e3008bbf0bfe18342e5838e9a8712b46214d3981d21b1a69bc123022934d61d2830499cb334418e8ce4979701b413f457f803215fa234c0d307662f2c2344d099a12376a696c4451d9134661d7838a99bf11846e88495041a39ca659c28717d132c6414843d1059322e1a98d2c98f70014001828908e131960d0818298c312b46594c5b947628d40ee8a2a986b180c5ce84da97b7081c0e74ba9829a0eac08d4b8580de35fa5afc5eb051d29060fd82a305dd098e13180ff02392776095814492530b5c6cf47af808a388a298c2ad0f5d08c625d82310a610c9e76e841d064d21be2228e86901f0e6c1a08d20900b119417f83fb06791ffe17882f903d51e8e0308eae8ee70d4c6c3474d8c6232c41ed45a180be053c1d885a08e7734641ab8ca31b0d1bfe1048c3503511afe0f08d508d7b09bc12b82f1047d1ade0c2805101d60c1235ac1b71e591abe1208c8a8d5738a407946a385122d7a34ec2f905f608fa078cd4301e11a5e211831a8ad7035c02c80170ad51a3602281268cf3027423d8e948c3309f40d4435b86ea11e4702861906b5199e16581548c9b10fc510464b887e290231bc43f112d17d62208af28b97002c19840bd9b8631ec05e45c99aae01a45d445c7857e02022d5c2c702a516a6268854289f712fc27e43d985ee13ea0adc3d902b50a0614081268b3b0a0427e438189ae150a05ec3810179) (q (ReplayFast.packedGroup 6 0x2922081c76f1b9e11e204dc28700ca1d243b7822303860b4c71285e101f220e434485710e4a16d404d81548173021c0258439086e13fc05c81030a36065c3ae87531c4a1a14344868b0cfe15dc2da874912e61ac4075873705360b4c2ad8161050e372c047822904ba09f461b85f903b60982114c0eb0e6e05a427d875907a609a44fb822d09e1065e21b84390206148c1f0851b01720e6c043804b002613fc0e180f91072045c139825709f60b0c17882f5032e08a414cc28704c71dbc39281e103be1502114c16914c20a1c56e81cf03821c420cbc16102d211e40a887950e6a1dbc3cf85b10b5a157c1e985770c5a0edc06c838d0c4a178c10f829b04d217bc27881d9045a2982081c04b00262cfc14180b9010e012c27f81c30eba1d4c71286890b6a058c08181971b962824102c0611bbd065e05c804b0386021c3a986b101d61cdc0b48205032e2982102c087029e012c0e1875302061d74169816109fe01945c38c1503ae07641024227844e08a461442058386088c6e285db17023444008816904ce05cc614891f05320a9415180a90e1e2f8c611416383861d7471286890b6a0b4c4d48155011e077c08e87228173021c0b0804b002605a412082cb0236058c3ca810713521f144cb8243040a0a7c38f81b904c606f47c485ef05de1d1c2d6859f0172077c0aa426382d2265c0e081b90f8a13fc25782630f420aa466c852a853f26a40088169055e325417982f505ae073439a818903be1c2c47a8b9709d1098e0b4899705660a444eb82f5038233b2102c29f0edd058e21c843702d213fc71286850aee08144d4899702c6090c4b9851b0eca11044f084bf0ed60f4c278420582d203ec08382470d722984075873f032f08b41d48ae682c7389434485b50d0a166c165816913520554121808f03be02e408e872107523e2208ec2d70ffe0a4205cc2ad01d60a4416b872b0bf61ab2043c04b09fe1bac37a80b903861b7c16683810d0a166c04386a707aa098a043c04b0dea021c37480b9040a0b4437584ff03861b7c16683810d16135c2ad8439086e05a407586dd04be058c123811d14c21f4c5608229059217e428c81f303720acc699416383861b7c12f81690f8626a44cb82290bf207640dc81970db61b6436b827d1251047637581c30dbe135c0b48247076229840b1822d074e0472168c6eb03861b7c26b801313720afc57a83b11a92058a15fcab708660c6c092835d1601081637584ff0dea012c05c81c30dbe0b341c0868b09ae021c374855b0872004c008843702d2146c37082bf1d221a9c07586dd0536097c10d87d5156e29c42fc81f30372065c36c86d71ec2186402186ef040a1a3a164c433082e0c6a15fc01300221b844dc829f850e260a05cc0870dd21bd42ad86eb009610e40098011086e10cc27f80f91072046c08b86db048209cc1688e930a36148c37084fb07c21bc426883d30b521a1434585770c5a0edc05c8ab703c206ac58c86d904a73d8424840b982d203641c686250bc6087c134829b09e21f3c11685f903b22982043c6f50dd6012c21c8013086e0e6c1ca80b9010e148c376838502c625240e141638dd6004c08d86df09ae2c2c0adcad5048e273a05cc6f50dd6012c21c8013086e13fc28d86f3017200ec749811b0dbe0b3426b83810d061a1433a859b02b612bc25d861b0db9056e74986df0de60f3c1cd8439023a132c6e486c301ce098c35340b98de60e6c37584390026131437884b109a202e408e85d10235047658d8ae70386278412386de8173004c08b86a703863a444f0408780261bac1e786f50096004427f85150dc20b2404386f109a216a434186850af615dc2cd815b0dba02e408b86a703863a44136811c81730ae40b4827901ce08fc36184af081a0e82043c6f50026004428a86e10dd6012c0b4803b0172135c04386de817305a413d86dd0026004428a86e108720e6c1ca86eb009602e408d86df043626e45858e9107621a9c57a81459dba0a0205cc0130022145437081690076012c043c1c304ae20e417882f50db6073c0d586d88097021c0258439086e02e41598143882e148a05cc4330cbe051402540878866012c21c84eb086e021c29182b31835021e21981690cbe012c13d843909d6133c0098011086e13fc28a808705860bc417a825305ba125405880b90dc21bd437386dd0db6150c23d86870c9e050c36b81f7187a1f040ef87d08287114c70286ee817310dc2198495007602e4274803108ae114c1f381431c4a1a1434386890c0e193c2da81630e521dc43c0837d1c0d058e0b1872b0e4e0f441b982ec82c7058c702876882871e543c287350ef21e7404e835a8173058421b8433092a05a413d81430f2a1dbc3c287470e161cd414d826703ee027414f8f070bf20bbc2d686090b1e16ac0aa812901fa1b54360814b050203a403980310f1602e435280450b8e1de418f877a853f05a40ba87be828705840b4855b1c4a1a2433f85b50286098404e847b02c6246c496893b0e721bf41148197044e17ba130c7210dee0a7c10181fb0e5e3d843864163813a11ec2d582871275050e3b0873d0e021ca40fb8f06810f012c28a81690866197c13d803b087213ac26784ff04aa03e4043814302c2058c130855b05a63894344867f0b6a05540478cdf03de1b3471782bf05fa07cc14f86790ec2) (ReplayFast.packedGroup 6 0x76461e41458096026c03a80850172004c08b811b04e63a4c12b82f105ea04f41d78169039e050c00981451dfe2c120a2c01302d2070477f8a6882871c7c268871c827b10dc21c851b075e004c0b484fb072a2c1421f8a6881730ebc1da8013038626c408080f300763bfc27e408580ea026c043804b0872004c21980b90386021418d810101e60b240a2839906ba1ac44d989af031a26c2080c4d109aa1d72079c79f09ae1d62042c1c3002626b404283b30d621d7457684d10eb23c342ce40b9809610e4009843702d220e408d811704e63a4c12b852305e20bd41648a6501722bbc0e781c10e1902e65558437086607840ef8af1029224ca03ac09b009610e40098437086601d405c88390236045c39582731d26146c291876505922aac0d581e10e2e094c57840b98f2a10e4009843702d2070c3a984d3010a1e44164803b0a3213ec76e827b024e03ca042c9ad049e2aaa03ac0870136012c009816900ea021441c811b022e1cac1398e9304ae1d9417882f50356073c38b40858f2a0b4c2ad8161087210dc27f81c30ea6134c3c8803b09fa02e435c81270176021439f8c8507f61462042c4af0872004c0b4822504be132c07a8533010a08bc61285f103e6073c38b81fd03f61a840218702810b004421b816905360a8c3b287170a2a0744042833c817712bc25f84c301d21e4c39f86cf04be0a9c2f38dc8817303ec0b48989087e26ca03ac09b009601d405c883903861d4c05d824d124502ee03a80b9009620e421c8437017626bc33783e1023a148a05dc04b017220e40e187530136021c127814f13f502e603a87950136021c02584ff0e5602e4169892303c235ec34485b502aa03e412782588173012c043809b00ea1cac1848439002610dc04e877d06e2105c28c8523167e10cc21b84910f2a070c3a984d30f2200ec22884fb060901d604d8087009610e40098011086e01d405c80bb1072046c08b80b104e63a4c0a140bb82d2070c3a98101135e06ec4d94075811e021c3ca82d30136012c21c843702d213fc0328dcb0b5e16cc2da85eb0af21a242a28473027a20e40e1875309a61e4403a81ed05ae3e3c3b2827b051e0a6c39f40758416081c10686a10e2e1e3c03a80ba827b021c3ca82d309fe023c6e585b50d121514239801101521cac23b8da30f1d02e605c809b009610e40098011086e04f40ad80b106963264017802d082e266c59f852282b7026c02581d71072070c3a9816902b62ac40dd8aac82b700bc12785691366173c73c413d802205a4529802f0aca32645c0834b0162075c41c8d03131102e604d8795010e012c21c8013002210dc00080b90efa0c541b784170bfe146429183990f1a1834159813d01521cac0ad816309421e3a0b1c16909fe11dc5368afd160e35ec6ab818d07c61a0c1bd86151bc9056e0b482fb0422086410a8e930e2e1e3c381875308ee05bc0c48a5c827b0b5c14840b98096026c3ca8087002210dc219834b016202ac41c81c30ea6134c3c8803b09fa31d434684510d7236543c780fb08ea26d204dc0870096004c04d8ab70172046c4dc813d020a040408382bf15ea056c032816304c604945804263802210dc1318c9906960a961fd833e84c705a4538801b0396232a0b1cab702d229c4008831d0cee006c09288cb100a2c020adc04b0136286209ec09b009628640258087013602e4009811b137204f43a986b1029e24fc0ad86c702561d541648af507620fe4585415b80220ac40a5829105e60b5c5cb8126827b1d4c3588439002610dc291874905922bd41d88b0b072a28640948d388173012c04d8ab7010e10e4009843709fe070c07c8839022e09cc74982570a460b0c50c806504c604bc1648af501f205a45388ab70172389434485b502aa077c79b8f4f109d02e641c8ab70e6a07840ef84170f51026e043804b002602e404d815b167e0a0c0098439072a13fc0e181630eba1d443a980d11c4a1a242da813d1b960a941d883850eaa0b241028ac0854b081456a413d89fe070c3ae8e250d062fec33a875302c603443a88283002610e41ca8437086601940a7813d15aa25745c38c1516d6065e0eb814986de125209ec065050613fc1c282230eaa17842ee85150b4a173c3ad813d08160aac2f68e550291056e04d8283002610e405c8395010e012c120811b02b6065c0838247054a053c49883070682331456583fb06ca10a2152c04b0026090408d8e7a832f004c21c839502b6065c73d8065135205a44cb80d9002610dc1548299137e2edc7ad88f48533019406c802f02073c5c789409b802610e405c8395010e012c0b484ff0206026c12082cb023639ec134899713520a64143806503ae1d943b78763079e3894342862d077200bc1528b8d0553006c5e3888a854b26a414fc125138d09a608382870ec9065e4e38f770609040e06a80d91475026e025809b0206065c5a9422988822d6a0cbc169087e2a2a081c04b024a012c0b48a61087e2b7204dc0b9010e012c27f809b02d2040c14387490ede088c0e182d30bba03e441c82990b9e29847378adc820705a44fb801b178e226a04dc087009613fc04d8a09020632440ef8479130620e439a4103886e10e4291804b002602e41ca8a3b14120f840438011086613fc4858daf144e040c2d585b50d1238943ae81c3107202c439a836703c2))) (q (q (ReplayFast.packedGroup 6 0x70c3a986670dd5026e3b287930542070c3a986eb087203ec35c859d095e026c05d87870996102c073852d0d9e19ec0948d7481371bac0e18753048e092c1348a08810b070c3a987650dd61e34042815b0289021e0e18753013601d43b286eb009604ac04385110f1a02140adc1371d49021e27681c30ea61d9421c879302b61cfc263821b0966021a0adc7930dd6070c3a980fb0d7213b43b2843901d6056c3c384c50d9e12c40948ea5142d04ae276809b00ea1d94375804b028a14440b1812b02b63dfc367412b8f2613b421c812b0e7d058e0e187530eca1bac10d873f02b61b3c094814282b710e40b482b7189e08fa0a2c1c30ea61d94375878d010a04dc0a1c9770492260a04dc6eb00ea1d941638161009610cc17982fb04ba00ec3c8809b0d72050c39f826f04ee3a44381815b028a0a7415087170f263d8422d415b83ee080c39587430f1d05161ef855f1bd1050e04d86b900761e442af82fb05e61bac03a8765058e012c14d8143038609c426785490e0607b439581f70c71050e112809b0d7200ec3c880750eca012c21c84330ea63a44273821b010a14443c9812b898e36da04dc03b0f2201d43b2804b087210cc13982790ea6139c39f821b010a14443c984c7096626dc043cab5049e2c6a042c7650dd61e3409b8a1912f2093c4fd40758096144c3c98075010a026c74886b9025600ec13c8086825701d402585130f26021404d8e910d7212bc30d873f09661e442a5859c810b1bac02582db0a2e1e3409585130f26101427f81430f2200ec12a8753059630bc39f82a704be02120a1c0750dd6012c16d85170f1a04ac2898793080a13fc0a187531d220b2c13286b9028a021415382ab0e7e039c36740858aba058429686730cfa16b42fc815303e6023c0ed8084828b15740b0827904fa1cfc38182a70a5a19cc33e85ad0bf2054c0fb81fb011e1cac70487168287144c3c9855d05b605840e18e0d04aa09c426785490a6207b412e82730e061cfc39586b9054e0b3c0fb8c3f1b7d026e0e18e0d09be14c4043c79109661cfa03ac6eb00960b6c28b878d0256144c3c9840509fe021c04d8753095e0b2c03a81430b6d04ae095829105621b3a0a1c2cb080a13fc0a885af0b6219d431785e90a5a14a41fa82eb031a094204dc04b0dd6021c3a9807502d2262422089b6810f145c3c685130f26101416d8161087213fc0e18e0d04aa137c2a4853103da09743c8873f098e1cac25982a7059e05144d340758596090428b878d0a261e4c20282db02c205a427f814300ea090c043809b0e7e3e241538549097205162ae852d13b619f40f085f90e5607cc0f6409b8c3600ec13c87910cca1ae2043c793080a021c617873e810f12bc3c9855d02c210e411282a7098e14b401d86730cfa16b42fc815503e60764047808585fa1ffc3954075887210cc4d484e7007613dc0b48987134e186c0ce404b8096026c03a8085010e070c3a9824b028709240b48987017f10fc4d14087810e02143ca82d300ea012c21c8013086e13fc07c88390236045c39582731d26146c3b282870356054438b85b51ec21a243c784770a8902e639a84d10e61021603a809b010e012c21c8013010a070c08080f30172050c16984d7017e12bc0a28515097e0e643aa8751079e0e14200815b0c4e0e720adc4ff0cfe17dc2a283f107e6159c0ee8ace828b070c08080f30286051411280bf08720ea4265414985ea12820a2c4d705a60a0c08080f3007610e4009843702d213fc39b821d0c3609ec26185dd095e14643ad83950ea2173c16481450d0616bc2a284730f4605541d98a1e828b0f3c20586750af614a41ce843f199d050e0e1810101e600ec21c8013086e05a43ae82490496050c3a3861b04f6130c28c8395059232b20a1c169130e004c11689a71dfe33c465640b98136012c04281c3020203cc03a8439086e05a428d827b01721d743b7821b0e8d02e604d804b010a070c08080f3086e10e429182c902d2146c13d8075010e058427f855b05a6135c3a48737050e02e405f84af097e1d4477e8281028a151423981ef0286023c0f9820902a61bec2d68f06828b0f3c34186890af616d40a883b3073d050e00881ef0286011420b80aa828700442198417094202ac021845c817f00ec27e40b9838610dc0b484330e4606ac3878f6109221d5c0fc8477044e3c22042c0750136021c0258439002610dc0b484ff01f220e408d811704e63a4c12b851b05860bc417a81cf010a02e40a1827b017e1ce20a1c0b902c2089405f87250e2207d415181431af630a434482670b6a1bf46e084e900861a6a0a1c72508e611dc09ec4a10ed102fe2ad8161050e05442d985ad0b6a15e432786890a8a04f4130870d09d23d54021845300621c9c34a872f18a207f41bf81c5017d04f623981ab08ee128438d40b984621dba042c143010a13440b3876e810b1dac0d5873080eb026c04381610096004c0b484ff00ea02141d780b91072046c08b82731d26095c17a813d028a1af40ad8f4f155e05a453481a9108e05240cc870a82b7004c0258087013601d404280b9023605a40a286bd022e09cc12b84391d26058441c82f5027a13fc1ca8f4f01d206a40ad8a5313d205243b781290da9056e0ad84411569056e0b081490ede1b5438581290332205a0a4c4d10ed61cc4384874503c2) (ReplayFast.packedGroup 6 0xc141818c7501ca07ec05880ab0416378406581870396094410ec43d151107ee49381cb10ed07d600b8019063a00c41a583090026003c182830301ca06d405880ab09ea020c0e5818714cd06d66da81cb10f1064600b861d1716008c1d88b810b22003c0c881b503ea33fc18a831d006e00d41a5818f1bce075c0a6814f01620c14181839b068221e413f8d21126907d61d8861f0c1a18745c5800f116609fc5568313063a35420dac1b51cfa06420dac1910032000c1d8861f0b9e187400980cd036a08740de8a611802298c1458e45029a16844878ec5019a003c058834b06ce36a452b41bd8b222e2c0118cff048e07ea0dac019170216445c58023001e294c67f8315006e00d41a5818f1bce075c04e814d016224420c8c61d076206d45c085911716008c066800f19fe0c5401b8035069606440c78109048e075c0a6809d016223f20dac0170032000c1d8861f0cd6173c30e838300260334007888f13f6087413f8a0913fe30045058acd051236a42848bc5036a06cc1a681f5081d04fe00c861d0c4a178c5c080cd027e28544f98ed9140904fe30e80230762005c09f81bc843b16445c580230626092c0fdc035021506f655988b919ae0d041a38cc5158d04fe5c085911716008c0078cff062a00dc01a834b0322063c6f3824703ae05340a780b1127503261a1805d07d22eaa05ec2e305ba0452048c1bd0bf1022636c871501261a4a025c04b043a0242025c21d017a023c09f80c9011207ec0258437086613fc20f825303de1bdc36d87290e5e0f9c39a849b06ea360c6bd40bd8096107409f808903f6012c00882610122107c05e824501620b5c095424582d207bc38683e7123607044b0409184c202f4048824484c300440fd8261016207a405e8091052109860258437086602f412981ed05ae38420ffcf3b037e070443e413f809610dc21981d703da087409f804b083e02f4048801103f6075c05881ff07ce091625082f50521087620e804a827f075c0258437086604fc0f6c41d083e125209fc1e3011e02240258011086e077c20e84150f5a2b1c1228ad9078a0eec09f818d1ddd032604481fb0096004421b8433043a07b40eb841d082a107c05887ad1da20f9c0ff8087042a03240238317048b09140ef8ad9158e2af40e083530e29097e21f892a848b078c0b4824484b307844b041ff844e10fc4b041ed83f607b436d80890e1a087402584ff083a107c394873505a63b4439783e703fe0dd46f5425195322a141a88a7883db087410481ed05ae02f2126c0d5050e2e3210ec21d017a012c21b8433083a0244128824c84a7107420f848e84a30b5c24a409181220acc05e424d852202f2122c1df14b9089e0b48227123502f60258439086e10547794089809610e421b8f53017a020c03f8415083e0224291422f8022107405840bd82d202447b082bd017a2f6c117423188822c92117c4370866124c2118490844f078448741f380d22e8205ec04b083a02f20e7c02f17b902f604882bd1ec207ec0088169015607bc043821d07ce246c496893b03e6073c66082fb041e37c412b896b04921a643ab80bd0df5087620f804a84330dbc0554091809610e421b84151f01021e04386e70d3e0244394421182d2207c0df87e0840f1d3c391847b0eb9080e44582471195012e02581fb887210dc20d842703f6146416c82b3052104fe571813f16b103be07786911f0e1aa20fdc439086e106c213852283f300ec22f41f382d2307a0f5c1bf1e81040616f880681e704040798790820304043ca84d30ea5076e16f8ec083b33a9c389419d8072162a0adc1c1114d05160b48215008606a2073c20d03d902f60cc80bc812b05144764087810e1b6c04a868e810f0274049869480eb32b40ec8ac107622b52025c43301ce0c640098087023601d40258439002210dc211854b083215442a783991df204ac058815b195a06740ecc3b3076a2ae20cec19d1f09056e008804b084615442a7812b016210dc20c8ef9002610e41cc854b0866039c18c8087023601d40ad829f024a3e141d88b2682b7004c21c804b08320e64211843301ce0c64043811b00ea059c36f815b0e9d059e124824f06b1056e008804b084615442a7812b016210dc20c8ef9002610e41cc843301ce0c64043811b00ea36d4124874b0e46056c185809d1f162502073c013010e046c03a804b002210dc21980e70d2e108c2a584190aa2153c77c812b0162059c36f874f0e460274790815b03b23e2c1da894083b304944a9416782ce041c3738db5048e092c751819d87622b020b3ccad07ca059a0adc42302b506264db824913c1059e7bb89c682c7273c12489b082b71d3c36f80110aa2153c0958723016202740a2c1e111e504ae00881ed03de082c05540e78026352205dc6b11d221a9a043c04b0026021c13981170a96070a04dc6db01fa1ab2043c04b05c2021a03ac04b002601d408d811705c209cc043c54b04ad021604380851245021e0ef81e3156501d6025854b00e902160f0893a80eb01d43b2804b09fe070c3a980870f220214288809b01760a1c0a140bb89fe01d4043879100960214288809b0eca1e4c150855d03861d4c37582c702c205a44dc8989133609144bc81290d9e039c05d85ad0bde07cc0dc8d470e2d039e04781df0e560b9421181eb04161df404986a08177)) (q (ReplayFast.packedGroup 6 0xb2a25fc04b087212d225dc04b087212d425944b1809610e425884b598860ffa258c4a1087200442198c4304a212cc00d84b11422283c506889107d21dfc1a88353142a23f4060821902b2108425a8978896312840258295096112d61d8878c89671284025829502d227a47b38a6689630b2c7b244a1809605a4539843f16290e761ce8b8c862b00bc1d9800f171616445c083150696359a24fc0d9097212f45fb449b86820e6c1988c0b18811266678851f07560d2c6d44479837e2fc2234c28b0441116623981e109e510061fb833d0802003c1cc444b80963182217ceef12b10ce6217835d067110be1dd842f1d71104e20b83928573364429c82b9030d10462088287051a2bda208ca0d051228a2202c2b90a710e4e1d280dd07250aae1d184a70721051e1558405025a37dc2d3814686730fdc19c415b82b623640df8a8e82b707140ad420f841e32021cfc1e1073d103e7578ef486fb093c1be440d8096111c619440781963c8c6c782fb1919100620a841d06710fe6013806303be066c6828f2b180a0a742e182c7173a15c47558d57080605442db85af01b22d7a1fac0d917a90266213809887e712ac62143f1876219ba192c32518e90f9606b806517190f5606c80d312f10f161f680d7051a329c64d861f0a7a173c7628494871b060c15a838c87832b3c5828957146a2d9401382a087730a240688d6e873f093c6818c5909b90e76030806512050e561e3831a871b30c40e9821309250d7e1af851e84db07845c486be847308e417e411f84da047a1c0c5ff0c3e33921bfc06f06ce0564058437d829e077c5f6437384920a1c102436d80520d5c65287a286b30d4c003434384920a24795432d81b20ebc70e431f874a3582177c04b18010bb61e884c0808709f402181268107020c64741a984e206a2175c06103be2e942b242e986aa078c5f442a3885e003c13a82a285af008c017881e85470bb417482eb1a160a8c4518a551dbe2994222832914fe208c00b859485470bb418e82e905d610bc221844505463a7c7218e390ace0d0a151ccd10c022eb42c9802d07620334007826307c20cfc1b282d714a629c412782a312210b5e16b810c85db0ba41758d0b060a0e6c176831f05de29542228a7f065a3b7a177c2ef06b2110c1778029019a0ebc5e9835714b90bbe22184451546036c6e182ee86b300a406683af17a60d5c19684431c710cb60a78468863f246421e832c85db0c141cd82ed063e0ba4182839b05d610bc1ac8365019a003c19f83e1071a18941adc5e317250d6612382490687036c177431f99fa296a176c2ed14a50bbe222899685db0ba41758d0b085e11145328a71005e033400783af1b0a2f4c2cb8bdf0696359c72142e981ba29a417480dd14b10ba617582e901ba110c2b38a9085d3111417442eb85d603744f742eb885e342c066800f13d6110c22289f313ee279c1d7802f1c3a2f7c4f4824903c2064a174c0dd15290b6e1468c9285af091c1258a6085ab0d1c6dd42c18032006c3f142bf858200ac15f42c1858223b401087ea8583009c01282c085a31084212831a85970b2c58683ef15f10b2e1f583ed16050b0600e8802857f009400f87ee856718a407b42b188be3b4422c42af893e318a156cd53093106a610481a88553016c7b942a7805a382a151c02d1c950a8606a8f0e84ef009c5d9414384ee050a14dc0210afd0a3e0328f6284cf099c520427f81a6374a13bc0f91d4909960698b9484c7034c603426181ae386a129c0d70c4109461928d08848b019c741420d880e2772105c0610e7507ee06f83c083eb034473841bd81b2087a0dac2d302a906c60158e7e835b128c4374191841a3cc209fc069036104ce1b6844a821b0354732410b81a23b62084c0d90f75038e27b84a3098a0ae474640c589ce107c27140ad80d2327a023c0471d8d025e17e81c918c900fe62f8015009a01b40624035888a37cc27b8ed2806318745c58f430046189406680350ae618741d88591012e00fc084814d0061025e0118625019a00d402d8572807f008c31280cd006a15cc30e83b1007e00c6056832b021600c44fd80e3111d00c65c580230062033467f80c3062a0c741238097027d042e01a8625004603346ee40e3868e335a061cb8b0046042c67f40ad8046189406680350ae60ec407180ad048e377406140ad8c4a178c30e8591019a0434111813300d218942f180cd044618745c081ad16f227fa01fc0230c4a033401a85730c3a2e2c1d88591029a043401f831304960c7405680e380ca01a450740ad8396395a01fc023006a00fc06683b10c3a16440a6810d048218942b980ad1bba2822056c427088a026421a80ad00ca030e03489fe815b003c20d833e81331084275403f804603341d8861d0b22053408682410c4a00d42b98b81171633fc1238315063a00fc04b818f03ae026472b8013001e0c1407280e3060631d4213802300620c240e58421032213ac2728435095213e424a8535036a02b40ae8de101860bf414a82c08323286467b8b008133110c2228b1911962dfc0e58b00812f2e042c880970132042401f818e82172e042c8810b007e344209fc00f11fa283c05880ab039613d201ac61d0b22033401183b11716064409f8cd1006a04240a6831d062a0d5c5bf8017003200c40fa81bd06ae0d2c1848013001e) (ReplayFast.packedGroup 6 0x4c008843708660134046811505c602f424a82bd0ec21b843928f6b08361d9c56b80ff80960a540ef80fe817b004c21b843303de02f47bd42bd811a0b8c026843708660af424a829285c7004c213841f022d0456046804d002610dc219814d022e045420a841f04f612541288293057b02140258287051228cc505890d03c20d543944293810a012c1438289149509ee21b843303de1ffc61b8f01091d094602582950ec210dc2198725092a3dac04e80ff920e253c7b3896c811b023407f4215810a0a1c042804b0512261204dc09b0e5508467068e7283db10e4009841b08420e6207fc04d086e10cc0798421084e057c16f82e3092a021c028804b052a004c0088f1d0eca1d2439280ff03be0252079c05100960ffc04282950026004404387670dc2031c07783ef07da27041dc894a81df03bc1f5895f029e2742077c955029e2722063c04b052a0ffc3b38051010a031c51e8985121a03646b740c7818e240c1dc897c818f0fa41ee897b1ade2402043c051010a012c219828705123da47a58a33130a243406c824703be324400c881d04a210441d88ca080a3012c1ff8085052a2b343b382871d010136042804b052a10e40098011086e10cc19f81ed1c56106420d831b022e021c275804d00ea1d943a9828702850136043804d002210dc0f68e2b00260cfc20d8117010a02ec0284087809a004421b81ed1c56004c19f841b022e10cc18d841907c20cec0428439038638342708e7308a212541f38089018e021a028c4330096004421b8e2b06360cfc20c83e1010a0a5421c816900a207bc3ff8c37091e2f6c780845109d603cc4cb898311ea279406a82871d5205ec388405180960a5421b8433092a01440f087290e4a10441ab88ee80a3021402582950112277c14481df0e490136008843706760144077804d042a031e1a380c683b302140258ae5140a2af456889a50512168205dce91048e02ec3d540ef80a2004421b81ed1c56004c19f841b022e10cc18d841907c202140b486ff092a3b1c04380891da20f9a044c04b128a25b44ac88f3125a0a246e74051886601440448c8908b902260288011086e38ac009833f0836045c219831b083205a4077845f08ba00ec0e581d1011207fc0ec87f2811305a40e88433063610e404380890ffe3c042cc821109d60a4c05c423b887e21520f6c43700220fdc19f40b99ef21d3a042c43708660af405c81d703da02142598419092907b615e80b903ae05960088dda81730af420b804b052a02e40b28011086e0cec0b4834703a21c440948d2914d504a60e081bf118902e615e84a1087210cc1a6837f0966106c05c812909c220e40e180f3080904a6250804b025211440f68535190e13dc13d41ed88660c6c025829503da012c208830b0a0608ec3c9430b8f2a0c2c3bc4129857a00440b284370676106c1fb843306361284025843902d2123c0f7812b01560bc416e808117b613ac13d88cd0252140c3ce846d0e3d04a6009811b0f261d6c36986f300ea059c0948a1884f700ec009816904f613ec07a40b980960d3425884a102d21cd405c85030e66364413d870d02f21c82259c417057902e61bf872b069a128421c843309c202e4202c28d14310dfe20a82bc869b106415e42cb8e521cac1858726857b012c14a82bd0ece12c40b284370022128420587191b221e642818ef90f350af602582950942059420282cb057a10dc008833f02d212cc1a681d708461dbc280876d1b221c441bf89e90382284a1bfc16907da35ac5348aaf0b9a2e040b88e0e869b12cc0b282bd086e004419f84a100960a54392834d07da2abc0f081df160e0d9c49b434d8966012c14a8725069a1d940b282bd080a0b2c50889fb0762077c0f0897911fa0dfc50a44b382ca10dc00884a10962141c282840b1df2012c3d08d910e3d102e02581c11199101621b801106ba0cfa1a6c43700221eb40b242cb82ca0af4250804b052a28342088aed07da1d9a15ec4390026004421b87ad073105960b284390026369c025829507fe128415e84c30ece12cc21f88cc857b012c1ff8295141e0af41658766857b12841468a0e8477012c14a876d0eee0c2c20841ed8ec21e14281878282cb012c21c8165096a13020b2c1ed0942012c14a8433011a0ffc26184b30ece1dfc11d878d063610441a9834d06161dd402583ff0f1a0a543b384a100260af43a084050f32140c3cd84270dda0b1c0b2878901d603b435d81170da203f47b6897882cb05842ae83cf081605942c686bb01f20a5a202c04b08090af602583ff096612ec3cc82bd075212fc6c887188977012c1ff84bb0e0a115c3cb83d30bc912ee02583ff02ea12ca11dc4a10986012c14a87670476131c3a084c5057b012c29b82bd07b212ea263c04b052a1d9c59484c58f32140c20f879a8477012c14a876709420ea463a841f0f36140c3cc8d910e3212fc3a0823b0a7112fe21c822502da132422b870489771c640b687048963012c7b441ed8942012c14a84b1097612fc260808d09861dfc7b384c100960a5425084c30ece10cc128841106a60d445088a1511fa07b43c683b112f205647a741ed809610cc128841113f600bc0348011086e0eac62280d312f2048c21081ed023208640eb82410182066c0df889c89870fa41f78a108983128402582950872283c14687671886))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc2678ea10a8e11dc3b48453035a1bf411f853703ee1ce42f98f0480ef012c14a80910eca01340428439002600440b4843301f2025412387490386383404c809d0176026c139834b082e3d3475082550ece0a0417882dd184e0dac39280a90856078406083b1039a052c46d8b490e221b2403b8bf4813b070c21c8433084e0b7c270803b04a9026e008809b016102660258295010a02541238749009a004421b8099067e106c0b2809b85ba04aa04cc3650099025607c804b052a02443b2804d012a004c21b8bb7087200442198365067e0fdc20d841902ca01d409582dd09d50256025829501221d940268439002600440288f4d0732106c0b286e10256041c16e87488123012c14a841f0ede108420e80910e4a04ac17a8761012a11d409e409580960a540488725083a108409582dd0e920bcc20f876f0026004437082d3082a1d9c21b87ad009a023c04280bd15ae1a2412385b5036902460eb804d084208ba043c04b010e07845bb83ef1491021e0f08b58809b013420e809d010e0244026842506c607bc04a809904290256026808706c607bc1ae8089084a0274048804b052a02ec392809503c6077c0ec409981360214025828701310236042804b011902ee009801101d23c7204ec091009a004c077841d0099021e026841d013a0144025804d010e108c0488085052a10e40098433084a045c10880bb09d608546ff829e810f02440268013013a0144043841d01df109408b409d81120132043c04d083a012c14a804d01220274077843900263d3404340ef8026004478e841d084a03a63b280fd0dc10276026841700960a5410a87250ece077c47888e907de23da04cc09d018d024604884250099024604c8091009a0d8c0f74099812202640268085009603a407780c7013a1b6c0448085050a012c7b480c70656004421b8f4b01b2105c19e840b0e5a1c346c886290e661b146fb81470c66006c2be8c9102a103be02582950e4a077c0f18363140903a604c804d010a012c14a890d11f60a2439281e106c6241a048c099009a012c14a841701d21d9c0488901121a0fa40448f0a81230244025829501d21c9402681df01120142074c099009601340638085011210741a5801305123da4043890d146603e408d824107f205ec796409d8512077c4864091813201341a5804b0866075c0f78423091602741b48411018e10740448091048230ec61c8bea818f02140258e80813b07bc239804d0916012c21187ff082e0a5400980110dc21d9c3b7876902c20b4c063840306f603a4077869b055a140404e40c7809a075c04c834b002610740448051018e046c5f382411e562402077c4230ede07bc2398c370ffe1ebc719875f0e921074176876481d3012c235809d8a721db204cc085050e01340258295083a105c21280890eca1d9c7b686c901320d8c0f78725013a0e140748762813b1164217409980960a540428287009a105c3b380890846107406a84390866014404c8f6707da252c1b982051c262d3204cc04d01120144009801100960a540428287084a1b8420b8767083a0354077811b048208144aa83eb1e15022621c80131b4d013604c808900960274208804d010a0a244868a331416077c0258f69186a170c2e98e0f02e204fa04ec04d08663dd418d8421078e03ca04cc089050e0212026c04d086e004419f8089010a012c21983f70832106c20a87850dce0c6c3be8411012209ec24a872905261164049c3b1075e25ca026c43700220cfc044804d009610e4219841506360fdc20c841b08220244139827b092a0a4c1f3809308a213840a4825681270c2c23d82ca8123021402582950872004c21984eb023608540488753028609a43754091810a012c1d8808d850e3d2a044c04b052a1d840468011086e0cfc0488725082a1d94219831b07c2021400983f70832106c3b784951ed61b8404e89450112256407c83af0cf1024621b8011011a0cfc20c841500960a543b28013002210dc046833f08361b840b081690ffe2f6c38881ef08e6021421c84330ede09ec2ad82d30e9213ac08d810709ae35e44d489970d1606e41218090811b012c14a87610872004c0088433011a1b840498415059210643b2876f013209ec3a484eb0236041c26b8e028133024c0258419082a0ffc0098011052a02343708761086e10cc39284951ed6027411384411dfe25a2049c099083e013402582950ece1d840098011011a1b8421c843708661dbc12882d303de1ffc61b827b08e6123c3a480bd0d061a245fd85b5012603cc1cb8c7f01d603a429b87390d9217cc10640bd80960a543b380850872004c2a285470a02133c12484d30eda2b343b584fb072d024e07c8c3700960a540da80930d361ebc644814519dd0266009801100960a5404686e108720e64079811b013209ec12840998132004c21c8399011a03cc08d84df017a07bc7398c3b055d02f604c804b052a004c21c839900a21c940f0855301fd02660268013011a10e41cc80f3023609cc008804b052a1b8441c825705c20942046c04b052a1d840428439086607b4028808d05a210840af876505be1d2404c824702ce380a046c04b052a106c3b3804d03da109c3b78761087210cc088810f06361d9427587490856135c05e808d16f62dc205ec90b06a628c2046cf6707da2d32026c04b052a) (q (ReplayFast.packedGroup 6 0x28cc2da83510d121512020c043009610cc01d83170822024402881d700fe013404780850026004421b80f902b2046c1d583c9083e0efc20a808d1c560364020804504922de436f875d0eaa170c2e082c702aa141c09b8bc1175a16bc519838b043e15ec1f183d7045a0e82022c07f0086021402581250d45010603f8043010a012c37187790eea1d2c28381370492294201dc09100fe00ec0cc8329011100ee028804d002205a401d80410c6a06a40ac8c96808300ec03b8041034e0222020c07700fe0214021803b00a208240228119042a091c0eb802b0316170c2c0831d0122013400c8455008202cc2b0407780760144104832909d1011613e8f54807701fc021804d011e0214009809300ee11cc04a86d7058e00ec12082470492199c10a85b502361a2420f85470e1500ee008804d012a02ac059809300ee0c74048805103ae01fc021804b002610cc37d803b042a0e5420885c505360eac0448045022d00ee02881d700fe010c0258439086603e401581c304aa062c73a85530076170c20884e10c06021a04ac07f0086013404281590842085404e82470df501de0288043052604ac073842700ed024e028807f00860134047808502d20bc417981e905ba057417282930df61b5c03b821b048e092412186670df216c4228823f0aee1c2425784ee812312c402140898086021402582871dd5021e1d58cfe80ef1c1c38584750e010146026801100ee0144058407780ee010c044808d009a02140258051083a108c1b586db0e561cd4049841080ef01fc03b8043009a10dc21981e105260dbc249407f8086021414380c680ef01340088051016202a41b78da280a301340b28043010a10e40098011086e10cc6d0842102b2109c21282930732085404e8207067e091c028404380ee010c2a98087008610e421984eb0842012c14a876f00fe1c940438439008610cc2758749059a133c03b8473009a023c0428013002210dc3708219014a151c1de86891c5616d402882470ccd021e02184cf00ee11cc026808f00960a54009801101220b9c043876b012a107c210876f0dc201fc392854703d21a1434485b5036a03e412a82731cb63c72043c04300960a5426f80870edd02560218077086610e4276855309c10246025829501221dbc213804b052a010c048876f09be1dac20f876507a6013403b85550026004404a8255022e026405880a9090e05146c640998086133c03b8473009a012c14a8011091a12243b080ab0ed205141ba86fd0cc609aa04ac0130022012c14a86e1008602443b784df0ed6107c3b284cf00ee11cc026808f04ba09cc78e80bb012a0b3c392848d09121d843b483751ae102560aa85b10b3617ea048c043099e01dc239804d011e021402582950872004c00884330a7a156c03f872503d2021c3b584e108421b840b082d30a8e1a14344867f0aee16d40da80f904aa0974139826f0bde3c7439c822b1b7d021e03b804d00960a5403f872503d2010c2678473011e004c008803b04aa03e40ac86e105a63a5203fc53d00ee013421b8433032d010e03b84370866010c6d0804300ee0134042804b052a10e4009807f01f2070c3a484210836091c3b28cb7073201d203fc04b052a010c02680a70ec2028c34d8377011e004c008807f02023bec0ed8f1d00761bf43b58201033901fe025829500860134053874900960a5402184270ede01dc026843900260044210841b02b21d9465b83991baa135c14f8074808701dc042804b052a10e4009801108661b84021876f00fe1234172841f08321a5c3b2809510720e646ea874900ea041c124829e80ff004403b807f0099010e0088077009a010c03fc36f0161010e009801100960a54370804d011e010c0438749038603e40da85b10b3616d4169855b02c201dc0b482dd1072079c12b8ec102260bdc01d826f0dfa3c743b5873907be047c1338c6900721c44364869b00fe0732043c0130022012c14a86e105a601dc239804d011e021412584d709a606d43b2876b0b6a00ec344822f0432029420a8dd50179010e009801100960a5437082d300ee11cc026808f010a05a42a386890b6a06d40a980f901a2070c3a480fb048e041413486b314c20194117821903ae010c5c686fd02de05cc12d40778136021c03b804b052a02443b2804d010a10e400980990e9203043b784d701d2106c0ac83990ece050c4f283ed139d03a6025829501221d9404380990e92013404d80c10ede135c219831b0ec201dc0428013002205a408d86e10286265c4f289bf0cf20354032830d171a05ec0be8c7a8183012c00884270ab20b94058409b810e02440268439002210cc04c84eb084e155c09580b08133013404d81590139021e04884390866021c04c842309d502660258295010e1d2403b80910eca013400984230ede135c1b284250112014408d829e810f1094120834b00ee012c14a80910eca013404780850872004c00886e1010e108c3b782d3036a16c42da862d0d120254267854706ca0dac20b8f4d00a21d9c21581e117d600bc2de83d101b20eda04ac01319d6070a043c04b052a02443b2801300221b8403b804d011e10e416182f105e60b8416e81550ede1c942d685b50d12025420b83990ece0134025836506d60144215808703c20ebc2a28a3707de2d2204ac76f0ab60584025843902d2) (ReplayFast.packedGroup 6 0x7ce78b85d303e60a840b8893a83e724fc5be896a83e30ebc6c24121875e04820f6c44d0225079e0328f170b863c520edc02103b301940b8418b8316073e1ae851e839b11941fd8b848373006c09641b583be3b320d4c34707f637f20d3c0210fe5065e57781c1032d06761248cbc832f3924499418b831611940838193888210fc59b418b8326110c0c5412d837e392203cc12d00f1064e222843f15de159c59c41719e2e170c2e98f1502e22eea0c8c3471ac6105c6fe418b887e2cd20bac43f128505ce21f895682df10fc5954145881e0aaa07fc0dd1b3d029e2208b08814710fc582409d97622caa03fc0cf06f9001e01f844708861114025807f013a05bc0518a09140a27f450080071415028e2218447088a028c5288a49144e28ec03483e906a20784017833303e6051430540a38886111c05180a7149628dc07f8172814f05a41d78a3d014e092450840a38886111c5148321144601a429f84471452110c51181e10822175204ec04b007e111404e8a090376280a04ec04b007e11142218447014602745248a2706a200bc025806908821924526409d809600fc222844300fe028c0ba809d009610fc0b483af146905a60f0835100d200bc0b44175809600fc22381bb1441028e05189f680ff01fc01f41738882291a079c19901e505be4fc89f713de27ac00389f282d32dfc0e785ff02e2338a0b3c0d901a225f20b2c3e117f105861a88bd307360c3a0afcbfd04c505761d98daa82ab0eac7c141518c223aaa05ecd5b176900fe01f80bc82872e045c5854908c200bc5de8e0f0482075c5ff8c0d092903ee2a5865e81df078479b40b398ee126c626403f81f603bc02580b3018e00fc071c3a901c614e476540fb81de012c059803f0706309c4f480d9007e27e478f80fb13ea127c1108bc30bba12dc6b640fb93d2128c68a8142807f0bbc0a880c705de05440a3843f1442284c51f8069005e03ec01f415193e627c40f0846706960d440a8415386a203ec3058eaa82a3147c4f540ef816603bc1f980c082930ca46774147864e0c8c0524145970205c478a414381b23c7c5d1860f177e332c292413f998e396201fc5cd01b22eec0bd85648023004401f413d80221432095c0111a2504960088ece823f00445e841198022317a08bc011184104560088c708227004474741118022113a087c0111b2504260088bb8820f00446194105802231ca072c01101c904060088b90802b004400a40fd802210ea07dc1e106a2039e320847e816702cc05ec0b113cd02ce05980e713ed02ce05e80b301f6031c0258d1b01fa03fe1f48c7507520c741838341087e28841d785cb19f503f651480fd18f2207207eca1b033211f43d340fb8166031c02680c081e706fc77840b3817a03bc4fc804b13d20fa478f80b303e227aa003c351000d03be4f880ef087a27d2077c04d13dd03a61948d34818b10f44f840bd817a0314073c43f1485031605e804b018a031c00880e71a2631e421f881b147e28840cc835103c20ebc0e740e7864631d4063c4410c9503166a180c1887e28d205ec9f70146012a05dc17519a902e629f839e816727a412480d900d23c7c6238343182a0eac47c81e1196e27ca053c02f03c20d440538192816310fc50140ab946a02a621e8a38814f190c2df40a3837627c204ec1bb147d024611e8bef024e027203bc0db024d012e048804b00ee014611e83a91d19012e4f6804b18f2028c4bd89ff13da20640cc8091141e091c028804b014b004422284a309ee31cc10b845f04e20312028c9ff00a20c741918a1d076231f2051c9ed0122012c04dc011088a0ea476580e30a7214341e481ac8123024404d805113fe28c450783dd01320c9c50e409b813627b203dc07b1d91026e0488c770752012a048ca310136024204ccbc90131026e03b89ff1032008404d8a0e813b0ea41598306813727fc028809b032a3b9c2e186030132342c50e409b93fe01440c2822519f2176c5c58099143a0c8c63584471ded0266084809599ce33ea049c62319ce19da048c81913da27fc0cc802100a228c45078ee70b822eb467c822d145e31d418e87a706462872046c08902463afa044c02f075e34645e6861d063a2e0467781951dcd021e0088c6e810b092c06882a680ff10c4621405180a201de517843d14590146515804d894e310a025c441145d01160088c4a80870d0418e8f32808312b41a483a308ca3be43e5403b80fa052a009c02f00b606fc00d80d9199900460258085009a010c03f805103ae00441a5803b042a091c00983ab0cb20102009c04500fe0214021803b042a091c02880110696075c0258439002610cc18c84110cb20ec47a6808c808b01fc0428043007608541238051009a00441a581d700960c74022403b80a2013400880a70696075c03f80430096004c01d831d083a046c120804597d601061b58410807701340088051014e004c219836f083a046c16e8f1903221172008c051086600ec02082dd008a00441e48ec103f2095a008c011009a01140ac80ab0082010c025843300760c5c208809100fe004c08b8273028a20440cc8cef01110116028804105ba10cc01d82550c6a07e2020c07f0086012c219803b062e104402881d7009a023c0428011086e010410a82470e9e02e41d5841f082a3d443ae833f0eaa0b1c28381370b56))) (q (q (ReplayFast.packedGroup 6 0x4bc0988be8815b1734305813917c9021e083804102da017c017835303be02b404381370739050e230811e80bf3ad40178af901aa15941508b4d095211142208b4b00be2d241048d2d028506e62228dc682db041c0b6804101ae06e40338cc70c2618941068b9b06a2110421f863f12c625841d58ee8841b06e4033802f07d6048421f896482db0104083819702d9082618e85fd0cee0d2c1d58dd108a236620fcc43f15f507962208b5680bf11147238647005e017c2b2835703ca3aec64c8ec304820eac24b848109d507de04a8b00836b09045d4416d81ae391c2f085d3005e06d41758afb1c7e0a1c0b68220832f035c1f58dd681cf0d5c0f280e6820f065c0838172832f01040838eb5032d05d621f8174832f009c0ef824d014505d62208b62827304e47554107832e01040dc810702e9063621f844112c5041e0c68106832f342c0cb41f1887e11045a841ed84a60e6c183834104c1065e06b805f004e065c1438e00839b043c46e41b9887e25320c6c32700420afc3fc87f5079606343fe419d888e0c8c664412d88822542083c253073631aa020c215008103fe25683fd08ca003c6cb833f041210741c84041826a06a402040c1821e01fe549843d151d0106020807f13de030407f804100fe245c14380d5040a0dcc1208247152a263c0fc8e5f04a103fe020807f122e229c53b80c1008201fc0ef802700b60c9c4138017049a27ba060c04100fe29a2020c10701fe010403f80c0820f04d410a807f0082041c2328895120606fc08b8a3b04923cb2083c46514220ff408381450339041e44884ad07fa11940838211019a0e5c1048400820f12b41fe864d06720eec104839080ff04d403f40c581b2034c4c4407f8352041c03f888d020e01fc0dc812d002e204c0628c7913e906e603f81071a4904b603f810711f2077c02b812d1e72174c6be89f0825b041c03f812d039a27aa096c10700fe23e44f5888d13d20364096835f13e609dc12481ed13ed04b600b83271025041e083806f00fe04b4084863707aa06e20d4c06f035106e62328117005e01bc00d805b198e10fc70e83af148504b608381cd00fe1932083c10701b2085c08380d9019a01fc1ea88fd041a205c008c32902460042083c12d020e01fc439806103be3cdc3ef8c770752031a096c107005e01fc00d81bf00b604b42b885d30d7e241c087819d88822422083c07f020e03640e78893037223fa083c07f1a162832043c061004e077c2c3407f8706021c0f8838300fe021c03780d700821194083802f03ee0a1c0ce808d045a220c12383b11c5a088a116c287000601042328117132e2a741238f2e83ef041c017838300fe021c03780d70082019414382a11bba15c42e985e116fa088c12082430366071411788ae820f0e0c0438041039a29e408c8465087a29f41518106811b01bc0844087826a021a044cd1f1231021e116808700fe03540208465011a21d400b87ed03ee0a1c04488eb048e07fc6aa4089822e022448f41f7805e03540208465021223ac12383b106b63872046c22d00fe0354020828706e608141208247011a003c11581f684a30d5c1b68ba91e9107de4578997002e07dc417408d80fe03541438205048e0dcc020822b04a1022612483af001e048c044808d18ae0e6c15b803b060d09460848996845b11940c8822c848711946c28a9d1c2e2a62117c2ef115508b603f8041010e0a1c017822f1e2e174c5f281ff1c7d021e03f8041010e010423285671a1608b2043c24301aa01041b980868487244c1af891a810f021c254824306be2a8a121ca7f05de29ea117c05900be21d2043c465010e08b203fc07f008229ac020822f094a10f4537422f80821194117423f802e22ba117c22f023108b608b8a7e80ff11940c8807e83f30bbc548407f808229a4032822d0082119406b89111142045c53883af03f201fc5ef8cc71312341400b82411c8607dc410422f854634ba116c041039e2992101ca7d03e710f453c41f180da06a623283650549067601781f10bc6353a020c041026b11940d4404188ca010409a81171a86237c461819d11b1062e22088dc826b062c0f9804100de119408b8109026a232c4718203197904d601781f10bc6353c10b4041831607cc09a8059003601bc0178465022e01040378109045a035406789b0845b016400d85710ba6028c1508e6f16c901066958041019a37b209ac1f3031600bc00d805908ca01bc06b8cc703e2045c00d8059005e3c5c2e9806f02122c7c09a8e6f13ad08ae2328116844f180c5e08094814f2c1c08780a680830ff42568d9700820eb210cc43f16e508561fe84ad17f108460ef821083f3189430280d7012b025468c41f388ca085408b81f310f222041248cbd10f907ce232818b005e085408b801b03e6350c0fc41f388ca062c01782150036045c03281f3021e08641508e1512dd086621f8938842b01940c582150432089c06a8d431185089e232811703be3cdc1158227095a31340208c768457237c1b988c28433006c2328117087e350c1e0421588ca045c10a8218844f1f8c1b987e88433035c10b8373087e238a10bc43f118908560c581df01ae084601782a8841312b4020c3fd0412003c020420d833211e2104c3fd1b623694103c41f0f9508060bb817b17e107e649b82a112b907de62984211a6d) (ReplayFast.packedGroup 6 0x66e123819a800b009c77280050add086e031805d10f5085e5458567150d082621f8ac48403091c015817682c73a8c0b189a083f33d1c12b41f781aa11a20f5c3ef051a2e9a0f3ca5303cb10fc55841db81ba00520cdc0d10056393c0db819a839b01a4032804a837f28fc21e8a46837b269c0d8c43d134505f6013817c83572d6c21e8b52831703fc6d2417f887a293202fc92700be24520bec1df035d05de33481b71c9d00160028001049205da0bdc803002e22120bbc6b51c9d05c60028001049205dc0be8c551dcd05a645880171061059e2e185d31d11054e0c28d41030d051e0ef8bf2827b17842e9813c827f10f44d3413d851232e209cc43f130d040e2a481028133036404c412f81aa059a082c0d707a900360b5800c8207112466f40fb81aa3c4a077c0650499038621f8ade815b0d5464940a580ce035c10b40a385de29c204ecf3d0365025601081ec80f303846bb400d812a0104095809d012a01e40068041000e033403380ee813b0104003800d01ba01e404a80a31a16029400c8253013a04e2052c00d00f202540518d0b019a1104597810f165a051c2b380351661028e0518019010e040a051cd0b03da00840564095801a037405180790082029404a825d000d025604a800d088238da052c0951a1617d204ac079001a025405280fb076205a408781f681f739b474e822307d6054a052c095001a0e0c03c80a51a1603ec00c8209141903ee03c800d0082001c685802b019a09841a0830707360e241d58af50a9606b204ac00d00f2033402f80fb020a0c5430e80951a3218141cd8bdf060a06c418e817700d20992082c0fb1a16043c03c824f00562834578806703c205ec0b840fb80f2003407d83af1a1e39b207dc00d014b342c771407980f2003402081f9014a03ec082800703ca2e1c2208e62820b112c1778b4c81f707e403c8041000e342c118802f1a9e0a842ed8b8102ee3b9a052c1f900f2010405280071a1603ec017810503ca0bbc114410580ca08440b840fb964a2ec459140a583f201e40068041000e342c118802f19d2353a03cc079025e0034087804101f6195c06f800707e6029207dc12f00f200340878041000e03742b38b48814b2d645c389c680f301040978079005e043c2528c79027e05fc222810509ee029418e80fb0756335c18982ff0c0235fc7658bad044a04f46b481bc82ff00bc020885f16b2066400c81e7000d04fe020800d025e01e40178ce91a9e001a03ccd0b00f104be020800d1c82010463c813f025e001a09fc019108904be097802f021e010421f806502e22d3a097c0411a162baa053c01903320364053412181b2024a081cd0b0475029e79b85710b72170c2e985e1177a029c0bc821b036503ce06983b10125029e0bf81ab1eb10036006810300be350c00c801b014e04043f240a798ee04041d4818a801b350c0064079887e2c8a006c1030082001c02f80f3001a035408088c300f2211c0cc81eb014d01e61a48c4c801b03cc01781030082001c02f800d00f2019c2b885c30ba6048405380ef805e04ca03cc02f15f201e470a810f169501e642c8b4900ca03ba006c02f189a0054080834100aa331c2b8800d0c26174c2c1812f027e2e8c03c88db08820732097c8d315f206fc71f4079837e01e40d940f38206010400380f301aa342c57640f38082001c02f810301e608040a3812f0042214c6338862825f076c03385710ba639bc5958c67025d076e5768c67160d051e03381db0042214c7598847028e159c43341db8ae2170c2e981219e2a2df40cc884681e72c841938c670202048442c8b4901e6234a0ecc9b302e623120cec02f08de3ccc693860b063a0eac5c0824282e701ac08441338ae23c4a097cb071cde2d82090c0210056216425681728207040c09080410257084400341038082001c0958067024210fc14c8087020600840ce88548207035c081412b82420104003829900be010409784430256319c118412f808204cc21f8b23064e2d3c0ed812e8267010421f8b23028e2d3c2b38b5282430104003805f0242006c12a808702020b02090c041000e019406b8133005e331c30981d907d608b409081f705de2c7a0fbc43f161d076606b8065198e1894302802f03b22bf417781f68267010402f80070266099c221812b033a17d2133c3eb00ca035c13382690042076c64f838715e109a6685884284cf0c9c626810115e20d0445f8e21037e099a099caeb064e0c8c422813303b62bf2133cb9f0d7d09761d88d0e84ab04044604035865200d2129cd4310a509464ad843d12ad090e67786af18a5017e020805f000d05ee0bd819a845f10fc2208b1083f301040fc416d888a05b20a9c44502a508b61a88b9a84473a6c1778e9c842f15cc3098b9a8413210c0438aec83f7254421e894c82e721440fd8808817715945c0824901763b9a098c0d5041104b617c869d1c79017e6a1813102e6017c096821182f605f412d412d8262017c00c87f102620104096420d927a10f449c412d989a31dc1a0839b1a420ca463a812c8413053c6cd4201888204e20b6c4f7035a32ac2714139864e0ca463a8b2e826f10f44eb41318402017a097c44110b901ee626832900f5041e0ef8cb2815b08ec043cc4d101e31da02fc16d02e6021c0b6810700823ad402f802f06a6077c05685850142)) (q (ReplayFast.packedGroup 6 0x118c07e804107fa296c0a28cf481fb00dc0a784630616047c255844901f90c2e1fb8144823f047c11482570686306208fc037029e118c08f84a704cd053e0a783f306150c3653081bb14b50c2e185830d095a0c3e0a18036861b0c7c0a6430b863e295a0a7c0370896294c53381df06a6053c539415d81a6057217cc28701390bce1da8c2d07b50bb65e783af06960f12175c353045906761a9802903390b9e5e58036833b0ebc0ce8bd2840f0ec4653418b87fa081c0c5406780ce2e745e08f171cc22e6a172c6050c4a0b7a171c0630c910886220822085bf38ec6738d18844310fc43441b3809a2c920bcc5d30bc208840bc81b285bb31045eb833085b715c466685e11e210b4e1d18bc685a329d469e8a78859f342c1014275801e09d2155c829002e22a200dc01b05550b360328570859701bc0ed42c981ae0364506421988820862163ca83152a077454742c391aa3c0c42d42c1875e18ea15fc66b17690a0600c8280857b016c07942b780d2057a159ccaf0b7631b2151c28905450ab6220843f16e903ce01680f28557016c5f082a2855300dc53b42a7851209b2152c03714f504c61a881308547016c64e429f851a09b214dc441087e2752149c91f0376246213fc3ed051a09fa142ca7f037629e2140c01f03d909ce010802b100109c621a8c4284df0364137415180ce054202bc0571e0509be1f6828b1ac908b6691819d87363582090c3af0241065e4878057113d059612583b5007a1d3423d8c1482a30fac5cc414f971e001a098c53f07de0542083c357192503be030805b10e902e60628a6901a2263a01bc19701ba065c07480371056065c05c8a6d01de264c0038287150e041c00b88ab0202246c1a98131029e2a8c2b684ab02c9041e003828700460344543819d020e246a0cec101115609b454c410786a609c2077c03714da20ac0cb80b9150e001c52e819d12360d4c79a810715460f84077419d80460404455801705420fcc5514197806e2a4405c8a87032e08b40ce882a845b38e40188e6913e506d61f583f0813b0fac06b802300d2005c2b58f0304c2168c2e9809c82bf0ec406983e902be2f120cbc037152229b405c8a87032e067604389f2832f00dc54880b9150e20ac01189f3014a22ac0cb8993076232fc1a981011235065e1f5828700d2040448d8353032e19441fa81b50ad9029600b81ec806f02e40e680a5006e299c529802f008503be1e18f82814b00dc05c80ef014a001c5348351045a182c5c58e311c8502960778037014a067453442178c0a184c26d419d80d2294c017821700d20672052c0a501de209c011806906a2192403f4151851a054211fc23f105d029607780370149093e1d78160842f26240628240814b20840118351014a24446458a6a814b040445089e9002e0292077c0b914ce00de01b80ef00d2085c1278042842f03bc034803701be085c139810104dd09ce06f83a5024603c2137c04304bb00a4017890e842f01a416b8042833f2a6c0dd8aa480870e941838043060903be05c803701de295a0a6ca8d06862a2a077c04b07e6085a01bc0b9029a2a0c52c835103c200dc4c7824704ba2fac2e1831d173a1a046ab4037829a02e4541806914b2067407c814d14b202e4541882701de245c13781e1005e01a41a88c3504e2170c2e986471e523adc3d18483006e25cc60440ef83c200bc13980ef000d06766268341033905360a6819f017209f6043800684f72e1c003419f829a02e452b8a850096085c21e80351511053606c827b00d20b5c120819f05ae09ec05c814c84830ec40b0419f930e345c4c8414d81f201a41a880d902c20eac1388007050e0fac328856d033e09040a68e9f023509ee05c883714ae209454281e104f6263412383b10b8a10f418e8c75151109ee06c81e104f624541ab8d5d151610f404d8a8884f7012c143826d02e6229205ac1e3016a027c13bcc030b0a17fc30584da84e7005c0b988a684e301a42e48bfd1a7d00ce019809e84df0354003426d80b6093400b8be084cb0a24126c05b1ca908ee00b8093875e024a073c39b178d02e607380b914ba29b4020802f0cba0ea402680e3068e31dc5488aa3115620ac06c83af00b6005c04940b981ce02e4529865d075231d4026834718ee0c7452c889f103e036402d8023002e099433b8987075e026c53040b981ce010405c8a73153e010432e80e3068e2aa44588249038a09b205cc1e1008200bc073823b0512197407183a9009a0d1c63b80b901b216f412488af13ee20bc00b80ee847707840208a6b0cba038c63a804d068e29c418e8a69114233ec6518d7c81cf08ec114804104ce039c60b826701ce010401781f5052a093414481e10082036c008826b00fe0364138826f00da0d1c5e3817303de362c29a87b501da12e43d9427183c2016c5c6843d002e20a2137c43d115109ae1fb8269877e0e4a073c1e1008200bc55381f5132a38d4008882d13ea159c5be80ef154a173400b844501ce22b40b9891c84cf29bc21e8a6a84bb07845bc4253887a296a05cca9114b227bc54a8041152e094c05c8917011a263a12bca9d087a2a9212ac1cb178e0c7479f40b9876a02e2129c35705b5093e0178e4c849b10f44c8424397ca2e0c794423b953210f45504231868e3432114ccf514b502ee010806902e202ea111c2890401) (ReplayFast.packedGroup 6 0x34411141a7887a273209dc15b1a1604ec08281cd034e012c146843d15fe08044e241a7834e057c21e8981197626da0d3c069087a2bcc4de80d9044504ee685815b087a2d0c4f18b5d149e04ec58e415b82b6020c0818173087a28e446e81eb1695057601781a682b7342c0a4815b02ba04240b98055087a0de40e8804b15fe2c9446b885d1e063a120e8c3e903a20a2465d8ba71131074650b884d11922bcc146809c82bb10f44a8893d197624220adc0bd087a2d7465d8a4e824b0ebc6874103887a256a064c43d12e1031606c80d7143502e602f8d0b018a01bc08480c90172056c54b82a914ee04940818a9482b7017c037810918ea0c741d48bc701c631dc139815b006e37e4231844307c2098c4ba899905da265a0adca8114ca228c1538822819334ec0628d0b00be01bc0848cdd006e37e416a846308860d9c20c849503ae35341c0843d0b9e35f445640c59a16032410183a900be038c63b80c5152a29dc0818173000e309c1ff81d102b60a3414a87b0820731d418e898f14d20a2408140c598ea0c740628a8b14ea33ec1d78601177e329c02540c58cba0d0463a831d00be0fa40ae802f04c603140b98007198a09841d7823e818b19741a080c5132e333c661415d87d2017c53f8ba30c1e184c5df857502ba262c0b980070b3231b2101ca9715022a340718aa9075e343c4fc40c99a1603f410e80c901b6080a064cd3b00be0404003808701ae10f408a8a7d115a008c06442039a7610f453e82b7132906e621e8b24800b023c002805e831b10f45a5411f887a2d5a064c0170191020e21e8b6e80a731346fa808300a500160c6800503be009c0ff8d0b023e06e41a18289035e10f406c8b6c83ff0ea463a8661047a115c15c84cc831b014400281df004e063468581b9051206bc21e80d501b228e20dcc1b903ab10f458441b983be023c0ce816d087a2bfc1bc80ed119207146be8bf11c92173c0ca80170702060c42681d5136d03b60368347178e36040768d8a833b10f4579418d80a2047e0ef8027017a10f45b780d9035e0a1c52740bd887a2c72002c1b3031a01840ce8d0b017a2bb40028b30817b06cc0c6819d1a1606e40ef806107d207fc0028289027a1f743ed80bd173a2f0408f41ff80c206cc0c6819d1a1606e41f481df004e2fcc0ff41b980c22d140028af6833b06cc028819d00a206cc0c681df00c206e424c83e903fe0a2409e80bd173a2f043ec87d7023d07fe5798411017906e66858af7197628a20d9c1df032f009c10b8bdf0aea063c1198ce0831b06340d981971a162bb41a18b30836701440cb819d9a161f320cbcd0b059105260d28148831b06346858b32831b03646858af682db061c0c281b7032a2fc20b4cd0b036504561108cb0820700b41794089831a022207ec2ad183103be10c8256814f068c792407f81b63172031c023014d017e031807f00be013448b405f80c603f44898037121e03bc020805f08c201fc08a829281df01fc031892101fa244c01b890f0cba040c48a8125068e247c07781ff1222092406c8d44820701fc63a831d0cba0d04031892101fa244c12e83e91746182c5c58e3b01c6247a07ecd1b00ff0224031c0fd00c601fc0818a7680ff05b4031807f14aa05a40cb8a5708ca10320cbca5b061a0bbc69e8a5c82db01fc531806314aa05a40b68a57032e294c144865d064a0d1c40f8a5b113e0074136419780fe053a0b6ca6300c20fa4257865d0752294c1a080d905120cc45e2860f175a19b4292863d0a16135c74b416980fe08a20a7c0d713cd01fe081807f00c6053c0b48a7b00820b420b4c063020601fc087814f829e29ec5408a6503ea0d0c4c5809b14fd053e5328a810f8e1f2425781df05120d0c5f28a7f0ba62e745e0811f024a29d208fc0d907d23ab45d18c411b560d3c20483cf0bad040e68d807e81670fa405940bd817a2f9203fcd0b0406018e07e803700fe018c0878a5914d22a5c014810315060d4c1714103806e04941a18a9480c7040c529810300fe018c08f80d9006e118408a814e80c7040c5318a53023e0d4c03183e90666183c081835900fe12bc74b80d91a460e6c1448524823f040c529810300fe047c5308a57005203641d7803708c63b5444f81970126005c096cc79103d047e01b812514ad040e03f8103029a04b408f812d14e6018c1a983e90666182c5c58b810ee60c740dc81951e5104b61a980d9025a05a40ef8d5c82d3018c1a9822d155104b62518353006e045461a85c303be3ca40b68195090a37c2081c12d0082299c096804100fe129401b846101b2040c54582491dca08142e185c105062f0432d82c0820704b403f81df094a00dc224854909ee05b4271834b02050536252830e825b01fc071812d14ce00dc221802908c629cc53882ed13d104b603f80e3029a036401b8bcb025a089c2e18ee4825b2aa41dc8ea9132e08fc008c0db002101fe07e807f025a08a20a7c19d14c105161778036825b099c06c812d008200dc1778c13033a095a096c0fd00fe099c0968061183203641758c12825b08a413380d905ce051455388ad07723aa41448017132a090c4168e35032a048c0968e50828b099c0a2843d18320ee44c88e5d0021051606c843d028a3aa460c414582d20ee472e88a91322005c0088828823f29cc1ac8a7081fb01341678037029e)))) (q (q (ReplayFast.packedGroup 6 0x68c08b84fd07f600bc112823719b6018c17a855103a636cc3e581830506047416c8431032a115424880830bfe180430285cf175a2f7c0c7808903be21e4126893881133d64773845916d5020e0178cff06220eac1a5842880ef054c07b807701e900ee23280130346045c27e83fb00a600ec29d83fb08ca018c2a88db30f96047421882b106c61252031c29105fa14840d08183042610c422d403b85e208dc15a83d9014e3e3428e84310a9e0ac2009c4a518ea04443304005800a03740318101000a34341a083f3009a342c01d83bf07260f8400980c9010601a419886130aea104421e8be5128d020e0028d0d00c60d1c0444013800a004c1d283051a1a018c01d83bf07260f841a3831d06820134059806918920cc43078613175a15d40418301041902ce0258c1d01030354143817d03f501f668681870c522eba031c00507e6018c03e8c430862013420380b280c70014031808100e2076a061c1b9164502f60ce8aee8177289421e8a208173091432281f68113342c591843d02d1020e484843d120902061d280dd01e2020c135812680c7014c009c005009a01f400982cb074a02240b980dd00c60bdc1f98007060e36241a08081017202f420e8421017502f6002807d00260b2c1d2804d011205cc06e806305ee0fcc1838d89010202e41a080070726104c20d80bb815e075c07e8c13048a184c2ba8d6a81730b2c003804d0176107421080b881770b2c003804d0726104c20d80b9815e075c1178c2b043102ce1d280dd01e2020c0938159077e046c20981f8811300141d2830700260b2c1a4408385ee03c40a5827901e901f607480048027001402683a5007609ac009403b874a31dc18380dd03b600ec6c4807d069100ee1d28c77060e09c406e819101e2049c14b82f700762eba031c04d074a037409386aa8027017c68581f100be02246b0819280232bec5a8885b1646270c06c83b101790016009816b000a0042009c0b31a16020c06180630652360463a82ad088205d411781930512004c4704063818602cc685808301760ea463a80e3178e0c74031816f160a2d9c4308b6511b200bc0cc8ee717060a8a031c0631092215443587e7005e05c402d812080c700840cc8019018a02e403187a700b6238a05ccb15025202e45f880db023224e2062caef1676233c06c828900b60b6a05dcd0b010604540ba822f0326006414c80c6816702ec1948c750106030c07e822f088205d406c8b5100d202ca05dcd0b0106031463a80e3063a10fc05d8b65160a21840b88021054228d205dc0bb01da216c57d8b5303321e9a076c02f00d203b4424886b02e20482076c02f003207b400340bb95de21545918b3901b202ea064caef12862cec1a18b38818b342c062808280f701ec08440c582ea10fc0c98115088200bc00c8b5103da031a061c43f010502f612380c30bb6187410f84bd1b710276017816706a2180c5ce8d311aad00ae1f4813d173a2f0416e40279096231c57e80a514290046008809d1a16009c5b38b05139603440fa822316c2016c5e588d8804f009c017802b031a02e406c82891dae02f40ea805b00ca225a05ecbcb068e07ac4e940b9909226cc1c085cf021623145e58b0f1c3e284a015c02f162a27641d88cd7068e239402d818d01e5009e59d89bb15de00ac069824703ea0ee431e8b3512862eb416a818d119e21542b58a208023027406d811900222d9c4ab8b05004e077c14481af01aa28d2008c09d01b6046468580b9020600bc466801101b202640d7817d017a25940eb846308860d8c2a984948023036c08c80111272212450981df02da0f940768017118902e604e80db023202e204ec0c51a1602740648b4716ce2c144e5806903a103264668e77020a032409d81b3040204f44e18cb512fd075606c80f3044604f44058f03110d03ce4ec886d11ca005c07941b395f62c5415b89b2813b03e40a4810902e60154466809d168e2c145958861146a236474280d500b90276064813b013a036409e815d19760b0a0aec81b1e06225a04ecafb1092076404e8a1282772d5458a8cbb1489031668580c5168e255c0d98b2a8207250c577828901b205f2064cb23144232ec57740c59a16233406280c915f625341ee817c819306cc49c8cbb120903164a182c902fa2bba05ec1af02fa096205cc8cd16ce2c544b380c502f9025654282ab012a20a2041c05f000a342c041806f153e2a3c53c8109006e2644231836708860ec41e289f081070014041805f1a162a3c53c8a85005e01a40af899102e6001c04382ab03d9020e54f8005800a02e40ff813b019202f4041806f0212063468587cd005e0754144843d139a219406881f504da2da416a88dc817b01bc084818d1a1607fc05e843d020603640ae802f01b20a2476b8203040a373c10083e100b637e44734205901a09b4444420397960d1c4ed81eb8762335a0aec9bd10ae0a2401581f504da2cf416a88d082072bcc4db884d0702173c08188c90217005c15e410397962c5c70f8a16817b07fc05e80d9087a2d0c4f1810b10e103260ff810300a607fc09d80c91a1610f40ae89470ff624f406c82891dae09b44b48bcb10fd069e10d8f0310f506360d283290d6d042e1d882470186176c30e810b17b233920adc43d128d017602e8f028277056c09d8083034e063403481d503a3) (q (ReplayFast.packedGroup 6 0x11e6858abf06ae078c5c78a06803b023c574818d107e0074062805d010206dc0c18047018d031600b88bb15b634f40598bc7140e0e6c7588ebc8183030456d40c38186085411883a515d22b6c45d8a07018a0a7c63b883e818f22ec0e28ada818b033c4d380c501be030c10a8231074a03c45748adb1176048c14f883e818b035455a40c39a162afc014802d010602344d340c1887e297a05ec44104a502e60e08f5c816702cc05c40a9958a028c05440bb859a3a1205ccac9087a2b12059c0a30412295a055c4f7088a139c17081ac815310f456440a7806e2952041c08304be017c051c07103fd028602d8017003e00e2041c08312550276011809281370fec1b18e98812b008c04a4099888600fa04bc43d140500ae03480d90055025600e892480a3014406a80d9140101464fd80d7155d009e01389a2804b009408c88ec804f04e44cd8135004e2684442805b08ca022406c8051022e022e18488ed004a26844d4809300a605ea028c0bf130e022c4d481b100a2269a045c0bf130e268c0d489ab012a2214045813e812b0a24044805b038a04f42388f03044a3dc2045c089068e360416988031342008c6fd40899a16267201ac06b006a10fc41d80190046280c03cc065026501760308d4a806b01ec01a825f020231dc1948078806b01ac1f9805d18ee00d46c0839b0536370c5678c8b1585009601480251339020e21e892e81032b246ec8ae880ef1104036c43f15b501ae21f8aba80bb10fc56c404780da0d1c0e580470115003611a81c9001a061c0d08238809f08941a080b88083068427e82ae805f00bc26c403b834a37d419482b51906013a01cc2891a0e32a4666402781fe3c34256818a80270d841624011874e2fbc3308011094e060415d8538802303741d38f6e801b07240c14005800a350c002800d002600446858a65000a01040068d0b14ea009c15282ef0509009e002800d1a16010453a8a79004e06ec53e8a7f013609ec4c54027800a00340f940139a16004c0028071002202f2009cd0b002600140388011004e06a401c803b1e6a02ea01dc15b128500e65a0843d1671004e002822b0025009e00280710022030c05d8cbb004d004e002801100e2004c6858027965e10f45954013802632ec00280710022342c05d4013800a01c40088d0b018500460098011000a00340208a67006e29ac0dd80a280270014038801100262c2421e8b048027001400981a9004e00140388011183a00e45898125142500e60ee843d1635009e002822b000a0bbc002801100e23074034809d162e10f45874011800a003400880370182009c00880050082003401b8007021e01040068c1307d63b840774027800a00340a280118026009c0358005100a009c0098173000a01c4008807702c6073404080aa80230014009802700e20bbc00881cd007100467be800505de01c40b981cd002232ec04e81be80230364184804b00220a1c76b811e804f0014006802700e2053201cc039013a020a013c005004e0104003803b0082003402e82c70112021c6084089887a025202ec19f151100ee002800d0289009e009803b00ba01bc0848077004e004c037810902c601940404077825e026403b8099050e01940408201026e0622040c28701aa00bc0bb405d80760204044805d004f02a4013405d81aa3a140c68097087a237402e8864812f236402e88608113026465d8076810300e404c81aa80770014115800505de073401d809d0102020e5b0843d16d1020665d818d01b206fc017816703c2303c0ae403b809603541438ed7023e2d3a01ccb4b087a2d1a009c005001a017c029803b000a003402f8013005e04d401c808300c2051c0404083926e23f449f8125126902060028013026a00ec006805f03be065c60e4039800a004c09a803b001a017c017830905de01440f783711b6a00e449b88fd127624d465a81cd02cd00e6017806103be05b460e8d61042e03ac13b8bdf0aea1e9404f8f291d1200e4425403b800a003402f803b00e31294031c3a919a500ee0028013026a003402f807100c6022401d8cbb04a1018e002808100c6316a040c09900c601de0bf802680e30014006805f05de1114089807104a200ec65d89071a2e2412038c005001a017c009807100c602aa038c309000a003402f82ef088a044c1b881ef099e068c01780d9007607340ef816d02fa0d4c13b819b046e02844b980970a9a1ee2013ca43013228d2009c027002601c40e68005001a017c029802f0102020c03b893710f21fc405288fc8107012c57c884511822c0406b823a80ef01dc0b64081804e004c0388005001a017c029802f0102022406a8e851cfa020c301894b05be254a044c90b0132240a041c0d51d0a32ec0d387f6810305b4031804b00ef03946b0406381aa0a1c0be403b8102012a013c0050026003402f82ef00760c740e68053005e0c240318db50622180c0b38027160d018e002800d00be00ec031823700260bbc0288071034601dc072830680ef089422284a9063a003402f83411c46336c03b81b70306115c0d08d5f05f901de12d804b1e4e31244834063888a061c0c2820f19e6115c2a5865f082a147201dc3030692004e002800d00be00ec1fd84650026014c0d18063030e061403b8cc1041e0bfc28e84231bc5018e002800d00be00ec18e84650026) (ReplayFast.packedGroup 6 0x140198077006d00ce0058149000a002c019804380c2016c032808302e6223a019cd43000a0024007813d0c06162402180831e72012c7818033117208c41d28d61016500ce014835703c600cc6c3404b851220f408383f31081010e002800f001602341f980b30086205442081311079010e002800b011a02cc0b98009027a008c781807c805f015400a400b800a00bc021800b0096010402f404b8172026c2ef8094801700bc0058215001d002e021802f0016002402680c3087a063445b80a11075010e118802f800a00bc685804f157500be026802f009601a4002801d001600b421e8071000a010c56c407d808622e2038c069000a007421e800b0012112c007813d0c060e941f9808e80970014038402f800a02ca008c04100a5002e002804d0379002600480d101aa34340ed833704d200144bb400981aa012c00280d101aa25dc05480b501aa002c0048d43002200140d18d0d00fa0fcc1d280431a6a0d0411b8c77140a0c74017832f18920bf41a5808303d205cc0ab80cb015d02d600280d51a1627f2054c0d5015200144f340a981aa026e00280b0812b013400e4089800a294a042c10f002101d6177800e80e302f400e4025804600f43f0400d801a0092022c00d0089016600680f08083003408c403d801a040200ac00d002900c6220843f003a0134567402f85f60102010c309005d007e010809480370014054400f801e028c7a2400f95be10fc531400d807a003406680050036007c22282ef022602cc02c802d001e28140e68240801f003401e8059076200b4002801b003e111408980b305de003c7348151006220f202cc0050036007c22281130166003c685803d017e003441a89fd050232ec52a401f801e006c6858005007a02fc1c1800d01f201d40388835158227f400f824b010a02cc2328275116a01642b580170a1e164c5d6810c810b0014685807115762b0401e838303ba006a038c01b1a16001401e80bf001a021400e810f00e231d4053831d19a210fc30180fb1405021601e8005001a02240188db9010a022e21e8adc810b0e6c182831d017e003425e808481130014045800f865231d4002801d0882063400d8d0b000a00f400780a713ce026c043c0870165006e6858005003602d40448a55031a20d2044c00501820074044818d0179022605a80050182007404480bf007a003440a883b040e0a2c1f682bf0c3d02d600280c1003a022401e800d016a00c41038096816b0314006801f019a0014060801d0112342c05f803d13fa0a2c1f68abb085a149c05a856b17ee02cc07388b48183003407c80c701820316044801b1a16001401e800d14aa029c01880c4818f006c002812d001a03e40604089801a001400d8a6301f2068c0448f44818b003401e83b1000a03340078dab071e02cc1f083631ba9006e685800500d60314006802d019a02fc144801b000a031c05980c9019f10fc45b40c9807a095400640c7807a0034034815f018b001407040c1846a022205fc091000a079a048c00500da2ac2045c43d107501e621e88b6807b0374685803d01220014733800d019a2ae40168063842201e201ec091000a399c143800d01f200f414a806303863a8c68583cd00ea1ef2031c00514b2018c02e801c80c700142518062807b342c0028e67012229647428603050e019400680f9019a022c05f8ea315aa01d460a81650c6200f40eb8ad1069614f42218461092902fe00284a900c72b3c21e8063003902460028aae8117001455c40899db60242006c0db0019009e17d82f703a636b2006c00d001e076a006c005015602fc4c3800d133e268465d8e6a801b003400289a2801b10f4013846304ea0d7c00680cd018200144cd8089003a2214026810f134201d44d5805b011604f43388df8818310fc0028986804f003c0ed80ab001a009c00289a1134a26ac04489a904de39aa055c0051335009e0028026801b003c0ed822b0182001405589871a1626744d0899b1346221413a83471efa10d40178cd7075610f4006801c818300140558987019a01cc4cd8d0b007626744d589a3100600bc15340ab800a02fa006c0ab001902d627f843d157e004455c8cb50ba62fbc0db8e1880ef013403b40ad887a2aea047cd1d15b9013e026804e8103008c0348351016900be017802d1a0101fe567806d887a028c00e405d887a2b3a027c43d003b281c0368a5f00262b8400e80b306be2f2c0618abf1176031c569804f15d2011c040404f81ae01941f68c6d05660a3c2e9839b02822f047818207107e01fc4d3401d80da297c0278ad3196a0072027c05d009e2ba202ec01308962b82027c0c3016601b452f8d0d00fa013c55a40479176005c02d802300262b84023844b15a5011e0098ae105de2b9c02e80928027030402380130103063441f4013802602045698a07156a019402e8cbb1d0a02cc7818135117502066a1801395d2004c56980c30166342c55f8a0702620fcc5734013802602cc574802b1569011e6858abe803b3a1455a4013803a020c0378109134e011c5748013156a2b6c55f802d07620e0466b85cf068e099445d404795ce0074041806f15d204244d3827f140d007600e804715a6017606c8ab4808f00740668ae9018602cc02e8d0b157e0ba4056836d07c20554573401d95d200745698047018602ca02ec2891569))) (q (q (ReplayFast.packedGroup 5 0x544428803000a02344d18001015600b4153822b001d005600180a3000a007421e8009000a20ec45b810b159d000e02f804100120004002805f1a16029c1778a630066296422280b304fa0adc40f8987007e05cc014889e8003000468580328003000c00a818d0001005600480050146007402e80d90121000e0048003000a053c52c400380020014004803700be010404c808714b100060028009002a0b5c02f80030002007c52c8a61004602cc231806f065a37744f34023801229640348120802b00240018001003e001403f80050612005400280231082009c5e580b300622822013c005117a016c01c800f021e022c0234023800a024c03480610036020c16a803c803f0024184800501122abc4198ab70046024c172806900b6007c013801a8003000400bc09101110006001802b000a002402f800114b2298440f82e5002e178c44f817313ce261c1258b928057001401d8005002e002c01a8005179602cc0158cbb001e043c00e8005012d000e0048037000a00bc048807f000a000c01dc06d1075000e0018001000a005c01d80a3009900ee00282e51bf615d42f18301140a093c00d8347006b01b445b402f8012001401a8aaf10662adc017809c806b001418480a3003a00ec02180159b7a008c00a8083102a01bc01a404381760014051801d00762054504809d1bf600f41a381cc807b0014051801d0126016c03c403b8012001402e4035997602ca018c0671d0900b6004800500a100a601180a48033001403640079a16001a006cdef17fa082a003c1e5000e00c4059800d01b2018c058400d806600a40168083011a0032003c031065605ac0198019006a00040248006806b00ec067801902d60cac0958019006601a40218571087e05e42208289003a003c2528143024200d456e40198076010c01988b313f60fac01e80831bae06d400c899b00f620ca021c00900a100ee019816b007610fc021404980ce03ea021c32b04fa20ea01dc1e5065605ac17c800680670014019806b14a9007e041801f1b3900ce002806d1575009e16a88b2802700ac03a400b800a01fc004c00500ee002402f80050026310c13883a51a1a10c4182800b016608c40ed802700b20cdc19a8393071a01241df81268017002402f80050026021400e80831a160c7c0564009800a0024027807714b5002602580130066021400e843d0026112c007800b0012342c55d88b7008600ec02a813c809700140258032809b022c00e4033809e2ac2009c071006600140328ab1009a004a038cd0b00e2001455e4071809a00146858abb002710f40094065800a2aca02acf031075012e0b9800a8067) (ReplayFast.packedGroup 3 0x4c558400d800600440028053107601cc004801b1a1600cc041827706a636f4005806903de0dc456c800d03c606dc04f818303fa02dc76887b7093a194c32a86170bb2071c14e8be705d20f8c1a240118006002400d8d0b0066001404180530002002c00f801d087a005c00980030012006c002883b116e020456c400b8016000a004c1cf00060044002801f003a011400a808300660084007843d001201840018005156220ec45b8acf01b2015c09e40218456000200fc0a3000500560198015003e000c5e381cb07360c74729800a803f00240018bc70736001409a800f011a26840558e8b12ed00560468021000a)) (q (ReplayFast.packedGroup 2 0x140008d0b006600340098011002a01cc0b9802513460ec406982b7001e12a40a1816115b1005600980111a1600cc00580030012006c0028015107600a445b4015802a00144fd40158006001400580110012006c65d8a028027063400140118032000a006c003000a01b400180050016002400d8001001a) (ReplayFast.packedGroup 0 0x280070016000c004801b00d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26149 : (runProg 6 (evenMask 217) (s26149,get4 s26149 0) p26149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h77 h83 h85 h89 h98 h110 h111 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1218 32),(R (R Z7416 u77 77) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2349 48),Z3647⟩,⟨⟨Z288,Z6899,Z288,Z288⟩,⟨(R u96 Z1458 96),Z7538,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2812 u51 51),Z3881⟩,⟨⟨Z524,(R Z7074 u77 77),Z524,Z524⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7710 u89 89),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z3108,Z4282⟩,⟨⟨Z920,(R Z7304 u77 77),Z920,Z920⟩,(R u48 Z2050 48),Z3357,Z4634⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6795 u89 89),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R (R Z7456 u77 77) u118 118),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 (R u111 Z2434 111) 112),Z3703⟩,⟨⟨Z326,(R Z6948 u89 89),Z326,Z326⟩,⟨(R u32 Z1523 32),Z7561,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4026⟩,⟨⟨(R Z591 u10 10),Z7094,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1843 u52 52),Z7769,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3156,Z4370⟩,⟨⟨(R u116 Z1028 116),(R Z7325 u83 83),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R Z2162 u10 10) u34 34),Z3445,Z4730⟩⟩,⟨⟨⟨Z164,(R Z6816 u83 83),Z164,Z164⟩,⟨Z1360,(R (R Z7480 u77 77) u118 118),Z1360,Z1360⟩,(R u50 (R u49 Z2531 49) 50),Z3820⟩,⟨⟨Z380,(R Z6984 u89 89),Z380,Z380⟩,⟨Z1570,(R Z7603 u83 83),Z1570,Z1570⟩,Z2985,Z4118⟩,⟨⟨Z671,Z7138,Z671,Z671⟩,⟨Z1924,Z7794,Z1924,Z1924⟩,Z3233,Z4450⟩,⟨⟨(R u21 Z1102 21),Z7370,(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2230,Z3503,Z6153⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z6864 u118 118),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1418 32),(R Z7499 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2718 113),Z3861⟩,⟨⟨(R u74 Z489 74),(R Z7028 u118 118),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1605 96),(R Z7627 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3046,Z4210⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7163 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2016,(R Z7823 u118 118),Z2016,Z2016⟩,(R u48 (R u32 Z3284 32) 48),Z4522⟩,⟨⟨(R u21 Z1161 21),Z7395,(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2295,Z3560,(R Z6718 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6771,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z1232 96),(R (R Z7421 u77 77) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2359 48),Z3660⟩,⟨⟨(R Z295 u66 66),Z6929,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u21 Z1484 21),Z7543,(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2822,Z3885⟩,⟨⟨Z534,(R Z7079 u77 77),Z534,Z534⟩,⟨Z1765,(R Z7715 u89 89),Z1765,Z1765⟩,(R (R Z3130 u53 53) u57 57),Z4302⟩,⟨⟨Z941,(R Z7309 u89 89),Z941,Z941⟩,(R Z2105 u33 33),Z3388,Z4654⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6801 u118 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1312,(R Z7460 u77 77),Z1312,Z1312⟩,(R u111 Z2453 111),Z3708⟩,⟨⟨(R Z347 u67 67),(R Z6954 u118 118),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1534 32),Z7566,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2930 113),Z4058⟩,⟨⟨Z621,(R Z7100 u83 83),Z621,Z621⟩,⟨(R u116 (R u98 Z1860 98) 116),Z7775,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z3179,Z4390⟩,⟨⟨(R Z1036 u83 83),(R Z7330 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R u98 (R u74 Z2182 74) 98),Z3452,Z4985⟩⟩,⟨⟨⟨Z187,(R (R Z6834 u89 89) u118 118),Z187,Z187⟩,⟨Z1375,(R Z7484 u77 77),Z1375,Z1375⟩,(R u113 Z2612 113),Z3825⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z6989 u89 89),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1576 32),(R Z7609 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2996 u114 114),Z4146⟩,⟨⟨(R Z697 u10 10),Z7143,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7799,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3248,Z4470⟩,⟨⟨Z1133,Z7376,Z1133,Z1133⟩,(R u111 Z2234 111),Z3512,Z6367⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R Z6875 u118 118),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1426 32),(R Z7515 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u50 Z2747 50),Z3868⟩,⟨⟨(R u74 Z498 74),(R Z7053 u77 77),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1630 32),(R Z7631 u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z3050,Z4226⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7167,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u111 Z2020 111),Z7827,(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3321,Z4538⟩,⟨⟨Z1194,(R (R Z7400 u77 77) u89 89),Z1194,Z1194⟩,Z2312,Z3575,Z6729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1241 96),(R (R Z7437 u77 77) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2363 48),Z3668⟩,⟨⟨Z308,(R (R Z6935 u77 77) u89 89),Z308,Z308⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z7548,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2835,Z3986⟩,⟨⟨Z545,(R Z7084 u89 89),Z545,Z545⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7724 u89 89) u118 118),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3134,Z4326⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7315 u118 118),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R Z2130 u97 97),Z3424,Z4682⟩⟩,⟨⟨⟨Z141,Z6805,Z141,Z141⟩,⟨(R Z1333 u10 10),(R Z7466 u77 77),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u113 Z2512 113),Z3735⟩,⟨⟨(R Z352 u67 67),Z6958,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1548 96),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2958,Z4074⟩,⟨⟨Z631,(R Z7105 u83 83),Z631,Z631⟩,⟨(R (R Z1896 u33 33) u53 53),Z7780,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3184,Z4410⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7346 u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2204,Z3463,Z5459⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6848,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1383,(R Z7488 u77 77),Z1383,Z1383⟩,(R u116 Z2671 116),Z3830⟩,⟨⟨(R u1 Z420 1),Z7006,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1581 32),(R Z7614 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z3005,Z4170⟩,⟨⟨(R Z747 u47 47),Z7149,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1989,(R Z7809 u118 118),Z1989,Z1989⟩,(R u111 Z3253 111),Z4486⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7382,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u48 Z2247 48),Z3522,(R Z6433 u83 83)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z6882,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1444 96),(R Z7520 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2754,Z3872⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z7060,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1643 96),(R Z7701 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3075,Z4242⟩,⟨⟨(R u50 Z896 50),Z7171,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z2026 u104 104),Z7832,(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3326,Z4558⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7406 u77 77) u118 118),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R Z2316 u47 47),Z3615,(R Z6737 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6785 u77 77),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1247 96),(R (R Z7442 u77 77) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u111 Z2430 111) 112),Z3680⟩,⟨⟨Z316,(R Z6943 u77 77),Z316,Z316⟩,⟨Z1519,(R Z7557 u118 118),Z1519,Z1519⟩,Z2864,Z4002⟩,⟨⟨(R Z562 u67 67),(R Z7090 u118 118),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7728 u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z3152,Z4350⟩,⟨⟨Z992,Z7319,Z992,Z992⟩,(R Z2135 u97 97),Z3432,Z4702⟩⟩,⟨⟨⟨Z158,(R Z6811 u83 83),Z158,Z158⟩,⟨Z1351,(R Z7471 u77 77),Z1351,Z1351⟩,(R u113 Z2519 113),Z3759⟩,⟨⟨Z374,(R Z6967 u83 83),Z374,Z374⟩,⟨(R u96 Z1558 96),(R Z7598 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u50 Z2964 50),Z4098⟩,⟨⟨Z637,(R (R Z7123 u89 89) u118 118),Z637,Z637⟩,⟨(R Z1918 u97 97),(R Z7789 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4426⟩,⟨⟨(R u21 Z1096 21),(R Z7351 u89 89),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R Z2214 u47 47),Z3495,Z5565⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6856,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7494 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u116 (R Z2675 u114 114) 116),Z3854⟩,⟨⟨(R u1 Z426 1),(R Z7017 u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1601 96),(R (R Z7623 u83 83) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z3021 u51 51) u57 57),Z4194⟩,⟨⟨(R u111 Z768 111),Z7154,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R Z2001 u47 47),Z7813,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z3259 u128 128),Z4502⟩,⟨⟨(R u21 Z1149 21),(R Z7391 u118 118),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 Z2254 48),Z3534,Z6591⟩⟩,⟨⟨⟨Z272,(R Z6890 u89 89),Z272,Z272⟩,⟨(R u96 Z1451 96),(R Z7534 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2797,Z3876⟩,⟨⟨Z512,(R Z7068 u77 77),Z512,Z512⟩,⟨(R u96 Z1649 96),(R Z7705 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u116 Z3087 116),Z4262⟩,⟨⟨(R u50 Z901 50),(R (R Z7296 u77 77) u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,(R u48 Z2041 48),Z3335,Z4586⟩,⟨⟨(R u32 Z1210 32),(R Z7410 u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u111 Z2333 111),Z3619,(R Z6743 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6766 u83 83),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1219 32),(R (R (R Z7418 u77 77) u83 83) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2350 48),Z3649⟩,⟨⟨Z289,Z6918,Z289,Z289⟩,⟨Z1466,Z7539,Z1466,Z1466⟩,(R (R Z2813 u51 51) u53 53),Z3882⟩,⟨⟨Z525,(R Z7075 u77 77),Z525,Z525⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7711 u89 89),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z3109,Z4290⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7305 u77 77),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,Z2083,Z3372,Z4642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6797,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z7457 u77 77),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u112 (R u111 Z2435 111) 112),Z3704⟩,⟨⟨Z334,Z6950,Z334,Z334⟩,⟨(R u32 Z1530 32),Z7562,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2921 113),Z4034⟩,⟨⟨(R u74 Z593 74),(R (R Z7096 u83 83) u89 89),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z7771 u118 118),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z3157,Z4374⟩,⟨⟨(R u116 Z1030 116),(R (R Z7327 u83 83) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u98 Z2170 98),Z3446,Z4924⟩⟩,⟨⟨⟨Z184,(R Z6830 u89 89),Z184,Z184⟩,⟨Z1362,(R (R Z7481 u77 77) u118 118),Z1362,Z1362⟩,(R u116 (R u113 Z2602 113) 116),Z3821⟩,⟨⟨Z382,(R Z6985 u89 89),Z382,Z382⟩,⟨Z1572,(R Z7605 u83 83),Z1572,Z1572⟩,Z2988,Z4122⟩,⟨⟨(R Z692 u10 10),(R Z7140 u118 118),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1934,Z7795,Z1934,Z1934⟩,(R Z3234 u47 47),Z4454⟩,⟨⟨(R u21 Z1104 21),(R Z7372 u118 118),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2231,Z3505,Z6285⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6865,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1419 32),(R Z7500 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2719 113),Z3862⟩,⟨⟨(R u74 Z492 74),(R Z7029 u118 118),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1606 96),(R Z7628 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3047,Z4214⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7164 u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u111 Z2017 111),(R Z7824 u118 118),(R u111 Z2017 111),(R u111 Z2017 111)⟩,Z3317,Z4526⟩,⟨⟨(R u21 Z1164 21),Z7396,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2300,Z3561,(R Z6720 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6774 u118 118),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z1235 96),(R (R Z7422 u77 77) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2360 48),Z3663⟩,⟨⟨(R Z296 u66 66),Z6930,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1485,Z7544,Z1485,Z1485⟩,Z2823,Z3886⟩,⟨⟨Z536,(R Z7080 u77 77),Z536,Z536⟩,⟨Z1770,(R Z7716 u89 89),Z1770,Z1770⟩,(R (R Z3131 u53 53) u57 57),Z4310⟩,⟨⟨(R Z957 u17 17),Z7311,(R Z957 u17 17),(R Z957 u17 17)⟩,(R (R Z2107 u33 33) u57 57),Z3394,Z4670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6802,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1314,(R Z7461 u77 77),Z1314,Z1314⟩,(R u48 Z2469 48),Z3716⟩,⟨⟨(R Z348 u67 67),Z6955,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z7579 u83 83) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2933 113),Z4062⟩,⟨⟨Z622,(R (R Z7102 u83 83) u118 118),Z622,Z622⟩,⟨Z1871,(R Z7777 u118 118),Z1871,Z1871⟩,Z3180,Z4398⟩,⟨⟨(R u21 Z1044 21),(R Z7331 u83 83),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2189,Z3456,Z4996⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6835 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1376,(R Z7485 u77 77),Z1376,Z1376⟩,(R u113 Z2613 113),Z3826⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z6990 u89 89),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1578 32),(R Z7610 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2997 u114 114),Z4150⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z7145,(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨Z1977,Z7800,Z1977,Z1977⟩,(R u111 Z3249 111),Z4474⟩,⟨⟨Z1138,(R Z7378 u118 118),Z1138,Z1138⟩,Z2235,Z3515,Z6373⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6876 u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1431 32),(R (R Z7517 u89 89) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2748,Z3869⟩,⟨⟨(R u74 Z501 74),Z7054,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1632 32),(R Z7697 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z3051,Z4230⟩,⟨⟨Z883,Z7168,Z883,Z883⟩,⟨(R u111 Z2021 111),Z7828,(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3323,Z4542⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7402 u77 77),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2313,Z3591,Z6732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6779 u77 77),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1242 96),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2364 48),Z3670⟩,⟨⟨Z309,(R Z6937 u77 77),Z309,Z309⟩,⟨(R (R Z1514 u85 85) u89 89),Z7549,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2836,Z3990⟩,⟨⟨Z548,Z7086,Z548,Z548⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7725 u89 89) u118 118),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3135,Z4330⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z7316,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R Z2131 u97 97),Z3427,Z4686⟩⟩,⟨⟨⟨Z154,(R (R Z6807 u83 83) u89 89),Z154,Z154⟩,⟨(R u74 Z1347 74),(R Z7467 u77 77),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u113 Z2514 113),Z3741⟩,⟨⟨Z353,(R (R Z6960 u83 83) u89 89),Z353,Z353⟩,⟨(R u96 Z1549 96),(R (R Z7584 u83 83) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2959,Z4078⟩,⟨⟨Z632,(R Z7119 u89 89),Z632,Z632⟩,⟨(R (R Z1897 u33 33) u53 53),Z7781,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3191,Z4414⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z7348 u89 89) u118 118),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2205,Z3464,Z5510⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6849,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1405,(R (R Z7490 u83 83) u89 89),Z1405,Z1405⟩,(R u116 Z2672 116),Z3831⟩,⟨⟨(R u1 Z421 1),Z7009,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1582 32),(R Z7615 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z3006,Z4182⟩,⟨⟨(R Z748 u47 47),Z7150,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1990,(R Z7810 u118 118),Z1990,Z1990⟩,(R u111 Z3254 111),Z4490⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7388 u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u48 Z2248 48),Z3524,(R Z6441 u83 83)⟩⟩,⟨⟨⟨Z247,(R Z6886 u77 77),Z247,Z247⟩,⟨(R u96 Z1445 96),(R Z7521 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2787,Z3873⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z7064,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1644 96),(R Z7702 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z3077 u52 52),Z4246⟩,⟨⟨Z897,Z7172,Z897,Z897⟩,⟨(R u48 Z2035 48),(R Z7846 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3327,Z4566⟩,⟨⟨Z1201,(R Z7407 u77 77),Z1201,Z1201⟩,(R Z2318 u47 47),Z3616,Z6739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6788 u77 77) u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1255,(R (R Z7443 u77 77) u89 89),Z1255,Z1255⟩,(R u112 (R u111 Z2431 111) 112),Z3684⟩,⟨⟨Z317,(R Z6944 u77 77),Z317,Z317⟩,⟨(R u32 Z1520 32),(R Z7558 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2865 u52 52),Z4006⟩,⟨⟨(R Z564 u67 67),Z7091,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7730 u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z3153,Z4354⟩,⟨⟨(R Z1011 u52 52),(R (R Z7321 u83 83) u89 89),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z2136,Z3434,Z4706⟩⟩,⟨⟨⟨Z159,(R (R Z6813 u83 83) u118 118),Z159,Z159⟩,⟨(R u74 Z1352 74),(R Z7472 u77 77),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R (R u113 (R Z2521 u97 97) 113) u114 114),Z3760⟩,⟨⟨Z377,(R Z6968 u83 83),Z377,Z377⟩,⟨(R u96 Z1559 96),(R (R Z7600 u83 83) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2965,Z4102⟩,⟨⟨Z638,(R Z7124 u89 89),Z638,Z638⟩,⟨(R Z1920 u97 97),(R Z7790 u118 118),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4430⟩,⟨⟨(R u21 Z1099 21),(R Z7365 u118 118),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u111 Z2226 111),Z3498,Z5592⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6858 u118 118),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7496 u83 83) u118 118),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u116 (R Z2676 u114 114) 116),Z3855⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z7018,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1602 96),(R (R Z7624 u83 83) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z3023 u51 51) u57 57),Z4198⟩,⟨⟨(R u111 Z769 111),Z7155,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨(R Z2002 u47 47),Z7815,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u48 (R u32 Z3274 32) 48),Z4506⟩,⟨⟨(R u21 Z1151 21),Z7392,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u48 Z2259 48),Z3555,Z6593⟩⟩,⟨⟨⟨Z277,Z6894,Z277,Z277⟩,⟨(R u96 Z1452 96),Z7535,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2807,Z3878⟩,⟨⟨Z518,(R (R Z7069 u77 77) u83 83),Z518,Z518⟩,⟨(R u96 Z1652 96),(R (R Z7707 u89 89) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u116 Z3093 116),Z4266⟩,⟨⟨(R u50 Z902 50),(R Z7299 u77 77),(R u50 Z902 50),(R u50 Z902 50)⟩,(R u48 Z2044 48),Z3337,Z4618⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u111 Z2335 111),Z3620,Z6745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6768 u89 89),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1221 32),(R (R Z7419 u77 77) u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2351 48),Z3651⟩,⟨⟨Z293,(R Z6919 u83 83),Z293,Z293⟩,⟨(R u21 Z1477 21),(R Z7541 u118 118),(R u21 Z1477 21),(R u21 Z1477 21)⟩,Z2815,Z3883⟩,⟨⟨Z529,(R (R Z7077 u77 77) u118 118),Z529,Z529⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7713 u89 89) u118 118),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,Z3115,Z4294⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z7306 u77 77),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,Z2084,Z3384,Z4646⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6798,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R Z7458 u77 77),Z1307,Z1307⟩,(R u112 (R u111 Z2436 111) 112),Z3706⟩,⟨⟨Z336,Z6951,Z336,Z336⟩,⟨(R u32 Z1531 32),Z7564,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2924 113),Z4046⟩,⟨⟨(R u74 Z594 74),(R Z7098 u83 83),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u98 Z1848 98),Z7773,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3158,Z4378⟩,⟨⟨(R u116 Z1031 116),(R Z7328 u83 83),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u98 (R u74 Z2171 74) 98),Z3447,Z4971⟩⟩,⟨⟨⟨Z185,(R Z6831 u89 89),Z185,Z185⟩,⟨Z1369,(R (R Z7482 u77 77) u118 118),Z1369,Z1369⟩,(R u116 (R u113 Z2603 113) 116),Z3823⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z6987 u89 89) u118 118),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1573 32),(R (R Z7607 u83 83) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2993 u114 114),Z4134⟩,⟨⟨(R Z694 u10 10),Z7141,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1950 u34 34),Z7796,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R Z3235 u47 47),Z4458⟩,⟨⟨(R u21 Z1105 21),Z7374,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u111 Z2232 111),Z3506,Z6287⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z6866,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1420 32),(R Z7513 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2724 113),Z3863⟩,⟨⟨(R u74 Z495 74),(R Z7030 u118 118),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1607 96),(R Z7629 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3048,Z4218⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7165 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u111 Z2018 111),(R Z7825 u118 118),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3319,Z4530⟩,⟨⟨Z1167,Z7397,Z1167,Z1167⟩,Z2303,Z3564,Z6724⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6776,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u96 Z1236 96),(R (R Z7435 u77 77) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2361 48),Z3665⟩,⟨⟨(R Z298 u66 66),(R Z6932 u77 77),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u21 Z1486 21),Z7545,(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2833,Z3974⟩,⟨⟨Z538,(R Z7081 u77 77),Z538,Z538⟩,⟨Z1783,(R Z7717 u89 89),Z1783,Z1783⟩,Z3132,Z4314⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7312,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R (R Z2108 u33 33) u57 57),Z3395,Z4674⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6803,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,(R (R Z7463 u77 77) u118 118),Z1316,Z1316⟩,(R u48 (R Z2471 u47 47) 48),Z3719⟩,⟨⟨(R Z349 u67 67),Z6956,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1546 96),(R (R Z7580 u83 83) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2936 113),Z4066⟩,⟨⟨Z628,(R Z7103 u83 83),Z628,Z628⟩,⟨Z1873,Z7778,Z1873,Z1873⟩,Z3181,Z4402⟩,⟨⟨(R u21 Z1056 21),(R Z7344 u89 89),(R u21 Z1056 21),(R u21 Z1056 21)⟩,Z2197,Z3460,Z5235⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6836 u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1378,(R Z7486 u77 77),Z1378,Z1378⟩,(R u113 Z2615 113),Z3828⟩,⟨⟨Z406,(R Z6991 u89 89),Z406,Z406⟩,⟨(R u32 Z1579 32),(R Z7611 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2998 u114 114),Z4158⟩,⟨⟨Z724,(R Z7147 u118 118),Z724,Z724⟩,⟨Z1978,Z7801,Z1978,Z1978⟩,Z3250,Z4478⟩,⟨⟨(R Z1142 u85 85),Z7380,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R Z2239 u108 108),Z3519,Z6375⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6877 u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1432 32),(R Z7518 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2749,Z3870⟩,⟨⟨(R u74 Z504 74),(R Z7055 u83 83),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1639 32),(R Z7698 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z3052,Z4234⟩,⟨⟨Z894,Z7169,Z894,Z894⟩,⟨Z2022,Z7830,Z2022,Z2022⟩,Z3324,Z4546⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7403 u77 77),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2314,Z3613,Z6734⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R Z6780 u77 77) u83 83),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R u96 Z1244 96),(R (R Z7440 u77 77) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u111 Z2428 111) 112),Z3672⟩,⟨⟨Z310,(R Z6939 u77 77),Z310,Z310⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z7550,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,Z2839,Z3994⟩,⟨⟨(R Z559 u67 67),Z7087,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7726 u89 89) u118 118),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3141,Z4338⟩,⟨⟨Z989,Z7317,Z989,Z989⟩,(R Z2133 u97 97),Z3428,Z4690⟩⟩,⟨⟨⟨Z156,(R Z6809 u83 83),Z156,Z156⟩,⟨Z1348,(R (R Z7469 u77 77) u118 118),Z1348,Z1348⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨Z354,(R Z6962 u83 83),Z354,Z354⟩,⟨(R u96 Z1556 96),(R (R Z7585 u83 83) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2962,Z4082⟩,⟨⟨Z633,(R Z7120 u89 89),Z633,Z633⟩,⟨Z1901,(R Z7787 u118 118),Z1901,Z1901⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),Z4418⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7349 u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2209,Z3465,Z5540⟩⟩,⟨⟨⟨Z194,(R Z6851 u118 118),Z194,Z194⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7492 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u116 Z2673 116),Z3832⟩,⟨⟨(R u1 Z423 1),(R Z7011 u118 118),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1599 96),(R Z7616 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3009,Z4186⟩,⟨⟨(R Z749 u47 47),Z7151,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1993,(R Z7811 u118 118),Z1993,Z1993⟩,Z3255,Z4494⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7389 u118 118),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u48 Z2249 48),Z3525,(R Z6525 u89 89)⟩⟩,⟨⟨⟨Z250,Z6887,Z250,Z250⟩,⟨(R u96 Z1446 96),Z7531,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2795,Z3874⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z7066,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1645 96),(R Z7703 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z3078 u52 52),Z4250⟩,⟨⟨(R u50 Z898 50),(R Z7293 u77 77),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u48 Z2038 48),(R Z7847 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3328,Z4570⟩,⟨⟨(R u32 Z1203 32),(R Z7408 u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R Z2319 u47 47),Z3617,Z6740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6792 u77 77),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z7453 u77 77),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R u112 (R u111 Z2432 111) 112),Z3699⟩,⟨⟨Z320,(R Z6945 u77 77),Z320,Z320⟩,⟨(R u32 Z1521 32),(R Z7559 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R Z2866 u52 52),Z4010⟩,⟨⟨(R Z588 u10 10),Z7092,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1818,(R Z7731 u89 89),Z1818,Z1818⟩,Z3154,Z4358⟩,⟨⟨(R Z1014 u52 52),(R Z7323 u83 83),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R Z2159 u10 10),Z3436,Z4718⟩⟩,⟨⟨⟨Z160,(R Z6814 u83 83),Z160,Z160⟩,⟨(R u74 Z1353 74),(R Z7473 u77 77),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u50 (R u49 Z2527 49) 50),Z3762⟩,⟨⟨Z378,(R Z6969 u83 83),Z378,Z378⟩,⟨(R u96 Z1560 96),(R Z7601 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u50 Z2966 50),Z4106⟩,⟨⟨Z643,(R Z7125 u89 89),Z643,Z643⟩,⟨(R Z1922 u97 97),Z7791,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3211,Z4438⟩,⟨⟨(R u21 Z1100 21),Z7367,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u111 Z2227 111),Z3500,Z5657⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1413,(R Z7497 u83 83),Z1413,Z1413⟩,(R u116 (R Z2677 u114 114) 116),Z3859⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z7019,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1603 96),(R (R Z7625 u83 83) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z3025 u51 51) u57 57),Z4202⟩,⟨⟨(R u111 Z770 111),Z7156,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u111 Z2014 111),Z7816,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u48 (R u32 Z3280 32) 48),Z4510⟩,⟨⟨(R u21 Z1159 21),Z7393,(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u48 Z2260 48),Z3557,Z6595⟩⟩,⟨⟨⟨Z282,(R Z6896 u118 118),Z282,Z282⟩,⟨(R u96 Z1456 96),Z7536,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2809 u51 51) u53 53),Z3879⟩,⟨⟨Z519,(R (R Z7071 u77 77) u89 89),Z519,Z519⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7708 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R (R Z3101 u108 108) u128 128),Z4270⟩,⟨⟨(R u50 Z903 50),(R Z7300 u77 77),(R u50 Z903 50),(R u50 Z903 50)⟩,(R u48 Z2047 48),Z3339,Z4626⟩,⟨⟨(R u32 Z1215 32),(R (R Z7414 u77 77) u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2338,Z3644,Z6746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6770,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1229 96),(R (R Z7420 u77 77) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2352 48),Z3654⟩,⟨⟨(R Z294 u66 66),(R Z6927 u118 118),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u21 Z1483 21),Z7542,(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2821,Z3884⟩,⟨⟨Z531,(R Z7078 u77 77),Z531,Z531⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7714 u89 89),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,Z3121,Z4298⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z7307 u83 83),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,(R (R Z2104 u33 33) u57 57),Z3385,Z4650⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6799,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1309,(R Z7459 u77 77),Z1309,Z1309⟩,(R u112 (R u111 Z2437 111) 112),Z3707⟩,⟨⟨Z346,Z6952,Z346,Z346⟩,⟨(R u32 Z1532 32),Z7565,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2927 113),Z4054⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7099 u83 83),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u116 Z1854 116),Z7774,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3163,Z4382⟩,⟨⟨(R u116 Z1035 116),(R Z7329 u83 83),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u74 Z2172 74),Z3451,Z4979⟩⟩,⟨⟨⟨Z186,(R Z6832 u89 89),Z186,Z186⟩,⟨Z1374,(R Z7483 u77 77),Z1374,Z1374⟩,(R u116 (R u113 Z2604 113) 116),Z3824⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z6988 u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1575 32),(R Z7608 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2994 u114 114),Z4142⟩,⟨⟨Z695,Z7142,Z695,Z695⟩,⟨(R u98 Z1957 98),(R Z7798 u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z3236 u47 47),Z4466⟩,⟨⟨Z1121,Z7375,Z1121,Z1121⟩,(R u111 Z2233 111),Z3510,Z6365⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6867,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1424 32),(R Z7514 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u50 Z2746 50),Z3866⟩,⟨⟨(R u74 Z497 74),Z7031,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1629 32),(R Z7630 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3049,Z4222⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7166 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2019,(R Z7826 u118 118),Z2019,Z2019⟩,Z3320,Z4534⟩,⟨⟨Z1184,(R (R Z7398 u77 77) u83 83),Z1184,Z1184⟩,Z2304,Z3566,(R Z6726 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6777,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1238 96),(R (R Z7436 u77 77) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2362 48),Z3666⟩,⟨⟨Z300,(R (R Z6933 u77 77) u83 83),Z300,Z300⟩,⟨Z1489,(R Z7547 u118 118),Z1489,Z1489⟩,Z2834,Z3982⟩,⟨⟨Z544,(R Z7082 u83 83),Z544,Z544⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7723 u89 89) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3133,Z4322⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z7313,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R (R Z2109 u33 33) u57 57),Z3397,Z4678⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6804,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1330 u10 10),(R Z7465 u77 77),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u113 Z2511 113),Z3733⟩,⟨⟨(R Z351 u67 67),Z6957,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1547 96),(R (R Z7581 u83 83) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2946,Z4070⟩,⟨⟨Z630,(R Z7104 u83 83),Z630,Z630⟩,⟨(R (R Z1894 u33 33) u53 53),Z7779,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3182,Z4406⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7345 u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2203,Z3462,Z5241⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6837 u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1380,(R Z7487 u77 77),Z1380,Z1380⟩,(R u116 Z2664 116),Z3829⟩,⟨⟨(R u1 Z417 1),(R Z7004 u118 118),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1580 32),(R (R Z7613 u83 83) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2999,Z4166⟩,⟨⟨Z735,Z7148,Z735,Z735⟩,⟨Z1981,(R Z7808 u118 118),Z1981,Z1981⟩,(R u111 Z3251 111),Z4482⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z7381,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u48 Z2243 48),Z3521,Z6393⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1440 96),(R Z7519 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u50 Z2753 50),Z3871⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z7057 u89 89),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1642 32),(R (R Z7700 u89 89) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z3074 u52 52),Z4238⟩,⟨⟨Z895,Z7170,Z895,Z895⟩,⟨(R u111 Z2023 111),Z7831,(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3325,Z4550⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7404 u77 77),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2315,Z3614,(R Z6735 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6782 u77 77) u89 89),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1245 96),(R (R Z7441 u77 77) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u111 Z2429 111) 112),Z3677⟩,⟨⟨Z315,(R (R Z6941 u77 77) u118 118),Z315,Z315⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7551,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,Z2840,Z3998⟩,⟨⟨(R Z560 u67 67),Z7088,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7727 u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z3147,Z4346⟩,⟨⟨Z990,Z7318,Z990,Z990⟩,(R Z2134 u97 97),Z3430,Z4698⟩⟩,⟨⟨⟨Z157,(R Z6810 u83 83),Z157,Z157⟩,⟨(R u74 Z1350 74),(R Z7470 u77 77),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨Z360,(R (R Z6966 u83 83) u118 118),Z360,Z360⟩,⟨(R u96 Z1557 96),(R (R Z7586 u83 83) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u50 Z2963 50),Z4090⟩,⟨⟨Z634,(R Z7121 u89 89),Z634,Z634⟩,⟨Z1906,(R Z7788 u118 118),Z1906,Z1906⟩,(R (R Z3207 u110 110) u128 128),Z4422⟩,⟨⟨Z1095,(R Z7350 u89 89),Z1095,Z1095⟩,(R Z2212 u47 47),Z3467,Z5562⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6853,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7493 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u116 Z2674 116),Z3852⟩,⟨⟨(R u1 Z424 1),Z7013,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1600 96),(R Z7617 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3018,Z4190⟩,⟨⟨Z767,(R Z7153 u118 118),Z767,Z767⟩,⟨Z1996,Z7812,Z1996,Z1996⟩,(R u111 Z3256 111),Z4498⟩,⟨⟨Z1148,(R Z7390 u118 118),Z1148,Z1148⟩,(R u48 Z2253 48),Z3533,Z6589⟩⟩,⟨⟨⟨Z267,(R Z6888 u83 83),Z267,Z267⟩,⟨(R u96 Z1450 96),Z7532,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2796,Z3875⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z7067,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1648 96),(R Z7704 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u116 Z3080 116),Z4258⟩,⟨⟨(R u50 Z899 50),(R (R Z7294 u77 77) u83 83),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u48 Z2039 48),Z7851,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3333,Z4582⟩,⟨⟨(R u32 Z1206 32),(R Z7409 u77 77),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u111 Z2332 111),Z3618,Z6741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6793 u83 83),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z7454 u77 77),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u112 (R u111 Z2433 111) 112),Z3701⟩,⟨⟨Z323,(R Z6946 u83 83),Z323,Z323⟩,⟨(R u32 Z1522 32),(R Z7560 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u116 Z2873 116),Z4018⟩,⟨⟨Z590,Z7093,Z590,Z590⟩,⟨(R Z1840 u34 34),(R Z7732 u89 89),(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z3155,Z4366⟩,⟨⟨(R Z1015 u52 52),(R Z7324 u83 83),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R (R Z2160 u10 10) u34 34),Z3437,Z4726⟩⟩,⟨⟨⟨Z161,(R Z6815 u83 83),Z161,Z161⟩,⟨(R Z1355 u89 89),(R (R Z7479 u77 77) u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u50 (R u49 Z2529 49) 50),Z3763⟩,⟨⟨Z379,(R Z6983 u89 89),Z379,Z379⟩,⟨(R u96 Z1561 96),(R Z7602 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2984,Z4114⟩,⟨⟨Z644,(R Z7126 u89 89),Z644,Z644⟩,⟨(R Z1923 u97 97),Z7792,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3222,Z4446⟩,⟨⟨(R u21 Z1101 21),Z7368,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u111 Z2228 111),Z3501,Z6115⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6861,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1414 32),(R Z7498 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u116 (R Z2678 u114 114) 116),Z3860⟩,⟨⟨(R u65 Z447 65),Z7020,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1604 96),(R (R Z7626 u83 83) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z3032,Z4206⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z7157,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z2015,Z7817,Z2015,Z2015⟩,(R u48 (R u32 Z3283 32) 48),Z4514⟩,⟨⟨(R u21 Z1160 21),Z7394,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2261 48),Z3559,(R Z6716 u77 77)⟩⟩,⟨⟨⟨Z287,Z6898,Z287,Z287⟩,⟨(R u96 Z1457 96),Z7537,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R Z2810 u51 51) u53 53),Z3880⟩,⟨⟨Z522,(R Z7073 u77 77),Z522,Z522⟩,⟨(R u98 Z1749 98),(R Z7709 u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z3105,Z4274⟩,⟨⟨(R Z904 u17 17),(R (R Z7302 u77 77) u118 118),(R Z904 u17 17),(R Z904 u17 17)⟩,(R u48 Z2048 48),Z3351,Z4630⟩,⟨⟨(R u32 Z1216 32),(R (R Z7415 u77 77) u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2346 u77 77) u110 110),Z3645,(R Z6764 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26149 ok26149)
