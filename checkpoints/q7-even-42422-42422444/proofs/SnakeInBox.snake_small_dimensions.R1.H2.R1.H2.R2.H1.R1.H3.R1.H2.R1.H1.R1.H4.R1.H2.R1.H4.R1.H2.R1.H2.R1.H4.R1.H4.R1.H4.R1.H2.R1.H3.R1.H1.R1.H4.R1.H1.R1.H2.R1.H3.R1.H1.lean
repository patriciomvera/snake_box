import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s36028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 9076563770976462258184) (lf 57349)) (node (lf 29139809902597) (lf 1135009371618508858) (lf 137452242026566) (lf 29139809902597)) (node (lf 2105505) (lf 7527109338470707314718) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 1157506477490077708) (lf 1827033) (lf 1827033))) (node (node (lf 1138699) (lf 3539285) (lf 1071933684510507020) (lf 1138699)) (node (lf 12684992683) (lf 6420178585559972954128) (lf 1071972167417741362) (lf 12684992683)) (node (lf 131405666967751) (lf 9150666016837537234984) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058063) (lf 738678859641421846) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854089) (lf 837759150552727568) (lf 9076689875064563744782) (lf 26939175854089)) (node (lf 29140480991253) (lf 7895909108658213191704) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832803989) (lf 9371783759039157452854) (lf 14832803989) (lf 14832803989)) (node (lf 9150697582724241866934) (lf 141303216980006) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118208171532435) (lf 837761900606865448) (lf 9076536757075279380502) (lf 118208171532435)) (node (lf 4094124077) (lf 8855148809891132719132) (lf 4094124077) (lf 4094124077)) (node (lf 6376087635) (lf 9372026965513663807564) (lf 6376087635) (lf 6376087635)) (node (lf 1056881) (lf 630578717978099720) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 6051171644292049518604) (lf 2483200005)) (node (lf 1324087980348203014) (lf 981897979403911246) (lf 765702103586127908) (lf 1324087980348203014)) (node (lf 127008023060679) (lf 8855401012569777553438) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 1071945231396356108) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3244399) (lf 6051207674188580175886) (lf 42334217707533)) (node (lf 61026049810447) (lf 9371702673355143708688) (lf 1108000964973756498) (lf 61026049810447)) (node (lf 7583965263) (lf 9372026947921477763116) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 1318950) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 810737553325326360) (lf 7748308132271480815636) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 8855148807692109463576) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 9298122883533751631926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727731871803) (lf 1157555957527330858) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119307280507029) (lf 927836092177694764) (lf 82470351814678) (lf 119307280507029)) (node (lf 12684992669) (lf 7896026204447548293148) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 8855401042256591503444) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 5534689829625983565832) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 666609717644263436) (lf 13355835527)) (node (lf 101166882300068) (lf 1144034163059310682) (lf 108856349179942) (lf 101166882300068)) (node (lf 14564270279) (lf 9371729708147047514152) (lf 14564270279) (lf 14564270279)) (node (lf 7047028777) (lf 1157518572252381198) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401546) (lf 3375481) (lf 130851414065166) (lf 918828891648401546)) (node (lf 1071961176664260750) (lf 7822257235954015617040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948497) (lf 7896107279136445759534) (lf 16174948497) (lf 16174948497)) (node (lf 16980533429) (lf 2105448) (lf 16980533429) (lf 16980533429))) (node (node (lf 10182981059645284720644) (lf 783715955829489692) (lf 9076536755975767752724) (lf 10182981059645284720644)) (node (lf 3825639449) (lf 7600878297068635340824) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 8855364999165921312826) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 1157540566243360838) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224596) (lf 1116988376039227438) (lf 11006263332) (lf 990895282853224596)) (node (lf 12819325087) (lf 9371900838335818137628) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 9372081016405773746266) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 7748308125674411048968) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 135249326424076) (lf 79791760605869319544422404)) (node (lf 8633913991695816810658) (lf 7600743184681767469072) (lf 891806191687614506) (lf 8633913991695816810658)) (node (lf 14027432077) (lf 9371864816135868874792) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 88520618459156) (lf 16174915757) (lf 16174915757))) (node (node (lf 113810124972175) (lf 3506557) (lf 1107963581577871374) (lf 113810124972175)) (node (lf 11879686313) (lf 9371900831738748370960) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 9150548926545760272430) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684412239320891446) (lf 141298250874916) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 30238650343447) (lf 819744752982736926) (lf 10066640918) (lf 30238650343447)) (node (lf 33539064487979) (lf 9371900836136794882072) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 9371873840927309676616) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 130849266532385) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 999903581619609742) (lf 927841589735833654) (lf 108863060230186) (lf 999903581619609742)) (node (lf 401441) (lf 6715398556030482104350) (lf 401441) (lf 401441)) (node (lf 14966972575) (lf 738678858701897736) (lf 14966972575) (lf 14966972575)) (node (lf 3522845) (lf 738665109035188232) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 891787499989942280) (lf 1138823)) (node (lf 3020201989) (lf 981894680869027912) (lf 137453047332946) (lf 3020201989)) (node (lf 1671368) (lf 7600959365160463040542) (lf 1671368) (lf 1671368)) (node (lf 1810649) (lf 17248124940) (lf 1810649) (lf 1810649))) (node (node (lf 2885804043) (lf 3473751) (lf 8781541968785162420236) (lf 2885804043)) (node (lf 11611185293) (lf 7379409277394614468624) (lf 137447141605426) (lf 11611185293)) (node (lf 122609439662223) (lf 7895990184446622285868) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507191861423) (lf 88520752775190) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907356971112272592904) (lf 954852740864573456) (lf 9224317870850037137422) (lf 82209907356971112272592904)) (node (lf 12685058213) (lf 9371648634557661675544) (lf 12685058213) (lf 12685058213)) (node (lf 48934106587159) (lf 9298059833138968330294) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295481) (lf 141304022384678) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6715326495144419672198) (lf 954855490918711336) (lf 82470351716374) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 7379454319987958022172) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 8855401038958056620110) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105585) (lf 9076428662987640897544) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 7305550241306580729868) (lf 2617319431)) (node (lf 22542605918217) (lf 1144027565989544014) (lf 1071946878650040356) (lf 22542605918217)) (node (lf 963883583378350214) (lf 9372026940224896368670) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 133056612319394) (lf 1157507577135939598) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 86321394720907) (lf 3375473) (lf 7305586271203111387150) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 7527055287578597376016) (lf 1126035154961088616) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 7600878309163263246382) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161131920359472) (lf 17248370730) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10134659219) (lf 918823944382414872) (lf 93468420816916) (lf 10134659219)) (node (lf 104465954168982) (lf 6715371531134182948888) (lf 104465954168982) (lf 104465954168982)) (node (lf 119311441649815) (lf 9371927874227233570870) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936633724986) (lf 108862456250418) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7969822190145161576596) (lf 1080958479508570156) (lf 7748524306153106620438) (lf 7969822190145161576596)) (node (lf 4228341815) (lf 8043618171436002656284) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 9372081013107238862932) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 666607514997129224) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 82472767504396) (lf 13745036271621)) (node (lf 828759099802157192) (lf 1135043456478969976) (lf 137447141163046) (lf 828759099802157192)) (node (lf 14564270217) (lf 7896026211044618059816) (lf 14564270217) (lf 14564270217)) (node (lf 66527500509225) (lf 945844441963970574) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25839664226311) (lf 3473785) (lf 6272631653468280750094) (lf 25839664226311)) (node (lf 3288719377) (lf 9371783738148436525072) (lf 3288719377) (lf 3288719377)) (node (lf 185823237144659) (lf 7600977388355065577518) (lf 185823237144659) (lf 185823237144659)) (node (lf 16980287669) (lf 17248993398) (lf 16980287669) (lf 16980287669))) (node (node (lf 99516339626131) (lf 900809546141335580) (lf 765693307493105684) (lf 99516339626131)) (node (lf 8120639513) (lf 9150404799263056248856) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 8043744288718243676218) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711438235534327868) (lf 1071965573770756166) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 52231030431759) (lf 837768497676632116) (lf 130852890460196) (lf 52231030431759)) (node (lf 17114325175) (lf 9372080982320913285148) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 1319041) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 90169080578056) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001325703) (lf 3408207) (lf 76972793577484) (lf 92919001325703)) (node (lf 1417261) (lf 8855121781696298680336) (lf 9076743933653255077930) (lf 1417261)) (node (lf 1679501) (lf 9150512894450206359592) (lf 1679501) (lf 1679501)) (node (lf 131957100478636) (lf 88520618557460) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 113811198697607) (lf 3408255) (lf 8781415869095107444750) (lf 113811198697607)) (node (lf 16174686377) (lf 9372026932528314974224) (lf 16174686377) (lf 16174686377)) (node (lf 1531274456545771540) (lf 9150566940944269787182) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 140204444672215) (lf 93469293232166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447049751) (lf 927831144039825438) (lf 115458787917846) (lf 47832447049751)) (node (lf 67623924949035) (lf 9372026936926361485336) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 9298122893429356281928) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388959) (lf 135250735710312) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 270365) (lf 1080963977066709046) (lf 135251339690026) (lf 270365)) (node (lf 1564849) (lf 7822203200455068467230) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 765700456466169864) (lf 778321) (lf 778321)) (node (lf 3473695) (lf 8781388844198808289288) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 9076743914961557405704) (lf 1335435)) (node (lf 810742502202319010) (lf 1144024267454660680) (lf 135255903092846) (lf 810742502202319010)) (node (lf 47834058006599) (lf 7896134291938117009438) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 1157518572118163468) (lf 1777873) (lf 1777873))) (node (node (lf 11476770955) (lf 3408225) (lf 9224479999337111142412) (lf 11476770955)) (node (lf 26941189349391) (lf 7895918111459421437968) (lf 945864780378947654) (lf 26941189349391)) (node (lf 999913480378695822) (lf 9371783753541599313964) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 131407143362735) (lf 141297311350806) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 79724190736521) (lf 1116982327450206224) (lf 9076870019049658892302) (lf 79724190736521)) (node (lf 1499191) (lf 6641539518842936737816) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 9150512902146787754038) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872528070709319761976) (lf 891806195512819754) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7896026205551489900678) (lf 1116985077504344104) (lf 765694403380854806) (lf 7896026205551489900678)) (node (lf 8389107741) (lf 7895981168451274506268) (lf 8389107741) (lf 8389107741)) (node (lf 137453853442267) (lf 8855419053356566134862) (lf 137453853442267) (lf 137453853442267)) (node (lf 3227907) (lf 78074452492296) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 5534689831825006821388) (lf 4764852231)) (node (lf 57727112224777) (lf 981902377450422358) (lf 1071946878650482724) (lf 57727112224777)) (node (lf 1646665) (lf 7379481348182792060968) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 17248141326) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 3482023) (lf 9076473702282449567758) (lf 112710479093899)) (node (lf 131404458746027) (lf 6862999522521609830416) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448521) (lf 9150404811357684154414) (lf 14027448521) (lf 14027448521)) (node (lf 16174948529) (lf 13288874054) (lf 16174948529) (lf 16174948529))) (node (node (lf 1220629) (lf 981874339165716504) (lf 9932963860) (lf 1220629)) (node (lf 1107989974287310998) (lf 9297915701458217795608) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976631447) (lf 9372062982216054931510) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578791643) (lf 10805379122) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10478164998020239958036) (lf 819750800632234030) (lf 9076743922658138800150) (lf 10478164998020239958036)) (node (lf 4228309039) (lf 9150485866255372320796) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 9298239994716249522262) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 9076464691784659927048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852209157) (lf 3457353) (lf 90169349013516) (lf 40133852209157)) (node (lf 1342097980676988938) (lf 5829855753602429288464) (lf 1108000964973576230) (lf 1342097980676988938)) (node (lf 181424653697034) (lf 9371765736944066543656) (lf 181424653697034) (lf 181424653697034)) (node (lf 16846282987) (lf 1071934784021995534) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863667727) (lf 3219847) (lf 9076536752677232869390) (lf 43433863667727)) (node (lf 7583703085) (lf 9298059812248247402512) (lf 7583703085) (lf 7583703085)) (node (lf 120410819158163) (lf 8855364992568851546158) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554707181748) (lf 17249026170) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 117110136316053) (lf 963859940924637212) (lf 945837291111596052) (lf 117110136316053)) (node (lf 16711622839) (lf 8043618169236979400728) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 9150566947541339553850) (lf 5973401673) (lf 5973401673)) (node (lf 2072765) (lf 115459526295634) (lf 2072765) (lf 2072765))) (node (node (lf 10551960982613844549646) (lf 963869287243235380) (lf 409638) (lf 10551960982613844549646)) (node (lf 516153) (lf 7379454321087469649950) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 1157502079175065608) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 108860778528776) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3227987) (lf 7748398199865981878284) (lf 110511187435657)) (node (lf 90671650296583557193433100) (lf 6420169578360718196752) (lf 9076870034442821681194) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 9371900844932887904296) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574799) (lf 1157540562887917588) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 945833992576712718) (lf 7600842263877932630150)) (node (lf 168228903354419) (lf 6198808653873847435288) (lf 168228903354419) (lf 168228903354419)) (node (lf 14832804051) (lf 9372026949020989390894) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 141300532297766) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118207768879251) (lf 1080953531370700830) (lf 137449020801046) (lf 118207768879251)) (node (lf 104466222637226) (lf 6420178592157042720796) (lf 104466222637226) (lf 104466222637226)) (node (lf 16711885001) (lf 9298140907827865796680) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099734106302) (lf 1108016361022341230) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319069) (lf 900822190994817082) (lf 852018) (lf 1319069)) (node (lf 1548465) (lf 6862999530218191224862) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 88519813693448) (lf 761937) (lf 761937)) (node (lf 3211559) (lf 74770146443272) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1409359877) (lf 3195187) (lf 9224443968341068857352) (lf 1409359877)) (node (lf 30239724216359) (lf 1080976071694614604) (lf 90163309232164) (lf 30239724216359)) (node (lf 1468220762757849094) (lf 9371873817837565493278) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1712289) (lf 1157540562351046668) (lf 1712289) (lf 1712289))) (node (node (lf 15944059559941) (lf 3514795) (lf 7305577264003856629774) (lf 15944059559941)) (node (lf 34637770743847) (lf 6715371526736136437776) (lf 1126008766681907270) (lf 34637770743847)) (node (lf 1071978770998018190) (lf 8043708252224643252268) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 1157560354231730198) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114910844559503) (lf 734173610880778264) (lf 6051207677487115059220) (lf 114910844559503)) (node (lf 65425170161715) (lf 7600770210677578252312) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907479) (lf 9298113876334496874550) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153058410315055288) (lf 93469293740074) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107210772) (lf 819749701120606252) (lf 9076563778673043652630) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 7895990175650529263644) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 9298239990318203011150) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 7305550239107557474312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 6272559594774731063308) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 1144031964036055126) (lf 891806189405683750) (lf 89464347826477860678565896)) (node (lf 12101460473106039095304) (lf 8043564134837543878696) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584161865) (lf 1157515273717448718) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552868493) (lf 3252619) (lf 9529868302) (lf 112711552868493)) (node (lf 1071961176731410602) (lf 9297978747454954586128) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 16174948557) (lf 8855274920576303972398) (lf 16174948557) (lf 16174948557)) (node (lf 1990867) (lf 17248698450) (lf 1990867) (lf 1990867))) (node (node (lf 29138736029701) (lf 1144003925751349272) (lf 738671705299648532) (lf 29138736029701)) (node (lf 3825655849) (lf 7822203197156533583896) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 9371846811632964010042) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134010) (lf 135247849472033) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 121506572181645) (lf 954858789453594670) (lf 9076870023447705403414) (lf 121506572181645)) (node (lf 8523341871) (lf 8043708243428550230044) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 9298239996915272777818) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 675614713446580232) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 108861046964236) (lf 40134926082057)) (node (lf 96218878664843) (lf 6641512492847125954576) (lf 945849385739501610) (lf 96218878664843)) (node (lf 5436448781) (lf 7600959370658021179432) (lf 5436448781) (lf 5436448781)) (node (lf 16175161517) (lf 1157562552718147598) (lf 16175161517) (lf 16175161517))) (node (node (lf 87420906365067) (lf 3391869) (lf 891790796242862094) (lf 87420906365067)) (node (lf 11879702701) (lf 8043708236831480463376) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771796639890) (lf 7896161322331974303790) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827109511223) (lf 90170758414372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 954862087250813074) (lf 756694358199435294) (lf 1107966880113295380) (lf 954862087250813074)) (node (lf 12416524441) (lf 8855364980474223640600) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 9372026955618059157562) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186097745982) (lf 1108000967859552338) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 122608365592727) (lf 1144013272338382900) (lf 15972810790) (lf 122608365592727)) (node (lf 499745) (lf 9297915704756752678942) (lf 499745) (lf 499745)) (node (lf 14967038159) (lf 725162012505718792) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 135249057988616) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900803498022609030) (lf 3375445) (lf 9224137725765430362124) (lf 900803498022609030)) (node (lf 97318390292645) (lf 7895909104260166680592) (lf 108858631045170) (lf 97318390292645)) (node (lf 6375989263) (lf 8855419032465845207080) (lf 6375989263) (lf 6375989263)) (node (lf 1648379043718479918) (lf 1107974028952256532) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1187857) (lf 774708755769425936) (lf 1125977980355887118) (lf 1187857)) (node (lf 31339638579237) (lf 6862891440528599253016) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777877) (lf 9372026952319524274228) (lf 1777877) (lf 1777877)) (node (lf 135805189939383) (lf 10805379110) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615582834823) (lf 774711505823563816) (lf 7305649325995941199894) (lf 100615582834823)) (node (lf 137451571470506) (lf 7526983236581629083676) (lf 137451571470506) (lf 137451571470506)) (node (lf 1794139) (lf 9298276015816687157320) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 5239505895649074839560) (lf 2105473) (lf 2105473))) (node (node (lf 1400995) (lf 963872585778118714) (lf 115462009143366) (lf 1400995)) (node (lf 1515681) (lf 7896026205547059920926) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 639588115115261964) (lf 729121) (lf 729121)) (node (lf 3326247) (lf 1071931485487153160) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 9224137723566407106568) (lf 90117)) (node (lf 3557105701) (lf 1144016570873266234) (lf 14093713490) (lf 3557105701)) (node (lf 9445588753034933305504) (lf 8043618172535514284062) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 725162012774154252) (lf 1827025) (lf 1827025))) (node (node (lf 1006739467) (lf 3359063) (lf 1107962482066341900) (lf 1006739467)) (node (lf 11611234445) (lf 6641539514444890226704) (lf 1108000964973576242) (lf 11611234445)) (node (lf 114912858267791) (lf 9372026945722454507560) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058031) (lf 88520752676886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 900809545336029200) (lf 945833994053369870) (lf 44531361898505)) (node (lf 11363464596172608667668) (lf 8043483061248158040088) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1745045) (lf 7896107283534492270646) (lf 1745045) (lf 1745045)) (node (lf 9372063017957162926262) (lf 135250735710246) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118209782145171) (lf 900812295390167080) (lf 82466727837718) (lf 118209782145171)) (node (lf 4094124061) (lf 9150296715071022415900) (lf 4094124061) (lf 4094124061)) (node (lf 8255168603) (lf 9372062994310682837068) (lf 8255168603) (lf 8255168603)) (node (lf 2105599) (lf 7305541231908302716936) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1105927) (lf 3424565) (lf 639588115450806284) (lf 1105927)) (node (lf 1384489) (lf 1080977171206242382) (lf 9076563786369625047076) (lf 1384489)) (node (lf 127007083520135) (lf 9298122870339612098590) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990891) (lf 1071933685786066956) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932933) (lf 3285391) (lf 675618011981463566) (lf 42333143932933)) (node (lf 34637770711055) (lf 6862963493724590800912) (lf 1126015363751673938) (lf 34637770711055)) (node (lf 5436465169) (lf 9372080991117006307372) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323209296) (lf 2105382) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7674638256168252850316) (lf 819744752580083736) (lf 9076473705580984451092) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 9150296712871999160344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 9371909859828724056118) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 1107978977626996778) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119309428007063) (lf 954857689941966892) (lf 1071939182068645910) (lf 119309428007063)) (node (lf 16980091053) (lf 9297978754052024352796) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 9298122900026426048596) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 81372987424776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 8781316788803793485836) (lf 13355901063)) (node (lf 96768365985928) (lf 1117024659922944112) (lf 6979731494) (lf 96768365985928)) (node (lf 13490512009) (lf 7379517376979811090472) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642313) (lf 88520215904270) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828892453707914) (lf 3408249) (lf 135249460641806) (lf 918828892453707914)) (node (lf 1450033) (lf 8043618164838932889616) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 8855337970971087274030) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980582613) (lf 15973228654) (lf 16980582613) (lf 16980582613))) (node (node (lf 86321931657363) (lf 810737553593761820) (lf 81370840088596) (lf 86321931657363)) (node (lf 8120639541) (lf 7822239225953552613400) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 9150512904345811009594) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711438235534573660) (lf 108858631045153) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 990895282853224588) (lf 1135002774548742190) (lf 108862657576996) (lf 990895282853224588)) (node (lf 17114325179) (lf 9298122869240100470812) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 9372063014101892137072) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 675614717875765256) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3457357) (lf 137448349712396) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 7822104113566684741648) (lf 9224263843047671382058) (lf 8633859947400709554314)) (node (lf 14027432077) (lf 7822347321140702724136) (lf 14027432077) (lf 14027432077)) (node (lf 16980222125) (lf 141297176592404) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198713999) (lf 3539325) (lf 1125977980355788814) (lf 113811198713999)) (node (lf 11879686289) (lf 9298122862643030704144) (lf 11879686289) (lf 11879686289)) (node (lf 51132995624981) (lf 9298122879135705120814) (lf 51132995624981) (lf 51132995624981)) (node (lf 1684415537855774774) (lf 1125990074983677985) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47830836387863) (lf 837759151492251678) (lf 93468555034646) (lf 47830836387863)) (node (lf 67624059232307) (lf 8855401009271242670104) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384981) (lf 7896161336625625464904) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824415) (lf 130852689133672) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8191210140627843072142) (lf 954863187500105782) (lf 115460130095146) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 7379481342685233922078) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 74769341095944) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 7305649318299359805448) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 8781541966586139164680) (lf 1204359)) (node (lf 3557072901) (lf 1080973872671359048) (lf 15972810856) (lf 3557072901)) (node (lf 1736904) (lf 9298059819944828796958) (lf 1736904) (lf 1736904)) (node (lf 1810641) (lf 738678858970333196) (lf 1810641) (lf 1810641))) (node (node (lf 122891) (lf 3539287) (lf 8781596011980690964492) (lf 122891)) (node (lf 6936768500368374268044) (lf 7526983229984559317008) (lf 1108016358136594482) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 9297942734051098345516) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485231) (lf 141297310908438) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 82209907429036952849072140) (lf 963859940119330832) (lf 1071934784022577166) (lf 82209907429036952849072140)) (node (lf 12685058197) (lf 6198817661073102192664) (lf 12685058197) (lf 12685058197)) (node (lf 65426915254295) (lf 9371846809433940754486) (lf 65426915254295) (lf 65426915254295)) (node (lf 13872528070710259417144) (lf 93469293297706) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7895918115861830975622) (lf 963862690173468712) (lf 1071939182068547606) (lf 7895918115861830975622)) (node (lf 8389107765) (lf 7895963154052764991516) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051474) (lf 9150548944137946316878) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3162371) (lf 9224002615577585745928) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 7748272099076415275020) (lf 4764803079)) (node (lf 57727112241189) (lf 963886879429279828) (lf 1107975676205875236) (lf 57727112241189)) (node (lf 1035941177416278150) (lf 9372080983420424912926) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 860197) (lf 9529729038) (lf 860197) (lf 860197))) (node (node (lf 95117487743115) (lf 3408241) (lf 7748308128972945932302) (lf 95117487743115)) (node (lf 97318524510351) (lf 7600842263873569800208) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416017) (lf 7822239238048180518958) (lf 5436416017) (lf 5436416017)) (node (lf 16175194321) (lf 1318962) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161191059) (lf 927831143637172248) (lf 9932521492) (lf 14161191059)) (node (lf 135252682408119) (lf 7379454317788934766616) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804250415255) (lf 9150666024534118629430) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204713140443) (lf 141300532297778) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7969822190145161576584) (lf 1116987276527599660) (lf 891795196571336726) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 9297996768450533867548) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 9298140915524447191126) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 7748299118475156291592) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293829) (lf 3342663) (lf 6272568601973985820684) (lf 22541129293829)) (node (lf 1400875) (lf 1144050655733727352) (lf 945864778902454310) (lf 1400875)) (node (lf 972891882211819656) (lf 8855256902879259574312) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1958123) (lf 78072305164302) (lf 1958123) (lf 1958123))) (node (node (lf 25840603766799) (lf 3506553) (lf 738668407570071566) (lf 25840603766799)) (node (lf 7583703087) (lf 7600959357463881646096) (lf 7583703087) (lf 7583703087)) (node (lf 185823505580115) (lf 7822347324439237607470) (lf 185823505580115) (lf 185823505580115)) (node (lf 138555110080724) (lf 16778215457) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 117110136283283) (lf 918823944650850332) (lf 9076563777573532024852) (lf 117110136283283)) (node (lf 12416639157) (lf 9297978751853001097240) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 9298122885732774887482) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1157555959406379078) (lf 2072827) (lf 2072827))) (node (node (lf 10551816850933027094542) (lf 918833290969448500) (lf 135250937036836) (lf 10551816850933027094542)) (node (lf 12819226783) (lf 6420223629252828135454) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 10805583910) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 9127116808) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370119) (lf 3440975) (lf 1125976880844161036) (lf 110511187370119)) (node (lf 26941055131685) (lf 9150269686876188377104) (lf 9224317886243199926314) (lf 26941055131685)) (node (lf 14832738445) (lf 9298086847040151207976) (lf 14832738445) (lf 14832738445)) (node (lf 138554170245292) (lf 891801246838079508) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 113811198828687) (lf 3441023) (lf 9076563774274997141518) (lf 113811198828687)) (node (lf 16174686353) (lf 9372062961325334003728) (lf 16174686353) (lf 16174686353)) (node (lf 1531274456747122708) (lf 9298140893534214635566) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 140204444672183) (lf 141298653020198) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256777044238889312262) (lf 954852741804097566) (lf 10067181590) (lf 10256777044238889312262)) (node (lf 94905178124558541550665770) (lf 9372080980121890029592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 9371909869724328706120) (lf 14564368585) (lf 14564368585)) (node (lf 140204310388927) (lf 141303753916520) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 270361) (lf 1116992774085738550) (lf 137450362978346) (lf 270361)) (node (lf 1564833) (lf 7895990176750040891422) (lf 1564833) (lf 1564833)) (node (lf 1056863) (lf 1157518571849728008) (lf 1056863) (lf 1056863)) (node (lf 3490079) (lf 9076536749378697986056) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3506477) (lf 1071931485487693832) (lf 1335443)) (node (lf 94569275629730) (lf 927853684363739212) (lf 137454926381166) (lf 94569275629730)) (node (lf 1468220762757857351) (lf 8855364983772758523934) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 88520081686540) (lf 2105561) (lf 2105561))) (node (node (lf 11476787339) (lf 3440993) (lf 5534689832924518449166) (lf 11476787339)) (node (lf 61026184060971) (lf 8043492064049366286352) (lf 9224317901636362715206) (lf 61026184060971)) (node (lf 1071971074416623758) (lf 9150485875051465343020) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203773255855) (lf 1157555956185153558) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697059469) (lf 1134996725959720976) (lf 9224443971639603740686) (lf 114908697059469)) (node (lf 31339772796967) (lf 6862900447727854010392) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 9298086854736732602422) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130777) (lf 1157533967294447658) (lf 16712130777) (lf 16712130777))) (node (node (lf 7896026205551422750854) (lf 1134999476013858856) (lf 7305676347593705472022) (lf 7896026205551422750854)) (node (lf 12685107381) (lf 9371720694350722990108) (lf 12685107381) (lf 12685107381)) (node (lf 137453719216338) (lf 9298140911126400680014) (lf 137453719216338) (lf 137453719216338)) (node (lf 3252619) (lf 6051171642093026263048) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 81373255860236) (lf 2617434119)) (node (lf 57727649128457) (lf 1080981569252753494) (lf 1107975676206317604) (lf 57727649128457)) (node (lf 57730333745223) (lf 7600842277067709333544) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 738668406630522894) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 3506545) (lf 90169483231246) (lf 112711552835723)) (node (lf 131403384971407) (lf 7379517363785671557136) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948559) (lf 9297978763947629002798) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 13288611910) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 15944596496389) (lf 1080953530968047640) (lf 130851816718356) (lf 15944596496389)) (node (lf 135252682399894) (lf 9371702677753190219800) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804116164807) (lf 9372080996614564446262) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578791611) (lf 17247830066) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 10478164998020239958028) (lf 837765199141748782) (lf 1071939182069088278) (lf 10478164998020239958028)) (node (lf 4228309023) (lf 9371864809538799108124) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 9372026971011221946454) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 9224038644374604775432) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666230281) (lf 3490121) (lf 9395552268) (lf 22541666230281)) (node (lf 1342104577746755594) (lf 6198790635077291409424) (lf 130849266532390) (lf 1342104577746755594)) (node (lf 181425459003402) (lf 8043618178033072422952) (lf 181425459003402) (lf 181425459003402)) (node (lf 16040943787) (lf 1071945231530573838) (lf 16040943787) (lf 16040943787))) (node (node (lf 81604190059559036492267526) (lf 3244411) (lf 9224110705267177717774) (lf 81604190059559036492267526)) (node (lf 3288670225) (lf 7600977371862391160848) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 9150512897748741242926) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555109834932) (lf 90162503909409) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 117110136348821) (lf 1116982328255512604) (lf 81370840186900) (lf 117110136348821)) (node (lf 12416622761) (lf 9371783742546483036184) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 9298140900131284402234) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 141301337882706) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 981883685752750132) (lf 13288128550) (lf 86441664369572614550765582)) (node (lf 516145) (lf 7600815249972386922526) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 725157614459142152) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 115457848393736) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3277139) (lf 765688909446594572) (lf 110512261177481)) (node (lf 11068316686594672508964) (lf 6862891436130552741904) (lf 9224443987032766529578) (lf 11068316686594672508964)) (node (lf 6375989319) (lf 8855401018067335692328) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 88520618999828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581174410) (lf 734170311808974864) (lf 78072305303566) (lf 7600842271574581174410)) (node (lf 168229171789875) (lf 6346382606463792283672) (lf 168229171789875) (lf 168229171789875)) (node (lf 1745107) (lf 9372062977818008420398) (lf 1745107) (lf 1745107)) (node (lf 140204310323415) (lf 115459526115366) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 87421443301511) (lf 1116982328389730334) (lf 738672804811276310) (lf 87421443301511)) (node (lf 1126004373065261226) (lf 6715326497336932417564) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564270233) (lf 9371927884122838220872) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 1157560360137310318) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319065) (lf 918836589504331834) (lf 15972810802) (lf 1319065)) (node (lf 1548449) (lf 7600869293167915466782) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 141296371826696) (lf 1056861) (lf 1056861)) (node (lf 3227943) (lf 891787497707978760) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 2483101701) (lf 3227955) (lf 9224479997138087886856) (lf 2483101701)) (node (lf 1324087980348211239) (lf 1117004868713644108) (lf 90166933110820) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 7896161313535881281566) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 88520082128908) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 42332338626565) (lf 3539297) (lf 666610817155891214) (lf 42332338626565)) (node (lf 25841409253391) (lf 7379454313390888255504) (lf 9076870049835984470086) (lf 25841409253391)) (node (lf 1712209) (lf 9298086849239174463532) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 11006148641) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 97316510998665) (lf 756694357796782104) (lf 675621310516346900) (lf 97316510998665)) (node (lf 30239992635415) (lf 7822131139562495524888) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 9371900852629469298742) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 93467146256426) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 837764099630121004) (lf 9224137731262988501014) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 9297942725255005323292) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 9372026966613175435342) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 639585920856735752) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 666609714020384780) (lf 10134560903)) (node (lf 97318121808009) (lf 1080983768276009050) (lf 945849385739436070) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 8855220874082240544808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584161833) (lf 88520215805966) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552966797) (lf 3277175) (lf 108861181181966) (lf 112711552966797)) (node (lf 1071953480082866318) (lf 9371765723749927010320) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14027432081) (lf 9150422825756193669166) (lf 14027432081) (lf 14027432081)) (node (lf 16846348531) (lf 852001) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 734173611149213724) (lf 738671706104954900) (lf 46732801155093)) (node (lf 3825655833) (lf 7895990173451506008088) (lf 3825655833) (lf 3825655833)) (node (lf 122609976533143) (lf 8043699252721969889338) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034554964132026) (lf 135250735710258) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730837) (lf 963865988708352046) (lf 9224443976037650251798) (lf 121508719730837)) (node (lf 8523341855) (lf 9298086840443081441308) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 9372026973210245202010) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 6272568599774962565128) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 115458116829196) (lf 79790579942186610048679940)) (node (lf 102815948431499) (lf 6715299469142098378768) (lf 1071950177184923690) (lf 102815948431499)) (node (lf 6241755149) (lf 8855337967672552390696) (lf 6241755149) (lf 6241755149)) (node (lf 16980467917) (lf 9932382228) (lf 16980467917) (lf 16980467917))) (node (node (lf 96216999387275) (lf 3416479) (lf 945833992576614414) (lf 96216999387275)) (node (lf 11879702697) (lf 9150512881256066826256) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970819895442) (lf 9298113871936450363438) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528440148023) (lf 1157533966891794468) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954862087519248530) (lf 774708756708950046) (lf 1125981278891212820) (lf 954862087519248530)) (node (lf 16711622825) (lf 9298086838244058185752) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 9298276008120105762874) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711701987074490430) (lf 1157560358258262098) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 855771900802154638) (lf 837769597188259894) (lf 16509747238) (lf 855771900802154638)) (node (lf 466993) (lf 6862963501421172195358) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 10805641224) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 137448081276936) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294115631238) (lf 3391829) (lf 891789696731332620) (lf 900812294115631238)) (node (lf 11879686315) (lf 9371648630159615164432) (lf 1071965570347876402) (lf 11879686315)) (node (lf 7449731087) (lf 9150566937645734903848) (lf 7449731087) (lf 7449731087)) (node (lf 1648386740299874350) (lf 1157562553120800788) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 9346855575561) (lf 783715955024183312) (lf 7748524301755060109326) (lf 9346855575561)) (node (lf 31339638579221) (lf 7379400274593406222360) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368533) (lf 9372080995515052818484) (lf 14564368533) (lf 14564368533)) (node (lf 9372063017957968363734) (lf 17247830054) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118207768879239) (lf 783718705078321192) (lf 7748371183765775745046) (lf 118207768879239)) (node (lf 137451705688234) (lf 7600770212876601507868) (lf 137451705688234) (lf 137451705688234)) (node (lf 6241869907) (lf 9372062992111659581512) (lf 6241869907) (lf 6241869907)) (node (lf 1056895) (lf 5534653800828964536328) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 981886984287633466) (lf 13288407110) (lf 1351717)) (node (lf 2105529) (lf 8855256897381701435422) (lf 2105529) (lf 2105529)) (node (lf 663585) (lf 725157614727577612) (lf 663585) (lf 663585)) (node (lf 3424553) (lf 1107960283042988040) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 74773770420232) (lf 90119)) (node (lf 2751766533) (lf 927851485340483656) (lf 130855977467986) (lf 2751766533)) (node (lf 14295867593) (lf 9297996769550045495326) (lf 14295867593) (lf 14295867593)) (node (lf 2105567) (lf 1157507577001721868) (lf 2105567) (lf 2105567))) (node (node (lf 2885787659) (lf 3408215) (lf 1125976880844259340) (lf 2885787659)) (node (lf 11879686309) (lf 6715326490739862650896) (lf 130849266532402) (lf 11879686309)) (node (lf 131405666967695) (lf 9372062974519473537064) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 141297310810134) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398537) (lf 918823943845543952) (lf 8781596013080202592270) (lf 44533509398537)) (node (lf 101716973625493) (lf 8855139800492854706200) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 8855337975369133785142) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 141303753916454) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782210711) (lf 918826693899681832) (lf 891795194289373206) (lf 118209782210711)) (node (lf 8389107771) (lf 9297870667660967264284) (lf 8389107771) (lf 8389107771)) (node (lf 8255135827) (lf 9372081008709192351820) (lf 8255135827) (lf 8255135827)) (node (lf 2105597) (lf 7748263089678137262088) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 6272532573176966791180) (lf 1006706695)) (node (lf 26940786663461) (lf 1117005968225271886) (lf 891802890870865956) (lf 26940786663461)) (node (lf 127008023109831) (lf 9371909846634584522782) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 725160913396727822) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3309935) (lf 6272568603073497448462) (lf 42334217805837)) (node (lf 61026049777679) (lf 9371720687753653223440) (lf 9076870056433054236754) (lf 61026049777679)) (node (lf 7583965261) (lf 6863008546213539004462) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323012656) (lf 11408850977) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674638256168252850312) (lf 837759151089598488) (lf 90169885884436) (lf 7674638256168252850312)) (node (lf 135802102669463) (lf 9297870665461944008728) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 8855419040162426601526) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104218) (lf 1157560355573907498) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 6789122479188201341064) (lf 963864889196724268) (lf 1107967979624480790) (lf 6789122479188201341064)) (node (lf 16980091037) (lf 9371765730346996776988) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 9371909876321398472788) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 6051198663690790535176) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3227975) (lf 9076464693983683182604) (lf 1122313)) (node (lf 101166412497032) (lf 1135039058432458864) (lf 130849266090022) (lf 101166412497032)) (node (lf 119310502125705) (lf 7600878305864728363048) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 891801246435426318) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828892453732493) (lf 3424633) (lf 137448483930126) (lf 918828892453732493)) (node (lf 3288719405) (lf 8855274904083629555728) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 9150485876150976970798) (lf 1728595) (lf 1728595)) (node (lf 16980582581) (lf 17248927854) (lf 16980582581) (lf 16980582581))) (node (node (lf 99516071190675) (lf 819744752848519196) (lf 1107966880112754708) (lf 99516071190675)) (node (lf 3825541145) (lf 7896026202248525037592) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 9298086856935755857978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227422780) (lf 141300532576326) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117414157133615890572) (lf 1144009973803499566) (lf 115459727441956) (lf 8117414157133615890572)) (node (lf 12819292335) (lf 9371909845535072895004) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 9372081028500401651824) (lf 6376054863) (lf 6376054863)) (node (lf 3293461) (lf 8781325793804024987656) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92918464454791) (lf 3490125) (lf 765688905285812236) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 7895891089861657165840) (lf 945849387216158762) (lf 8633913990596238000266)) (node (lf 1810637) (lf 7896134297435675148328) (lf 1810637) (lf 1810637)) (node (lf 138554573144268) (lf 765700457271476244) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 96217938911371) (lf 3359103) (lf 765690005334343694) (lf 96217938911371)) (node (lf 16174686381) (lf 9371909838938003128336) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731860) (lf 9371909855430677545006) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775538359) (lf 1125990077601628196) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47832447000599) (lf 900809546275553310) (lf 10066739222) (lf 47832447000599)) (node (lf 34638576115755) (lf 9298122867041077215256) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384969) (lf 8043744296414825070664) (lf 14564384969) (lf 14564384969)) (node (lf 140204578824383) (lf 141303216980072) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1318945) (lf 963870386754863158) (lf 11409358890) (lf 1318945)) (node (lf 1564861) (lf 7527055295275178770462) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 88519813152776) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 7748371176069194350600) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 9224263824355973709832) (lf 1335431)) (node (lf 10773132750418941878276) (lf 1117002669690388552) (lf 16509747304) (lf 10773132750418941878276)) (node (lf 1736908) (lf 7600977379558972555294) (lf 1736908) (lf 1736908)) (node (lf 2105565) (lf 88520081588236) (lf 2105565) (lf 2105565))) (node (node (lf 352267) (lf 3318163) (lf 9076743917160580661260) (lf 352267)) (node (lf 1433647) (lf 7600770206279531741200) (lf 1126030756914511922) (lf 1433647)) (node (lf 131406606491791) (lf 9297978762848117375020) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407411798191) (lf 891801246972297238) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 82209907429036952849072136) (lf 981874338628845584) (lf 1107963581578412046) (lf 82209907429036952849072136)) (node (lf 12148056213) (lf 6346391613663047041048) (lf 12148056213) (lf 12148056213)) (node (lf 52232641470535) (lf 7822347328837284118582) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872528070710259286072) (lf 93467145814058) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7896026205551489900690) (lf 981877088682983464) (lf 1107967979624382486) (lf 7896026205551489900690)) (node (lf 4094009373) (lf 9371702679952213475356) (lf 4094009373) (lf 4094009373)) (node (lf 122060556427474) (lf 9298122896727891165262) (lf 122060556427474) (lf 122060556427474)) (node (lf 3195139) (lf 5460875831733246869512) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 639588119879991308) (lf 1543626759)) (node (lf 57727112241161) (lf 1117009266760155220) (lf 1125990074983792676) (lf 57727112241161)) (node (lf 1035945575462789254) (lf 7379472340983537303592) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 23891607588) (lf 10805690382) (lf 23891607588) (lf 23891607588))) (node (node (lf 112709673787531) (lf 3441009) (lf 675618016410648590) (lf 112709673787531)) (node (lf 131403519221931) (lf 7822203192758487072784) (lf 131403519221931) (lf 131403519221931)) (node (lf 7583965201) (lf 7896026214343152943150) (lf 7583965201) (lf 7583965201)) (node (lf 16175194289) (lf 2105394) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 954852741401444376) (lf 108861583835156) (lf 14161207443)) (node (lf 1107989974287310998) (lf 7600815246673852039192) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976631495) (lf 9298239977124063477814) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140411) (lf 115459526115378) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 7969822190145161560200) (lf 1144008874291871788) (lf 9076689879462610255894) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 9371783744745506291740) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 9371927891819419615318) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 666607518621007880) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133315338245) (lf 3408201) (lf 675616913275142156) (lf 40133315338245)) (node (lf 32438747504683) (lf 1144052854756982908) (lf 1107994367903711270) (lf 32438747504683)) (node (lf 6107553869) (lf 9150404808059149271080) (lf 6107553869) (lf 6107553869)) (node (lf 2056427) (lf 88520216346638) (lf 2056427) (lf 2056427))) (node (node (lf 43432789811215) (lf 3539321) (lf 738668411193950222) (lf 43432789811215)) (node (lf 3288703017) (lf 7896107262643771342864) (lf 3288703017) (lf 3288703017)) (node (lf 185823505596499) (lf 7896134300734210031662) (lf 185823505596499) (lf 185823505596499)) (node (lf 138555110080692) (lf 16778535034) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 99516339658901) (lf 927831143905607708) (lf 9224137730163476873236) (lf 99516339658901)) (node (lf 12416639145) (lf 9371765728147973521432) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 9371909862027747311674) (lf 1777753) (lf 1777753)) (node (lf 16980598973) (lf 1157560357452955718) (lf 16980598973) (lf 16980598973))) (node (node (lf 10551960966121102950414) (lf 927840490224205876) (lf 137449960325156) (lf 10551960966121102950414)) (node (lf 17114325167) (lf 6715371534432717832222) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 93469293944874) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 93467615510536) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111943) (lf 3457359) (lf 765688905822715916) (lf 110512261111943)) (node (lf 33538124898341) (lf 9297843639466133225488) (lf 1107978974741200938) (lf 33538124898341)) (node (lf 1695823) (lf 9371873823335123632168) (lf 1695823) (lf 1695823)) (node (lf 138554572898476) (lf 1157533965818052628) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 9224137726864941989902) (lf 6420178585566483398790)) (node (lf 32439284441139) (lf 9372080975723843518480) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 9371927869829187059758) (lf 14564368595) (lf 14564368595)) (node (lf 136905775440087) (lf 17247387686) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10256777044239291965446) (lf 963859941058854942) (lf 130851950936086) (lf 10256777044239291965446)) (node (lf 11585104751533025091626) (lf 6198817663272125448220) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885013) (lf 8855419050058031251528) (lf 16711885013) (lf 16711885013)) (node (lf 140204310257855) (lf 137447141605409) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 270353) (lf 1135007172595253302) (lf 13288128562) (lf 270353)) (node (lf 2105535) (lf 9297942726354516951070) (lf 2105535) (lf 2105535)) (node (lf 778273) (lf 945844441561317384) (lf 778273) (lf 778273)) (node (lf 3522847) (lf 9224110701968642834440) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 89070240874630) (lf 3457327) (lf 1107960283043528712) (lf 89070240874630)) (node (lf 98967322140834) (lf 963882481382768716) (lf 137455463252086) (lf 98967322140834)) (node (lf 1468216364308684806) (lf 9150512888952648220702) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1777825) (lf 891801246301208588) (lf 1777825) (lf 1777825))) (node (node (lf 93468018966667) (lf 3473761) (lf 6051198666989325418510) (lf 93468018966667)) (node (lf 26941189316623) (lf 8855148803294062952464) (lf 1071965570348154950) (lf 26941189316623)) (node (lf 1071978771065200782) (lf 7822347323339725979692) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9372026984762366017742) (lf 1107967979624341526) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316511015049) (lf 1144003925214478352) (lf 9224480000436622770190) (lf 97316511015049)) (node (lf 31339772698647) (lf 7379409281792660979736) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 9371873831031705026614) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130745) (lf 945849391041364010) (lf 16712130745) (lf 16712130745))) (node (node (lf 1253401) (lf 1144006675268616232) (lf 7748398205363540017174) (lf 1253401)) (node (lf 12685107373) (lf 7600842270470639566876) (lf 12685107373) (lf 12685107373)) (node (lf 137453853434066) (lf 9371927887421373104206) (lf 137453853434066) (lf 137453853434066)) (node (lf 3260675) (lf 639585916427550728) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 6051198665889813790732) (lf 4764917767)) (node (lf 89462576903014139050622984) (lf 1117010366271782998) (lf 1125990074984235044) (lf 89462576903014139050622984)) (node (lf 48933166964745) (lf 7822203205952626606120) (lf 48933166964745) (lf 48933166964745)) (node (lf 135255904018630) (lf 738678859104550926) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 95118293082253) (lf 3539313) (lf 9529769998) (lf 95118293082253)) (node (lf 131404458745999) (lf 7822239221555506102288) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 7600896323561772761134) (lf 14027448465) (lf 14027448465)) (node (lf 2023667) (lf 17248600134) (lf 2023667) (lf 2023667))) (node (node (lf 29139004497941) (lf 1116982327987077144) (lf 135249863294996) (lf 29139004497941)) (node (lf 1515577) (lf 7895981166252251250712) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8043681238323460374586) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 130852689133618) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736230924) (lf 918829992434565166) (lf 1107967979624923158) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 7822347314543632957468) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 9372081014206750490710) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 82472499068936) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 93467883945996) (lf 40133852274697)) (node (lf 1342104577880973322) (lf 6346364587667236257808) (lf 135247849914406) (lf 1342104577880973322)) (node (lf 181425459019786) (lf 9297996775047603634216) (lf 181425459019786) (lf 181425459019786)) (node (lf 16846250155) (lf 1157555955648282638) (lf 16846250155) (lf 16846250155))) (node (node (lf 81605370651179753903570950) (lf 3342715) (lf 765690004797440014) (lf 81605370651179753903570950)) (node (lf 7583703081) (lf 9371864802941729341456) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954121427) (lf 9298086850338686091310) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2023543) (lf 90170758316068) (lf 2023543) (lf 2023543))) (node (node (lf 810733705035423890) (lf 1134996726765027356) (lf 1125981278890770452) (lf 810733705035423890)) (node (lf 12416622745) (lf 7896107267041817853976) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 9371927876426256826426) (lf 5973401625) (lf 5973401625)) (node (lf 69827243729007) (lf 1071972170840522834) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 105014031999119) (lf 1080962877555081268) (lf 14093533222) (lf 105014031999119)) (node (lf 516129) (lf 7822176178857304195102) (lf 516129) (lf 516129)) (node (lf 17114587355) (lf 1157503178686709768) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 9127657480) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3293523) (lf 8781415867995595816972) (lf 110512261243017)) (node (lf 11068316686594672508940) (lf 7600761199080276983824) (lf 9224480015829785559082) (lf 11068316686594672508940)) (node (lf 7449731143) (lf 9298122875837170237480) (lf 7449731143) (lf 7449731143)) (node (lf 62129856700463) (lf 141297177133076) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600842271574581174406) (lf 734173610343907344) (lf 1071934784022134798) (lf 7600842271574581174406)) (node (lf 168229171806259) (lf 6420169582758764707864) (lf 168229171806259) (lf 168229171806259)) (node (lf 14295916693) (lf 9372080992216517935150) (lf 14295916693) (lf 14295916693)) (node (lf 140204310323383) (lf 141301337702438) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615985504407) (lf 1134996726899245086) (lf 6272631657866327261206) (lf 100615985504407)) (node (lf 137451705696443) (lf 6862900449926877265948) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711884953) (lf 9298239987019668127816) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099197104318) (lf 1157562559160598638) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319057) (lf 927843788759089210) (lf 16509747250) (lf 1319057)) (node (lf 2105533) (lf 7600878300367170224158) (lf 2105533) (lf 2105533)) (node (lf 761889) (lf 1071945231127920648) (lf 761889) (lf 761889)) (node (lf 3260711) (lf 945830694041731080) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1409392645) (lf 3277107) (lf 5460875833932270125068) (lf 1409392645)) (node (lf 1324083581899038726) (lf 1135019267223158860) (lf 1071946878649942052) (lf 1324083581899038726)) (node (lf 127007486189767) (lf 8855392005370522796062) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 141296640262156) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3424613) (lf 9076464695083194810382) (lf 24740957921293)) (node (lf 61026049810471) (lf 7600815242275805528080) (lf 9224444002425929318470) (lf 61026049810471)) (node (lf 5436465229) (lf 7896161321232462676012) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762097385646) (lf 11007172644) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 114908697043081) (lf 774708756306296856) (lf 6272568606372032331796) (lf 114908697043081)) (node (lf 65424633258023) (lf 7895918115857467949080) (lf 65424633258023) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 8855401025763917086774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827377979483) (lf 141298653528106) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107194376) (lf 900814494413422636) (lf 891795194289471510) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 9371729701549977747484) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 9372062995410194464846) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 8781289765007005958152) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 7305577262904345001996) (lf 13355786375)) (node (lf 101716168319113) (lf 1117012565295038554) (lf 93465468026918) (lf 101716168319113)) (node (lf 12101532535098593320968) (lf 9150368779262130241576) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 8121032777) (lf 141296773939214) (lf 8121032777) (lf 8121032777))) (node (node (lf 774704907479523466) (lf 3309943) (lf 115458251046926) (lf 774704907479523466)) (node (lf 8781505959783715651726) (lf 7527109330774125920272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 9371783754641110941742) (lf 16174948553) (lf 16174948553)) (node (lf 16577880275) (lf 1319016) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 756694358065217564) (lf 7748371182666264117268) (lf 46732801187861)) (node (lf 8120639543) (lf 8855220865286147522584) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068439) (lf 9371864826031473524794) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298289549712696230074) (lf 141303753916466) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 846764701413179532) (lf 981880387217866798) (lf 11006165028) (lf 846764701413179532)) (node (lf 12819325111) (lf 9371873816738053865500) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 9298276025712291807322) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 675614714251886600) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79791760533807327459983364) (lf 3260747) (lf 9396092940) (lf 79791760533807327459983364)) (node (lf 129204227498123) (lf 6862873421732043227152) (lf 1107978974740758570) (lf 129204227498123)) (node (lf 1495245659191222284) (lf 9150485872852442087464) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980517069) (lf 10805739540) (lf 16980517069) (lf 16980517069))) (node (node (lf 113809185431691) (lf 3441021) (lf 78072305205262) (lf 113809185431691)) (node (lf 11879702673) (lf 9298086833846011674640) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970954113170) (lf 9371900848231422787630) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69826975031351) (lf 1157540563961659428) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087519273109) (lf 783715955963707422) (lf 9224480003735157653524) (lf 954862087519273109)) (node (lf 16711622809) (lf 9371873814539030609944) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 9372062984415078187066) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889967) (lf 1126015363751493665) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 999887088878010510) (lf 900819991971561526) (lf 16778215462) (lf 999887088878010510)) (node (lf 466977) (lf 9297933719155262193694) (lf 466977) (lf 466977)) (node (lf 14967038111) (lf 17248092168) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 738665108229881864) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900812294652502150) (lf 3424597) (lf 945832893065084940) (lf 900812294652502150)) (node (lf 95119232770189) (lf 6198817656675055681552) (lf 1107994367903711282) (lf 95119232770189)) (node (lf 61028197523471) (lf 9298140890235679752232) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090831) (lf 10805755926) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854093) (lf 810737552788455440) (lf 891790798524825614) (lf 26939175854093)) (node (lf 33538661834789) (lf 7526974227183351070744) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368533) (lf 8043618185729653817398) (lf 14564368533) (lf 14564368533)) (node (lf 9372063017957968363702) (lf 130849265991713) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118209782161559) (lf 810740302842593320) (lf 738672809240461334) (lf 118209782161559)) (node (lf 1548349) (lf 7822131141761518780444) (lf 1548349) (lf 1548349)) (node (lf 67626206978131) (lf 9372081006510169096264) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056893) (lf 76974940848136) (lf 1056893) (lf 1056893))) (node (node (lf 29140078370853) (lf 1080966176089964602) (lf 130855172161606) (lf 29140078370853)) (node (lf 1450145) (lf 9150404802561591132190) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 725160913262510092) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 1125974681820905480) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 141837671120900) (lf 3260715) (lf 7748524298456525225992) (lf 141837671120900)) (node (lf 3557138469) (lf 963880282359513160) (lf 135254024044626) (lf 3557138469)) (node (lf 14228750536) (lf 9371783745845017919518) (lf 14228750536) (lf 14228750536)) (node (lf 1826977) (lf 10805673996) (lf 1826977) (lf 1826977))) (node (node (lf 106507) (lf 3424599) (lf 891789699013197836) (lf 106507)) (node (lf 12684992677) (lf 6862900443329807499280) (lf 135247849914418) (lf 12684992677)) (node (lf 131406606491847) (lf 9372080988917983051816) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735727) (lf 765700457405693974) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82208726765350394861289480) (lf 927831143100301328) (lf 9076743918260092289038) (lf 82208726765350394861289480)) (node (lf 12416622757) (lf 9150287705672744402968) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587207) (lf 9150485880549023481910) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 137447141064737) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145159) (lf 927833893154439208) (lf 945838390623125526) (lf 118209782145159)) (node (lf 4094074925) (lf 9371657643955939688476) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 7896161339924160348238) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 8781280757807751200776) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 639588116256112652) (lf 1543577607)) (node (lf 31338833174565) (lf 1135020366734786638) (lf 90166933209124) (lf 31338833174565)) (node (lf 1035945575865450695) (lf 9298239963929923944478) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990819) (lf 725162012908371982) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 675618012786769934) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 7379481334988652527632) (lf 1126030756914511976) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 7379517380278345973806) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 11409825834) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252833928) (lf 900809545872900120) (lf 9932423188) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 9371657641756916432920) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 9298140897932261146678) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 1157562554597195818) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7969714099905612644488) (lf 981879287706239020) (lf 1125982378402398230) (lf 7969714099905612644488)) (node (lf 1564735) (lf 7527109337371195686940) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 9372026969911710318676) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 666607514191822856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 3260743) (lf 9224038646573628030988) (lf 22541129293831)) (node (lf 101166882300040) (lf 1144046257687216240) (lf 135247849472038) (lf 101166882300040)) (node (lf 14027399305) (lf 7822239234749645635624) (lf 14027399305) (lf 14027399305)) (node (lf 62129453998121) (lf 1157533965415399438) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3449251) (lf 738668406764765198) (lf 1171471)) (node (lf 3288719401) (lf 9297996761853464100880) (lf 3288719401) (lf 3288719401)) (node (lf 50033618231379) (lf 9371846805035894243374) (lf 50033618231379) (lf 50033618231379)) (node (lf 16711852213) (lf 16510099574) (lf 16711852213) (lf 16711852213))) (node (node (lf 117108257235091) (lf 837759151358033948) (lf 1125981278890672148) (lf 117108257235091)) (node (lf 8120639529) (lf 8855256894083166552088) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 9371873833230728282170) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020102025499227422780) (lf 1071965570347876385) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1302559) (lf 819754099167117364) (lf 11006705700) (lf 1302559)) (node (lf 12819292319) (lf 9372026939125384740892) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 9372081032898448162936) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 9076473698983914684424) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110510650499207) (lf 3359055) (lf 76969169698828) (lf 110510650499207)) (node (lf 8633913991695749628042) (lf 8043465042451602014224) (lf 8781596028473365381162) (lf 8633913991695749628042)) (node (lf 14832738445) (lf 8855364989270316662824) (lf 14832738445) (lf 14832738445)) (node (lf 138554573144236) (lf 1157518572655034388) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 113811198697611) (lf 3383707) (lf 7748398200965493506062) (lf 113811198697611)) (node (lf 11879653521) (lf 9371927853336512643088) (lf 11879653521) (lf 11879653521)) (node (lf 1531272257522515988) (lf 8855419035764380090414) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140204444672231) (lf 1157562554194542628) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30238650327047) (lf 918823944785068062) (lf 108861718052886) (lf 30238650327047)) (node (lf 67624193450035) (lf 9371909843336049639448) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885015) (lf 8855401035659521736776) (lf 16711885015) (lf 16711885015)) (node (lf 140204578693311) (lf 135247849914401) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 270367) (lf 981884785264377910) (lf 130853293113386) (lf 270367)) (node (lf 1564857) (lf 7600842271570151194654) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 141296371286024) (lf 778329) (lf 778329)) (node (lf 3440927) (lf 738665112659066888) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3440941) (lf 8781596009781667708936) (lf 1204363)) (node (lf 99517413531813) (lf 1135017068199903304) (lf 16778215528) (lf 99517413531813)) (node (lf 1630279) (lf 7822347315643144585246) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 765700456734605324) (lf 1810593) (lf 1810593))) (node (node (lf 9597722763) (lf 3375457) (lf 1125976880844701708) (lf 9597722763)) (node (lf 26941189349415) (lf 7822131135164449013776) (lf 1126035154961088562) (lf 26941189349415)) (node (lf 1071978771065200838) (lf 8043618180232095678508) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203773452463) (lf 88520753217558) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 82209907429036952849055752) (lf 1080953530431176720) (lf 1125977980356329486) (lf 82209907429036952849055752)) (node (lf 846777897163456660) (lf 6420178589958019465240) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 65427317907539) (lf 7896134305132256542774) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445145505848) (lf 141298653085738) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7896026202252887867526) (lf 1080956280485314600) (lf 1125982378402299926) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 6862963500321660567580) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 9371909873022863589454) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3219847) (lf 5534662808028219293704) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 9076437672385918910476) (lf 2617368583)) (node (lf 26940786647049) (lf 1144030864524427348) (lf 891802893152731172) (lf 26940786647049)) (node (lf 1035945575865442438) (lf 6715398561528040243240) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577847527) (lf 9530515470) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3457393) (lf 8781325797102559870990) (lf 95118293049483)) (node (lf 131403519221903) (lf 7895990169053459496976) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 8855256906177794457646) (lf 14027448525) (lf 14027448525)) (node (lf 132507191877809) (lf 13288128545) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 115458788458643) (lf 963859940656201752) (lf 115458653700116) (lf 115458788458643)) (node (lf 135252279746710) (lf 7895963151853741735960) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804653068499) (lf 9372026953419035902006) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067032763) (lf 141301337702450) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478164982626875768844) (lf 810743601377476654) (lf 945838392099880982) (lf 10478164982626875768844)) (node (lf 8523341883) (lf 7896107269240841109532) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 9150666042126304673878) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 8781316786604770230280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666164741) (lf 3424585) (lf 9076473701182937939980) (lf 22541666164741)) (node (lf 1342104577880981547) (lf 5756068777307456864272) (lf 1071972167417741350) (lf 1342104577880981547)) (node (lf 181425459019852) (lf 9297978760649094119464) (lf 181425459019852) (lf 181425459019852)) (node (lf 1925291) (lf 141296774479886) (lf 1925291) (lf 1925291))) (node (node (lf 43433863553039) (lf 3187075) (lf 8781388847497343172622) (lf 43433863553039)) (node (lf 3288702993) (lf 8855337954478412857360) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 8043708253324154880046) (lf 120410953392339) (lf 120410953392339)) (node (lf 136355683926196) (lf 16778272890) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 117108525703317) (lf 954852741669879836) (lf 891794094777843732) (lf 117108525703317)) (node (lf 12416639129) (lf 7600896311467144855576) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 8855419042361449857082) (lf 5973401685) (lf 5973401685)) (node (lf 2072797) (lf 1157562556476244038) (lf 2072797) (lf 2072797))) (node (node (lf 10551960982613844549654) (lf 954862087988478004) (lf 11408850982) (lf 10551960982613844549654)) (node (lf 17114325151) (lf 6862945487022662680606) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 725156514947497992) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 9127215112) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3195219) (lf 7305676342096147333132) (lf 92919001391241)) (node (lf 24741897609229) (lf 5829873768000938803216) (lf 1125993373519118378) (lf 24741897609229)) (node (lf 5436465223) (lf 7896161319033439420456) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 945844442366623764) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 891790796242960398) (lf 7600770206283894702214)) (node (lf 1378133375436881971) (lf 5829873772398985314328) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564368595) (lf 9150666020136072118318) (lf 14564368595) (lf 14564368595)) (node (lf 136905775440055) (lf 108862456250406) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 100615582834835) (lf 981874339568369694) (lf 135249997512726) (lf 100615582834835)) (node (lf 138001528610987) (lf 6346391615862070296604) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 9150566955237920948296) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 141304022384744) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319071) (lf 1144014371850010678) (lf 14093533234) (lf 1319071)) (node (lf 1548473) (lf 9371729702649489375262) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 74773770280968) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 765686706262556680) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 872488965) (lf 3522863) (lf 1125974681821446152) (lf 872488965)) (node (lf 98967590576290) (lf 981896879892283468) (lf 765702099425345572) (lf 98967590576290)) (node (lf 1468220762355195910) (lf 9298086841542593069086) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105553) (lf 945844441829752844) (lf 2105553) (lf 2105553))) (node (node (lf 1155085) (lf 3490145) (lf 6272559595874242691086) (lf 1155085)) (node (lf 61026184060967) (lf 9297870661063897497616) (lf 1107994367903989830) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 7896134299634698403884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017710) (lf 1107974029086474262) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114908697059465) (lf 734172511369134104) (lf 82473304375316) (lf 114908697059465)) (node (lf 34638307680295) (lf 7526983234382605828120) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003799) (lf 7896161326730020814902) (lf 65426781003799) (lf 65426781003799)) (node (lf 16711884985) (lf 1157540564364312618) (lf 16711884985) (lf 16711884985))) (node (node (lf 13745439023113) (lf 783720904101576748) (lf 8781415873493153955862) (lf 13745439023113)) (node (lf 12685107357) (lf 7822203199355556839452) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 9150666037728258162766) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 6272532570977943535624) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 666609713215078412) (lf 4765048839)) (node (lf 89464347826477860678582280) (lf 1135024764781297750) (lf 93461844148262) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 7895990182247599030312) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121098345) (lf 738668412871671822) (lf 8121098345) (lf 8121098345))) (node (node (lf 112710479126669) (lf 3211639) (lf 93468018163726) (lf 112710479126669)) (node (lf 855780697969082510) (lf 7896026197850478526480) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027432137) (lf 8043618181331607306286) (lf 14027432137) (lf 14027432137)) (node (lf 2056435) (lf 14094180434) (lf 2056435) (lf 2056435))) (node (node (lf 46731190542357) (lf 1134996726496591896) (lf 137448886583316) (lf 46731190542357)) (node (lf 3825655861) (lf 7600842268271616311320) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 9298059835337991585850) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501134042) (lf 141303216980018) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 103914386137229) (lf 927837191689322542) (lf 1125982378402840598) (lf 103914386137229)) (node (lf 4228243487) (lf 7896134290838605381660) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 9150666044325327929434) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 6051207670890045292552) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 9395650572) (lf 40134926016521)) (node (lf 102816082665643) (lf 6420151563962208682000) (lf 891806189405749290) (lf 102816082665643)) (node (lf 1679437) (lf 9371783751342576058408) (lf 1679437) (lf 1679437)) (node (lf 16175161549) (lf 1157560353694859278) (lf 16175161549) (lf 16175161549))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 78068681326606) (lf 81605370723237347941498886)) (node (lf 7583703057) (lf 7822347307946563190800) (lf 7583703057) (lf 7583703057)) (node (lf 981902380739747986) (lf 9371873826633658515502) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827109511255) (lf 1157518573728776228) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 954848893111279762) (lf 1144003926019784732) (lf 9076743921558627172372) (lf 954848893111279762)) (node (lf 16711622837) (lf 7896134288639582126104) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 9298239979323086733370) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 1157555960211685458) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218043535) (lf 1135006073083625524) (lf 852006) (lf 122606218043535)) (node (lf 499761) (lf 7895963155152276619294) (lf 499761) (lf 499761)) (node (lf 14967070879) (lf 725160912994074632) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 130851011411976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 756688309946753158) (lf 3342675) (lf 9076563773175485513740) (lf 756688309946753158)) (node (lf 11068316686594672459788) (lf 7822122127965194256400) (lf 945864778902454322) (lf 11068316686594672459788)) (node (lf 5302181903) (lf 9371909852132142661672) (lf 5302181903) (lf 5302181903)) (node (lf 69826438094895) (lf 1071945231933227028) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600842271574514024582) (lf 756694357259911184) (lf 1107963581577969678) (lf 7600842271574514024582)) (node (lf 1482805) (lf 6715317487938654404632) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 9371765743541136310324) (lf 14295916693) (lf 14295916693)) (node (lf 140204310192311) (lf 6979633185) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171548823) (lf 1144003926154002462) (lf 738672805616582678) (lf 118208171548823)) (node (lf 1126004373065261226) (lf 7379409283991684235292) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9150562459341049888920) (lf 9372026963314640552008) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445881518900173848766) (lf 1157562559697469558) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1351843) (lf 954865386523361338) (lf 16778215474) (lf 1351843)) (node (lf 1515697) (lf 7822239229252087496734) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 1157560353292206088) (lf 729169) (lf 729169)) (node (lf 3309863) (lf 74773770321928) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 2483134469) (lf 3309875) (lf 5534662810227242549260) (lf 2483134469)) (node (lf 1324087979945549830) (lf 963883580894396494) (lf 1107975676205776932) (lf 1324087979945549830)) (node (lf 113812943986823) (lf 9298113863140357341214) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 1071933684510367756) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3211631) (lf 82472901722126) (lf 42333143965709)) (node (lf 61027123585067) (lf 7895963147455695224848) (lf 1071972167417921618) (lf 61027123585067)) (node (lf 5436465225) (lf 9298122878036193493036) (lf 5436465225) (lf 5436465225)) (node (lf 9372022478413690945710) (lf 17248321572) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114910844559497) (lf 783715955561054232) (lf 7305586274501646270484) (lf 114910844559497)) (node (lf 65424633258007) (lf 8043492068447412797464) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 9150548930943806783542) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 1071950180607967274) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84122774184073) (lf 918828892922937388) (lf 945838390623223830) (lf 84122774184073)) (node (lf 16980091061) (lf 7822239228152575868956) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 9372081009808703979598) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 9076437670186895654920) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 7748299120674179547148) (lf 10134610055)) (node (lf 828759099802157192) (lf 1135026963804553306) (lf 1125993373518610470) (lf 828759099802157192)) (node (lf 14027399367) (lf 9297942731852075089960) (lf 14027399367) (lf 14027399367)) (node (lf 8121032745) (lf 765700456868823054) (lf 8121032745) (lf 8121032745))) (node (node (lf 918820095555379338) (lf 3342711) (lf 9530310670) (lf 918820095555379338)) (node (lf 1071961176731410574) (lf 7600896307069098344464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027399313) (lf 7600959373956556062766) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 1056872) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801122309) (lf 774708756574732316) (lf 738671709728833556) (lf 46732801122309)) (node (lf 3825639465) (lf 7379517368183718068248) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 8043708259921224646714) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372076526007534436538) (lf 141304022384690) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 990879889489035404) (lf 1080959579020197934) (lf 93469494558756) (lf 990879889489035404)) (node (lf 12819325103) (lf 7896161312436369653788) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 9372063002007264231514) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 7305586267904576503816) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605864921497911300) (lf 3293515) (lf 130851279847436) (lf 79791760605864921497911300)) (node (lf 102816082649227) (lf 7526956208386795044880) (lf 1125993373518676010) (lf 102816082649227)) (node (lf 1712333) (lf 9371846801737359360040) (lf 1712333) (lf 1712333)) (node (lf 16980517037) (lf 9933168660) (lf 16980517037) (lf 16980517037))) (node (node (lf 96217938927759) (lf 3473789) (lf 1071934784022036494) (lf 96217938927759)) (node (lf 16174686383) (lf 9371873810140984098832) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 8855401021365870575662) (lf 1744981) (lf 1744981)) (node (lf 1684415537923153974) (lf 90170758856740) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1237015) (lf 810737553727979550) (lf 90170020102166) (lf 1237015)) (node (lf 1531963) (lf 7896161310237346398232) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 8855365006862502707272) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 1157562557281550418) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 999903581619609750) (lf 918834390481076278) (lf 11408916522) (lf 999903581619609750)) (node (lf 1056825) (lf 6641611579735509680158) (lf 1056825) (lf 1056825)) (node (lf 17114587343) (lf 738665108095639560) (lf 17114587343) (lf 17114587343)) (node (lf 3490077) (lf 6272631650169745866760) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652559497) (lf 3490133) (lf 76972793675788) (lf 900812294652559497)) (node (lf 11611234469) (lf 6346391609265000529936) (lf 115455700910130) (lf 11611234469)) (node (lf 100949364644900102929432590) (lf 9371927866530652176424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 17248206870) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898509) (lf 819744752043212816) (lf 8781541969884674048014) (lf 44531361898509)) (node (lf 33538661834773) (lf 7600761203478323494936) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810645) (lf 9297996782744185028662) (lf 1810645) (lf 1810645)) (node (lf 9372063017957968232630) (lf 130852689133606) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100615985488019) (lf 819747502097350696) (lf 8781388851895389683734) (lf 100615985488019)) (node (lf 4094124085) (lf 7895918118056491204636) (lf 4094124085) (lf 4094124085)) (node (lf 8255152219) (lf 8043708269816829296716) (lf 8255152219) (lf 8255152219)) (node (lf 1056889) (lf 630578717172793352) (lf 1056889) (lf 1056889))) (node (node (lf 3020234789) (lf 1116994973108994106) (lf 135253218738246) (lf 3020234789)) (node (lf 2105521) (lf 9371765731446508404766) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 666609719321985036) (lf 1827037) (lf 1827037)) (node (lf 3506473) (lf 765686710423339016) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p36028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c67b8b4d03d6067402294151576509616b84ad0d5133de3c287831a661de40a7814d1a3633dc2d0942387161d22a10c34906862d340a68cf6a83f1e243c28d010cca199c3c1860d08020fd4a0f8ba501760712a0fd3250f061e1c69887891a5e1e1469987790c2610041fd85a907221d24a0e88d907b60d1c1a4879f18a22d3445581ad0d5201d42548d0aa83b0e442d487110e92506e461941991b62362a0bc5590aba346c2028d0aa82b185c20083ff0172049a967c7850f0e1ae49675413918e23723eac7a70fa950461078240a64b1e0c3c38d310f124c92a07cf6f0b0a3d4a694cf331e3a0da47b74d018c9a193c3c287831a66183430283f507da0ddc2c88d011a521a763908ed08d371a7430e869aa81b184c20083fb035200ec0d6540b81260052a04c12903bd501e1fa83ed262e0dd2a02c08b08a1500e7a784751ee950061b4930e8f271e4c9ffc7890f0a192c33253fd899a21ce003887311461e529fdc62f0d294fe63c487850f06194434a861f0e71233e318842e8f57233c3d553438ff24d0c20b53f787fe0fb402082b68f274fcc3c94805808610ba3c9c7890f0a19943268f750c463c84046866d04d20944402879310e21e1c3c286cb09be13cc7ab93f58b0a132a9f9c7890f0a193c33253f18f06177c30d53ef8b5e070a9f6c3c103c14fae1f1870f27d34edc41c53b5a76a06d29f3c60509214f961f6860503c14f8e2b1840a84ef0e0413b53b18bfa4ec427553df8bfa4f7c3ab53e18bfa4dcc9efc8e5111d4f761ce81f10b664f6e0a981c0a7b30e5c9ebc1f103814f560f88397077a100a9e9c3c506514f46604858ca55f0fdc1f392aea79f033c0668b0ea79b1adc31453cb9086105a9dfc5d3277e16ac2d6840ca7932c640658b36a78f20dc1f153c582d22d029dfc4b1277e186a604c4d709b21afc2c84be39812033c0668be2981330240658cbea78715bc20553aba7560f8a9e0c1f7047d07760f781dca77f1104248441f883e005237fc6ff0c3e1c0a8a2c31b22894ef635d86faa7770da417a53b98f4e226a9dbc7a111894ed62fe87d911b622429d9c1f10b6e02ec0e153b1912221ee46d887a912f1e9444b85fca75f0e3c40942778b3e09da9d6c6010921204e2d2827784ee11744098865913221929d5c83511cb239c47253a98ae21c629d3c64d0cd53b9e170839b041e0a2a772cee51dce100a9d2c1f32712184c20153a3841e09223edc1b506061f6c411c8c710454e8632a8628a72f15bc9cb539f8a06055a0d2c1f303494e760f781daa73719343145399a7124e5e2b9840a9cc739847318402a72b07bc0f98b0aa7273c3c7858402a7233ba47758402a71f0ef41b8538d9146201a9c5c45708a54b7e22892df04a54e260f981aaa65f4cbc3f8538790b621c29c2d2bb10b14e0e3188628a6e30e449b853818ca64dfa3dac7f30eb722e43da45118ef6171c3ad45098a2214242fe537f8c5e18a23c7c8430f1e2164228537d8eba18bc382537b8a661372415c8e710554da60959368a6f318c491853778f6a1e4c3f9821ca6eb1dec2e5875aa6e71dec3ad53718efa16a41f181b5106e4dbe46d87d8a6db1e04353936b87c622bc458883aa6d313d426d48d39172234a9b3c09104fa02f2441c8e71105219e4738866a6cb200c1285363861a085a9b0c3e3106e1e7c4068276a6bf18bc380535d8fea1f1e45187c6a6b71e243c287831b3e19cc6cc5359853a0a9472053578c2e10041ff80b902454c1e35e9306a67b4cf420a5355911a21229a9c45526a34b7c12a534f81120a6c12a534d807203ba6d7c7890f0e36ba3cec79d10154d2e4048799800e1e5e3cc8796a6934b5420a53478f3a1fe29a2c7f908324d0e3ce884a8f6723443d95303a60608829a0c5350086064a99fc21d267b212444687f6a677137c2065339882a10c42044d2b8f121e1c32386491a554cde99884189b5f191c3248daea66b1064999c4cd2663210c997c8d110dd216e45c885aa62f1e143c1864d262e4cb635b8736a6570c7417a53298516199a993c87109954c663c4878526314c9631b8d2ea6470c74289930ea64300ec00a531f85e64c342654875911a21d298ec2570ccd4c6e4518872a63309fc3335317a5ca4c5630686050b194c4e01b821ea6230a74128530f899a0bd4986c875111a207a985c02f054a0882984cf7308ea3d32983c7870f060fec1f686fb0dfa14dc194530589a20052972c6bf25c94c0e3f8878f10320bd2980c1f9002a096c10b52ff86363a620adc12b02b51fbe46787ee8293052400a52fd861e1b323d8c8cf0f61056e27a815aa5f71e1c3c284f70d954be6451881ca5ef114c97ac00710b622e43c852f3822200e404780f0a5e34aec10e52ef84d2199a976c8090f32217c97452eb8dba33ca974c08d08a54b9e36d8d9ca5cb1e1c3c292cea56b023495a52e3811e4b6a970c80908ea4b7422a52df90124b76446885ea5b7010400a52d988aa4b5e20c92d5a58a2162969c7870f0614cc37d52d18a6a10ba967c4f30d954b363c4878319ce33b43388454a59700fc00a52c9811e0052963c80904a94b164688842a58722e440252c18a6a137295fc221257b200c95dc8d10fe14ae623a8418a56f105c218840aa56b11d422a52b3806e0882958c3ff07da4abe0fc82b6a55b12a416a86470d4d4aae1ff83fb0481) (ReplayFast.packedGroup 6 0xfb4138879f0f9a20dc461819b0e221c3402286d5048e0cac64183db04665172138c7850f061e246e283f5020e019452381c9002a1834200812903822f1c1c885a9020a2da40f580970fb206ca0e4c7890f0a1e0c20083ff07da024404781c9056e4f946788c2901962ba405680ab0cd9041e0828e7f0f061e245b487890f06181420083fb07da077c08341c98f0a1e0c3c48dc50c1a18141fa83ed0122023c98b83770b2239646ac87211b75041e614816106520f6a036d3e907c50196036810528ca1e0c3c387891b86185c20083ff024a019c032946880db1e0c3c48ae9020e07240368d770956181401c83ed080200ec0f18c29007a01140828b6907fe0fec1208271056e33c406587451c7a38a49ac93a50c5e39523a2c1c9007200f430b874484e307ec3c18789020a2da40f580970f0a3714125827d19420e3c1678271021e203446d87ba839307240834745a7ce1e0c3c48ae91b361d14678869b019e395423a8e468e8b1e243c183ff07da0adc15f86530d2907261ff83fb048d041e3c1878915d2002c004810516d207ac04b8a471906014c16981c9284e37543d087bd021e041c25180c71b36107c3a24dd580a61e0c3c387891b860d242b081eb0c2e184c3e7819b02be112c00580090f121e0c523860508020fb420f80411b3637540f180cd185107263c1878915d2320c169810516d2014c3c38dc3069215840f580970ef200e401d803d0392043c3de87a10f9e23140cd93a50daa1c320e4c7830f12185c0e4546b83d6067408794678f9e231c3de5465808200e430b861307fe0fec123844b284d4e963c487830c2618141fd83ed0a920cc46d9816507b521fe3d2887e8e8b1e0c3c4861707fe10040928ae90393181425184911b35041604b87850f061e246e287871b861de430b840107fe07243a2940d02e600ec0bc817b007e4e940988c2907b61bfc6d98125178e079c19e83b30aa6172436d8ae90b520e449b893b5020a37da3a2c1c90e8a1e243c187871b8605c40b794319b660f6c37f86db1d9120a63d388288e8b07240af80970f121e0c5238401002a0244047946527ca2f1c614943107b605f46d985c90e891ea61508f008e8b1e143c187891b8a0e442d481e90ef20fd41f681b30fae1f7c3d487a50fc623840e78745075a1c6c1bb8d58a8631e143c187891b8a0e442d481e90ef2183430283b303661f5c3ef87a90f4a1f8c47081cf0e8a170c38d85911b7520964738824a74b50c4a0641c987fe0fec1fa83ed03924e92a32c7850f1251920e4c7890f06291c3c38dc30392519c00a806900d651a6a198ec0a8cf10041fd861303521e143c38147028a1b4a0e4c40107f6184c0d481310f0a1e0c3c4860507da023c0f18c2903922f1ca32c0b1015e19b20e4c1e70122025c3c287830f1237143c38dc30ef20fd42d4839128b61f643cf883728ca32840e48c83068e0b341f183b3075a0f6c9c78d5883931e0c3c387891b8601d40378d7715d20b3c0e454658f0a1e0c3c48dc50b52079c04b945b0fb21e7c3dd808f012201141ff83ed015602cc5748bb3094e043c1648cf127fe0af20e4c7890f061e146e285a909561de42ae81e9112217f42e48db3106e1eec1c8861307f6043c085804500aa07245b483e327120cf40be83daa8c709243dd8045021d5186465945f91321f4aa17c647285d052e0a58014a8bb0ecc1f1545b872206d2a2cc12b09b150d63c487870f0a1b2c3118666a8671e243c194330c8650d2a19c7890f0650cc6bb53a387fe0fec9d154178c8a505aa2bc7890f0a199aa2ac5fd02161e8c44a5453a89a223aa28c7cf118e224a3d1c7a30f7d05ce302840107da05cc0ef544f9152513647387e2a827504c43e4d31833a34c40da544b903222de46888b6a8931e1c3c287830d6a1bec37e86cd0a0a0c4417b944789924c3417854458f0e1e0c31986fca8871e1c3c183fb07da0ca419586b50c6614fc37d5441806e50fe10f943d8fea50ee97c82f0a8731e1c3c286270d9950de2c29400a86b1924641421583ee0852a19c64518bd50c63c38785029e0534369542f80ae37caa16c6db1b6550ae3c387850f06371c36d8db4a853054c36554278f121e1c3c18dc316d2320c6bb864900b237ca97fcf3d25fe3c12a10c5030819507e1ba8266a83b0fec1fa8503061d505e0298df2a82b00fc09253db8c2e10041ff80c50186023c09247db83d21f6a992c3ff07f601b41234d83863a4c5c7bb4d81862e4db269ec32b1a530c741ed4c618e723dba5d9c7870f06360c3c48d810f0a0fd41f6866d1766342c33293f30c9a3b9c63083730c8a34a469e4bb39766342e3c487870f0a1b3431186649767025c3c287890f061e1c306840107ea199431186cb1a164f6c5d94d318fb2236c3e64d0b8f061e146c2877903d216a41c8874911c21e943ef81b2915f1e8c4574d018e2210f446488519162214267bc84f118e22b2400c7a71001314609884ea957702cc00a43db9a021e0c3c38d310f121e143329417283e04c499287830f0e34c43c48d2f0f0a34cc3bc861708020ffc67b8ba503d216a41c8941d0e920f6c1a3834911b223846288b4d0f3e1e9445587df0d5206d425484ad012e342c55d8075024d33dea0f81310f121e1468086650cce4c943c187871a6234bc3bc94210e22230c46288cb0f3e1e843d288d9115a)) (q (ReplayFast.packedGroup 6 0x1b2c982858c81fb204c3c187a11aaa1004309860507f60fb476880fd0b0a3ae43cf81a903be39fc5a98c0702c2058c1ed87451a991e7e09686b9258107360e6809307ea0fb41b887ed10261e84967879e90271e143c181788fdb1e143c1860d0c0a16442c6864d0d7e1ce23d3c8e303a21e963d387ec8f433aa476883691d591e7e3c18d551d72161476841cd839a025439dc7890f0a193c333450f8c8a0d1c12ed36b0d510736200861707fe048c30687850f0618141fd809504ba096c13f92cf0482163439d869d039a143c03287870f062bac3228aa08d3b110c03d450f9c1238c407d8ddc887301943c387831aba191462b43d18f0a1e0c67a8ced0d3a32f2138c27114f602945524271813e02845c941cd8c0a18342c5861707fe100409187831c3a37cc7278f531ede03ec2c28ae682f73bec7b5831d1e6503f63c3878507fe0fd428186d3286a0c3414540658f121e0c306840107ea019407e81c3178d05e6326873a81fb1e0c3c487851b8a16a41c8817916d21e1c6e18561069203f40af877907f60fb43a488d90f3e230c38686d5065a0f6c18f83211dd905e607e815f0f0a1e0c3c48dc5072216a40f487790c2610041fd81a9026206c4084c7df0f4a23843a4410391ba1e8443e84ea81ff00e4a0540fd8f121e0c07e879f11b21e146e283910b521de43a440fd8f0a1e0c3c48dc5072207a403287871b86185c20083ff0f9a03f467c80ff16d215841a4819b0332011409b81271b4e2ba40298055190635dc08181fb041e328404e82cf080a2ecc253881282070ffc1fd824881ff1e0c3c480fd19f2230c3c38dc30f0a184c20083fb07da03fc0d481511b4e1564081833d07b60cb435a86ca820710041fd861303520fb43c187870f12370c3bc870d0daa0cb41ed827102031ae497d40ff918601943c187870f12370c3bc861708020ffc0808db30aa603fc57481271a6201bc64183471c3a073438740ff8f061e1c3c48dc3020236cc2a980fd19f222443f287851b8a16a40f480650ef204240bc83d1068e0cf464183db02f605d40cf8c290b9217f40e9810301fe37420bcc8c30f061e2407e8cf90f0e370c0808db30aa6042441b87851b8a0e440f48a470ef20fd41f683e30872051438686db07b605d40bc8c29002a0edc1d68cf11ab2097c1b84439906e07a43c287830f1237141c88779118604241f1889102f6503420083fb0c2606b407c87830f0e1e246e18553148e1de403d8439002a143c38644398f061e1c3c48dc30aa61e146e285a903d21de430b8605087230a42e483b70bfa33c42518d9b01ce110c24844398f121e0c302840102ea0f6c1d483b11ab233c407293ec82f710041fd8613035a01143c187870f12370c2a988910f761e146e285a903d21de403a8d77095617f408685c9018e4f9461441098f121e0c1fd83f505a60b3c6418ca1041e0c3c0cf93a282031e0c3c488370f0a37141c881e90f0e370c3bc817702e205f40bd8c2907b60cf41d983e30f061e2407e8cf90fca07a4032861708020ffc0808ae90246031c0e5410180ca1e243c18a4705a60b3c1648c83194233c47738259002903f641b87e50f9a1e143c187891b8a0e440f480650f0e370c3bc861708020ffc1a1883916d204242f385530ab215746d98da71aee10e40bb817d18520f6c1d983e303a6031c0918ae901fa040221cc61308020fec28181a881fb1e243c1861307f60f4c16980fd1906074c03a8c2902ee4e22080c7830f121e1c6e181090aba35dc2a98db30bce1f3441c8b69068620dc3f287851b8a0e440f480650ef238140bb817d18520f6c1d983e303a60b4c0808c8300ea3742084c7830f121e1c6e187cd10722da41a188c30f7607a452387790c2610041fd870d0e2210e4098813d035a50340d48da7008a143c00a884d1a622ba46ea8109021d37563c48783094e12ac5d984051aed042602287890f060ffc1f682d3059e0b246418ca119e201d412c8d770956042406382b69a6301bc0389432909b10041fd87830f121e1c6e187cd10722da43098439026206a41a187851b8a1de4461870d106e1f941c881e900ca185c1ff81cd1b6605dc0be8c2907b60ecc0e583e3018e03f442641cd91221f943c287830f1237142d481e900ca1e1c6e187790c2e10041ff86db07b605d461485c90bfa073406380ff109b048c574450f8f061e1c3c4850f1b8510e63c187870f12370c1a1877911861c3438887cd10722da417b8d311baa10e2287c17102de36cc36d83da88731e143c386d308020fec30981ad008a1b54448884d0f061e246e285a903d2370c3bc860509e639c470084051aee50cc0378ae9095617f421c850f081e15046d94e018f061e245d98409013e01c45744dd58f0a1e1c17b8dbb8a061b4a698c7830f0e1e246e183430f0a37141c885a900ca0ffc1fd8e011c0a1f6c0cf81fb1ba209241188c8290730d0c0f48561026a0662406c1eb0b5204d4a2d47fd91621ff23e7c1eb1a611d16299832c84e31e0c3c387891b86184c3028e990a8a50b2119c6b90d9507261f1819b1072060646387ce820f05fc00a410590720f8a032c0650f121e0c52387871b86041c0e48015020a30a40bf8181286104163c287830f1237141fa810700ca291c0e480150c1a100409481c1178e0e440828b6902be1e1c6e183490ac207ac3bc83ff07f6) (ReplayFast.packedGroup 6 0x199c13481cd1d52020430f861d0f121e143c1866508ae333c39c873706be15e46eed2ed04a5333e3c487850c3a0734332845704d23aa40408ccf051a097e1288809111a217c12f92e8999f0fd40e683ed06ee1e243c2861d0cca115c66782691d5202041e8c3d110be22344048ddc87a31834302859125d2114476283d11c0319dc33a806487a31e241e8867119721c8c7684ddd8f42094a667c269039a3aa4040861f0c3a1e243c287830d360a3412886651012115c446885f25d215e439b825e95a74b3c7af425f999e3b420e6c25f0f06187c30e87850e72096c0e64aa995522b4c0688a8a84bf024c30b861d0f121e143c1860504be18c4248869b04b2199a12fc09304be38c423d8ec484bf18140498617092a3b1430686050b223b4412f8ccf8b0a4b3c75c425f8f121e143c18d911b263654339871f199e097c69f4dd188d219926b0c6170c0a374431884909abf32fc6b086731abd37565f18aca9ba31e243c183ff07da0adc34d4dc78f020b5432386a89b870b8c0914dc18cf2114496e88a49b7717543bb4db399624bac67048e7a57a093a3f1c4af09210f5e0e887e311ce1ee43eb810b07ae06ca6c2c4b70b5a186a353c7810d4d35f625f81229aef0b2c35241c583e207126acc3910e8d34c6a2687ca8f4f166c3be85c303ce0e1439083ad0f4e1d1a574c17d069e2ba2680c5650bb212c430d4cfb8c961a7a67cc03f01d932860f3849d01a2315e2fe945303a5301e39082ed23ed2f1e2aa8163033106d60f4838d013a06d25c9c77d0b421d225a9c6b926d12bae2fe945103312ba62b481a8918b01bc07648138d761ce23f6cf65053a3bea3ecd343043d1f4e98b8f6e8f871e843e0c7ed10251c2e319870a8f7f024400a47458c9e4c62385c6bd25a514263e1884110a9076e20093e4838322cc0d5c8990f8105ce16b84ad021502ce05984010c1a0fd40e080b30f0a1e0c3c38dc700ca100430b83ff02e650345b581db035614246be8127264a2bb4a0b8c8683b71e143c187871b8e2f2403281db0e1635f2284c7830f0a02cc0b9940d16d600245e484010c2e184c1ff81ab1afa112c2848041024a02fa0d5c7830f0a02cca068b6b0f0e371c1a480650ef2100430b83ff0c8606ac73a8055032e2bb4a0a8e9082e71e0c3c281731afa01943c287830f0e371c385c6431d8105ce3c1878502e633ec5e480b30f0e371c03284010c2e184c1fd81db035a112c5b580fd0a124f6c9d18c870c8a3b02284d2cf01661e1c3c287830c1a18142028da90d9604dc35b8e711cf6162c2c28dc083b71e143c187871b8e076c1a38349190e01d45b541db8886011496780b30f0a1e0c3c38dc700ca1de430986050e162dac2b085090c8a321c0398aed05ae12b43a2870d0daa15046da87bf1b0a10146d481371ce2076c73647bf83d2169c04f810f0f861efc42088b111361f442fe851903351d1603284ad05ae1e143c187871b8e15840f488c51196231c44c87bd0fa6043c0ce809f026e36142028da88a131e143c187871b8e1c2c5b585610886011496781e9016601943bc86130c0a39d47a98711026e23144658da9118e226420288930fa636140cd84a50b4e057c28485431b691c2e2218045259e07a43c287830f0e371c032877900e201d45768c8705ae12b43228f531e8a076c7b5870b0d6a231436588c7080a1ef46c2809f021d076e3c287830c26181436a85130a8236d20b9c7850f062f2405987871b8e01943bc84010c260fec17b83430da605cc5b581ad008a06ac6be84051a1506ae25486430aba34020b9c7870f0a02cc3c18dc700ca04d431b8e74816702cc281943481671e1c3c28783080218141f680b30356140c36986cb061a1ae435a81db0f0a1e0c309860507f60fb42a087d915d20cb46158d3302e61d123ecc7850f06100430b83ff007e00ec0918aeb15d9076e021804115d2078c61541ab8a0602cc3c387850f06100430b860507fe0fd41f686d3061a0a2c0d5809304b2048c0f08cf515da30ac0658e30835702cc07e87870f0a1b2c3698783149a076c0d58b6a83b7051400a41ab8c0a184c35c86b50a821e143c18a4d08020fb40ca81ab1856502400a41ab838e2ba4094818a81671e0c3c2942101722bb405d8bc90166025c0d587870f0a0c346dd41ab80ca12b416b81ed02621e143c187871b8e2934306860507fe0fec0d58015025616346e0859d035e3b043ec864511b6518c64341ab8f0a1e0c3c38dc700ca100430b860507fe0fec1f681ab15d600ec01c82410922321c6cf86451c9e076c0668c2a95d701943c287830c2e184c1ff83fb0492112c643942f1af906ae3c287830f0e371c03284010c260ffc1fd8043007a09040d58c87282e2daa084c1e907220422574c7850f061e1c6e386130c0a0fec1f68545065a36d41ed86db02d23a62084c5a90212516a573c53503152a961fd83f503ee0c3ca1c4aa18886102253dc1eb069215840cc94610e21236647087df91321f7a426c6b50c5120de221807c8e8b50ac6da8b6b02ca3a620e6c7890f0a187433340fda62e0fb41fa8375039a03f40fc87450c46099413f8e9f0c563b023a2c0fd0c9e03f40fc81cd0f0e1e1413286cd0d9609fca0e40fd8c1a07343c387850f06181407e87450b1e1e8435c8a03260a1b2a3a2c0fd0c1a07343c387850f06181435b87390c4a))) (q (q (ReplayFast.packedGroup 6 0xc746254c4d9172097c0638c3d07da0ffc31882bf0f121e0c6268e0119be19c46724c4d987a0fb4318863307f63dcc7808f6506563cdc18e8ccc917318741ff83fb1cf622e20b8c4210a8a05c403c48b984be031c61e83ed07fe18c415f86330f0631346c4842118ce22e477d8f6b054a321666b87d38eaa1f4a45ccd650f121e1c45c8c8498cf097c06383ed07fe18c415f863307f63c047b28c67197e08641958c4a9b131e243c38c651b12362c6d786451ec9313612f80c707da0ffc31882bf0c660fec20e8425189a3bec7b28f6b054a36ae1958db29173319c45c8cbe9a0f341c6c74d61955e31ce06780d1152130f630f861d0f0a1e0c1fa83ed1ac238141fa83ed1ac20dcc12f8c730c5e1ea406383ff057e181430b84970f4230f465a4d618c3e18743c287831092073430e825f018e0fb41ff8c730c5e0afc3108e8b04cd30ee3c38c3a917319cc45c4c678f121e1c6334c738c6a097c0638c731ac1349e72a8f24999b1e243c38e7498e731cca0387830c3e18743c287391a4e395c66683ed07f60cac306860507fe163c67e8e7b1b55349e7a78d271eed36ae6d58c7f0dba3b2272bce571e093a2e1fa837498e73a7c1f683fb0656184c30285410c1a3a2c348940727f231cc784858f114131ce30986050a820fb41fd832b1d3e3a2c348940727f20fb41fd832b04be031c200860d0c0a163c9f288a118e6360e6c18f3e9d530fd41f683749d17097c3c487831b661a6c7a68f051ed611b40188e8a98e7097c06381cd0c421874200861707fe32b45fc86911a1e033455b812318e63a8e141826498e731cc6564e9f839a188430e828d280e099a666cf451ed6144c7a94aaf818e1e243c387830802185c1ff8ccd19be33946708beb0ce203347b28aaf11aa190c0928073198130f623d84771e9530ee61d8cbb187a190c6184e8b8f121e1c66f8ce10832191499f47a98f520a6c1528f208f531ea47754e579de2144c77a4e559e2e144c7894e3987da0fd41bb4db9a58a200a694c4771c61349e2898f5e90934c5439b425f8c3e18743c2878304be1cdc967931484bf349c42481cd0c4234a412f8e389a5321246938633039a188496d8e5684bf36e412f88491a4e18741ff83fb0eaa34a4727931904820f4271cd2db1cb136e669388490c62073431092db1ca931fe3c3878300ca36fc3228c7e9a4f212412f87c31b7133f667e80b31a4d36e675183f507da0dd4768861d0c660fb41fd832b0c3e1e1c3c283f51b56349c65e812926324bf2693c78507b633f438f8d269b5702cc67e8ead063a3b226b5c7890f0a01946dc871f1a9d212698b884898e718743c48785263931363c38c4d18e535963c487831abd35363c287831ad6359438e8d689a9700dc99e92b291431e143c188a10166353438e8d4a9a934bd422a4c4d8c6e18ec62648b98c92365a450c7850f0636ac6a4484984be38e475a862f039a188430e87870f060fd41f6837504ce0a3474583110dfe14147518ec11d8a11d401b8419108a212445c888d11421fdc33cc6790c760872745c1cd0c3a18841fa83ed06ea099c1468e8b1d453a4e31b8d509d1700dc75682210fe2234440c861f0f0e1e147234c3b8f121e1c61d4e859e023cdc18d8e929cff08843cbc0070f2e1fda73dd319048138e671c86349c6300dc7184e4785e20bdc3664c3787da0fec1958f4b1e9e3d347788c371e5538f63aa88b9114219ea71cc3ed1c72097c0e686210c3a0fd4159941e9c73097c30e8e4f0c564c6471c4daf8f121e0c71e8ccc9acf0a349814d2b84de094a683cd0f0db2362a639c78918e5097e3c1861f0c3a1e14683825e9a5301047234d078e7233161fa83ed06e132f673d8e8525fe0c7c7764c7398e636bc6b34c858f0e1e0c0329433190a191c6bd48d58f121e1c46a4cbb8c8a191c6624c398f0a1e0c6208c3f0e3a30e261dccef187619246614c378eaa34a246acce1186e191466f480b90161ca441988d499731064421c007108623443c64ca58f121e1c3c18cb5197a32ec65c8ca50db219c47b94d0591a24f2a625c7890f0e312c6958d050c8a341a73dd2ff063a0c847454c5d806e4c0a626c63918b9312e3c48787189631343218c429a7b3c941ff83ed07f60fd49c88d3d272539d668e8c490c8a347a738c08d0f0a1e0c66b8cd518d31c7c38e935298cf319c634864318b132163c3878328663212736c7550cf5391e0e68621002936ce3c387831b6532fe3c4878719a633443218cbe9c7b363c3398d889b6736cc71e86d90dae32b271ec7830f0e36cc1ed86db19c9227e468889e82f70fec1f6832b02f60f6a718d345044138a63158ee49b6f0c747974dada59e3d6a6d5cdab0e3e36b267fc7f111a2200c977825099fb1e141ed8cfd0e3a33fa059c7230e4202ca1e8c7870f06019431d86371909097e1e8825f1d51351e6a28d950e3e364a667c63b1b6d097e30e87890f0a0234332866708ae09a412f43d19d520a341fa83ed06ee18743c48785199e0234332866708ae09a41e84d458f0a1e0c69f8d470e3a3512704c8d10862210c20a4ccf851a1e243c1869b08da18743c286650cce115c13487a110bf023496f47c38c1a18142c841cd999e11b430e87890f0a199c0e68ea9010218743c4878504d2199422b845110be2234404825306be1f0a702c3710e71333e30e87890f0a) (ReplayFast.packedGroup 6 0x115c2044d059a0a1e32468c03111a12f1e0fb93cc94f7110c46dc03d00f1234623b8418918f1a94457889087af07a41eb450f85aa143a3edc1e9276909de168827687130e243ed48b1869a4f4a44ed3cf2791226e0f493709133061c69348958f0235da449c77f14f522360f58bc690a71df46ac48418efe508a388c77f0e211c3e3bf870e836707a40d941b183d206c20d7c1e9035d1d5e3bd87568eb31dec3ac470d8efe1c32087c1ed021d042e0f6810a8d471e0435146a98f021aa20cec1eb033906660f58198833707ac0cd47498efa1d223a1c77d0e851d1e3be87468d4b1e043524831908220c240bc841102d1f8642087e09067226442947eb91321faa3cdc8330f35208641988208f9320cc3e447c5911a1f123d7c88d0f5d21b6458886c90c722c4431481591622052408c8b1102118b6463862c910f231c443487d918e21f2427c8c7109d209e4638826905b236c41647ad91a21eb2316c89d0c5917f644d85fc912322542fe488f912617f241ec8910bf920ee44785fc87c720f41f1478b90760f8a003c78b000d1e6e3cd80068f1b1e340034d458f1205c43c18694839f079c0e741d183ce07420e5c1e7039504360f6810c83a7079c0e94d118952371a3f1c5d30fc5341e3c18dba99ff1e1c9d44ce183ea370a66fc1f51af92e4e1c58b9282e707b40b94ccd8f025092662c04325a133060f893ee994b07bc9f64c859c024d6a093c1f5024d04860fa8120824b07d4092412383ea048a0dfc1f1037d06f60f881bc838707c40e141e383de078a0efc1ef03bd09860fc82608d671e243594c678f024ab20d6c1f30359069e0f981a6835307cc0d447778f061dda38cc7870e31084e0fb8212842307dc108421783ee085a0f0c1ef03c109960fc826484cf07e4133426383f2098a3bac7830ee91dce3c187728ee31e0c3b8476f8f061dba3e9c0910fa52ba60f98ae898c30e849d94c4d830e3c4a3fdc8c70ff5312e17a881d04a520fe1f185fd277220fa41ac83507c530f61f18841107d30ee17a8255103b4e3440e4c378c7e1b8260ac631091601042174aaf811e044406048498996115c99d44998a26161424c800508aa1fc69c384cc8933144c3f84493854a0a8491c42c18932180c24942bb85760fa416040ff83f203fa3ecc0370fb1061e32781871e8a18ac42441878c9e061a3f8c5852669061e0c3840183f21fc20c3caaf030e10023dbc58d2659100630b87b70c0a123c0fc81710c260fec1f68f011e0a3c2423a8655065610042a08adb8d7e18a2200c4010f0e1e0c6834aaf982a1c6c3db86170c1a18142478adb08ea164455748a180624b623e9c1f90c9e3a8a3cace931ad51c0e3ca8006830f1f4c0b893070e061edc3c387830c2e18142478c371876188c32a86fd0df63d3c7ba83110a0a061c0c294031c620a3415288a11cb130ee61b87d3280e3b44409c7850f06204a61bc64f186e1f4c0b893071e8216147a287b71e961834302871b0b16185c24783ff07f62b6c5578d6b0ce24c641208c7e986f1c6c3e98171260e0fd41f68c1506ea1834302871b0b16185c3db848f08ea2abe6a280b3155d30563db8ec495b71c6c75448d580ca1e243c288d4955f1e143c18d4691ab350438f8d988fa7193c3e981f902e222ee35c862891733cdc18e8f729147193c31448a1812603da3e9d4070c2618142a087b7262e30dc76886050c1a4c5c2c783ed07f60cac4508cfd0fa63b22444c0fb01ad212698c8eda8ff34b1440c47f182e22132381c1710f0e1e0c309860507f60fb419485430e051f4e2898db68f6f05c43c187890ca61a5c30b86950c0a0acc24847a9911a1eda3c8cc1501962b6a200c7870f06100497383da88031b5c36e8d1084bf1e4400341db90da22c444441cd845a087a0b8d2cf02e1060e45188ba82e3097c063861d0f121e141ff83ed187a18c431982bf02e214140c187a9039a088c0ed8db31e0a3c94017808919fe08720edcc3d0c660fec1f6832a839b097c61e863103061ea406383ed07fe0afc31983fb039a076c79293171eee0cac6628f3d06d232920edcc3d0c66097c06383ed07fe18c415f817103061ea428283fb1b5507360e6825f187a18c40c187a902e2141406383ed07fe0afc319861f0c3a1e143c1846d083a30ec77d8f6b1e3a00bc6d9831104421fe43f8883311a2229c401867b269e1d541af8c60839b097c61e863103061ea40b88505018e0fb41ff82bf0c660fec6d58f728307073430e825f018e30f41f683ff0c620afc31082670c3e1e143c183f510920dd20b8c25f018e30f41f683ff0c620afc31981cd0c42187c30e87850f06184c30283fb07ea05c43d487d3048e00f400a81db080210942a2818306e21ce43d08ca48803097c31887a9018e0fb41ff82bf155e097c06383ed07fe18c415f87830f5233943c38ce10f12337c319841d1982190c20047d384be30f431881710f52031c1f683ff057e1f4c212842118763d9423d86331ed618c47b2825f018e0fb41ff82bf0f0632123e9c25f018e0fb41ff8631057e18cc3c18ce511aa10067b287d31ed505c612f80c7187a0fb41ff8631057e18cc0e686210c3a100430b86130c0a0fec13182671172312c120824704fa083c01e81232602076c0b8846d1ac1312e45c825f189a11ec61e84210c6618c41fd83ed1ee63c047b2832b1e6e)) (q (ReplayFast.packedGroup 6 0xf6c0b883d10c52193479f8f2727d23dd418887a10f291c2e1ed817107a218a4326870b1da11e5604687890f0a31e2385c70b1e4a3cf41b4817b07b605c41e886290c9a0fd41f683730f2a13146d647958f0e1834302858b1eb616143ca470b85260f6c0b883d10c5219343c387850f06183430283ff07f60fd41f6870b288a1bec2c583110a0a30e49c98f170b0a133443b88211c8d30e61ed8293288a05c43c187870df61414188870b27d21e243c2808d18723d5c797836918f330ec62582f51c0209a440f866d25ba115c3bc4c39811a1614a008f37099a21c442d84551c024b320bdc29307b605c41e886290c9a1e1c3c18f331e3a3dbc0bd8f6b0e16511437d8f5306221414a1b417b9ede4fa47b286d50eaa05ea31fc7890f0e18fc6674bb39ede1d545d9846901f91de6046845087b70a4ca2186b50d721adc61c87790f121e1431186670cca11a463c80fd07b6010c65e4c798c1a18142c58cbf194e19cc3c483ff07f633a43aa8f05053a08642c28c8518f209fc1204ca78ce61e243c28d2d1a4a1c747684c39852630e435b8ca70e160a4c3c1860d0c0a162c676940f18831e1c3c18cf300ca0ffc1fd8c40994f1e1c3c18c3919e6019414983ff07f605ec620c6450c8631049928cc698731adc14994430ef20a4c3c487870f0a33bc61c853f0a6a33ac6588caf196619c46738ca90836330c6534c398526010c0b887870f06183430283ff07f636cc37f842d1eee3c142218df7048e3dac1168591187133ae3bc878505261834302853f0a6a32fc6748ce70b1616146754ce99b063c22673c7790f121e1c30686050eaa1c742c58f6b19d218dc6734cef8d6a1e143098605197a32cc6778db3259e1512677ccbd1eee3cf47828e990e3e334e019930297f72d1c0b18bfa9987190c7b74cbf9eb61d547af4c859e4e1d5479248b99e020c443c3878311723a1429f86fe977b36e412843d18f121e143128dd107a1235622b866c8fdb22bc476429385261de69f48ec48c2f05fc0ef4293852611d475a43d18f121e141ff83f503ee189499442938c2e184c9f48605091e061c0b887890f0a0ffc1fa8cd305261934332866708d20a2c0fb86290d7e1aec2a08daf11320a7472b429399a6185c9f48605091e061c1498f271e3a1e1c3c187ed00ca18dc6ce42938c2e4fa4302848f19a632143098cbf1986112c02281870f0e1e0c14f829305420f440398075280e1fb40328d9d0ef218dc9798e4e8fdb0fd41f6867311a90f4614e8c850f12183430287ed1e120f44339871d259e162c6c847798f0e1e0c3bc860d07ea01946ce8adf16ba07b4256810d069215843de81ab03020f8c0ce8391026207145de4cd38c2e4fa4302848f0f121e1c6688cd30c6e185c9f48605091e26dc0c381711ce132fe30b93e90c0a123c0c381710862365c23a8cef197e26dc738cf1d1ce23d147b74cefa7d2061c67787ed1e3923561b988d4a80f3c9c14e8f089e8b19349e64d979e8a33be30b93e90c0a123c3c487870c7218f46778e011b2d500e3268bc6a7f3193439b4d6590da23b2661c7890f0635947008cc30ce2331a9f7c08504a14fb601588429bcf4fb46f9822b1bcd4fb611482311df54fa60b887890f06192c34b53e78c961a529f2c6930eed4f6e1a8871882430024091812105ce01f29e7c1bf03860e740ac53cb8b660e5c0e153c98b5616429e3c3cb03c14ee603a835903594ed6220840a9087210c20a53b3878a4eae1a7832aa75303dc07782dd024d4e9638386e0a74711d42284e918bbe123a747ce911d1e100a998c29d26614e361c28747270f50649e35371a696094a9b5c3c106e136ae0138daaa6d307dc314535b863e0bd29acc321214d3a7e1348e9ea6870e4c1b8533f803a1e5a70cc6310855385e70c8e1708053ae675c8eb708054cf69a5825084370c7410d533b863a0bc2998c31d04361fcc3fa92c325f20944996cd5905e14c962218246903b085410982f704d20bc440e8250a63315bc0d4531785ee085298ac1830fe9351e0188d46a60f00cc10f51f78a2e0c848fb4ef18a263bc272ac0291ca94c169d58758a6030d4c12352ff8d320bac07852fd897633827a6cf4d10c14bee1468254a5df4be438152eb89023d026a3c4771a8d4b9e129881d05e54b7e26a8505081610c4778433393ca0cbe19983e7065d351e6a38414a5b715e422b92e8a5b313cc20552d7848201da2c3c5870b12186a969c4f308194b4635f84dca57f11549c384caa55b00ac20b52398ca24f32439c873099147de019816c9ee70dfc41f4f4f864200cc1104f4d8f3a09427a5c44308153d0621f842a9e5712bc204441388ea104a789c29b005e088277ad2bf04a13bc601b84169dd7102c20485630b62186a416c82d278d3b961958edb869e062a764c4c91d8310c426f840a9d5b1b84324821e9d5315e42294ea38536094274fc22304253a4e018847725ae1142745c409081a10c426f8e7b882e4cc42644e75832e0064013816b0f8e1c0a72cc799103e0bc272ac0190f35371e35b86510e7e1cf43b2874d0805370e178813b099136ee2ba81589187230c6dbd4190e8d119e233840c9b5700643cc4d99806a105a6c5c5130a2e45e26c4c2cb020935f63288631178d32861db8ca09aef067c0ab4d6184a60bcc6acc26905ee085a3fcc7f9082d351e2288d278862) (q (ReplayFast.packedGroup 6 0x6a20c8c0430a7e10ba0c6c18d00160642552c6bb26fd2a7e23484089133024413183bf04c9215e1e68694907f16b42d884da808f011c6e34813808e3baa2c3c0470b0d1fbe0238d848fbb011c68047c3808e4efa30dc04727a9100e023861a86f7011c201437986f20f941bd47c18d660b7c13d82628f7f00c420a424f9d3e093a3dbc22304291ec60fc87be8f43173c1dd93de8f2b0eec3ac47938b9e0eec41f478996fe0584580478796e6058c57b47858d7e029a3c1c6bb014d1d1647287588e77133c2c6469d819a032c07e46418f461f7231ec3490ac21c3c306c6a70c0b22bc46445fd8636334a2c5c4151a4e1de2284c47526921de2269c51b06421f6220fcbcd1892058c594440197ae31940668a9e87ff13d420643fb8a7e0caa1fac09101810fb6284843a87a34edc447420d8862061e23b8031269250120bdc27d0425040615b8696814f07e49d04065839e1e942fe4047841a019402387890f0e0ffc1fd87450482190431e86391901019603281870202122c72780a71e3a3bec017874507fe0fec1208ee10116192c236817b051a1e243c293ff0cce115c9ab845110b24aec10e8de704b300f434e40a78202192c032818708da05ec14687890f0a4ffc053866682030404106c25900c905c604693510ef104060328171008e10c40bd8c41085a18143c487850c1a07e43278745020218a43338257041a0f441f68ee1083e134c2c543ed80ca05ec6208171041a193c0fc862927e6115c3158f6517661ad47b543d187fe0fec1fa83ed1c523dba106c17b0f121e14327866704ae1f020c3c047086205ec0b887a1188210aa059c24100f5029e134845701f901960c38047086205ec14687890f0a0ffc1fd83f507da0ae415b864b0f424ffc074866708da039c071845704d203f478e8c4d27220f442348437006e38446f5840b010e01ec03c80150446051c10e933f1ccd011e03287870f0a4b3c7a980471e3a029c311864b0c9a1b2c7b28f6f09be16143ca9326814f01940238f1d011a0f449678f5302f60a340b887890f0a515c33293cd04d2115c7b782510b0a4bb2023c065259e3d4c0b881f9030e193c3a293f30e764f34770845708d209a47b78e1d0f261614043801f088602cc2298df305ee215c43087b10fde1e6c0538047041904063a292aa80cb0404327840100c918fe0469352820301940bd83ff07da040432582b882031e1c3c286b50d9a05ec14687890c1a181408094570cca115c31f87b70f0615e42c5881306be02349a892e88f071e1c3c286b50d96137c0b8878307ea0fb439b8373083e3d7ca248f3e8f6f083c955463f8f0e1e1435a86cb09be05c478b94491e1d01963c287830c1a181431f84c500ca19343db40fd811a03f2032c0651da118fe032863f15a51e860b887890f064f9a31fd2e50c9a05ec14687890f0a1e0c35b94570cca1ce439b826904ae115c2bc8f1725d202347a6410182e2040455286288c27088c98b44398c9618a207ecf4d08a102ce3c387851a161014369406581fa092c38d87c31c7201940598d6b0c6e1e82059c7890f0e1e14059871d1aae18dc6ad40658e3603f41258064883f226421c425982f605c43c4878307fe0fb415c82b70c96122c34a40fd8c2605ec31f81f9030e193c07e945704b2107c00a8d45188110e621c80b318fd03f631f864f02f61e243c2931d0e361f0c005863f0e8a061c1ff83fb0fa603f412088998f121e1c3c2889901661c746ab8d5b0c8a315244cc7851ad61e843228c7d0e3e314a3d0c7870f0a36f438f8d508c7f1c6c792863f1e423214032c0650f8638e431b87870f0636fc0598d5c8c7f05c43c487830c961a54236863f189a4b3c24c8f168c7f4ffc22b87830c9605c43c4869508da515c38d817b0f0e1e14306860507ea0fb424592b11c8218a4a0286b910ba0dcc2c58f1726361614265863f1ad6137c31586370da63b5c1078c7a8f271c6c0bd81710f0a1e0c306860503f2193c39d862904ae1ae42c587a101661e4a3d0c7850f0634d46b9871f1ae1184e30992cf0c56226438d860d0c0a162c63485850f4131a63c487871ade18dc6b647a18e3605ec14681710f0a1e0c1fa83ed1dba1d149fb83731e2e10ac69c8d3708da1e823c9cd390e3a34da309c8990c2605ec146808d04aa202496e879318d236b42c2845491331e1c3c28783113218dc6bc871f1af522663c4878500ca1c7c6ba479382f60a343c48785113218dc03287931ae922660bd828d0f0e1e143c18d791af61e4e38e87550f264ba2309c71b0c26183430292cf0b16150444c8d4c98d305c43c4878308da4f9c984480b90160952620c3ff07da010415f4c39854a00bc10e43db807a10b20bdc3db02e205ec451c1f91145235632782830122098a45cc9c50ce226fa3cac08d0f121e14961885b08aa4ba470087948f43023463447958f2a09423c9c4570f251e5613488d48e17506441e4293999a07040b9417b87f60fb438586d506561e5414983db02e20f44314864d07ea0fb41b993e90c1a18140bd88b919fa4b3c2c5417b8e161e540bd86d505260f6c0b883d10c5219341fa83ed06e61e1c3c1875500ca34f4620829d1dda18dc1b48d5c8f2b1c2c36a817b07b605c41e886290c9a4fa43c487870f0a3dd479f8f27011a1e546748f09053a1b2c3668cb1195e507432293308f2b) (ReplayFast.packedGroup 6 0x1dcc30383eb035e1dd4347868b109906be0d781ef1d9a07cc1eb86570c3e188c35a8eab1d8e0da46018b511aaa09c41dd85cf0eaa353c76184ad118e1a5c454828d289a07440e7808902c230ea32bcecd049606bc1eb86570d821962463c2d70d4919661fc81ef07fa07cc6018b511aaa173c1dd82711a9e0b5c256865903a21fa43d1810d008a014c1238c528cb307bc60183fd07d6031c06680cb1a7e32dc34882bc84e307c45d48271191e197c3308d531a7616a41c8809f0cb109c60f88ba904e20e3404e865d1aa616a432cc74911b206ca32bc3d7035e29cc4fd88c70c52195c32c8271191d29ce3608ecc918f27ec6aa8d4f0c52192c76186730ce218fa1ebc3d71d55201e16b84ad118d1e7e3aa86e287af3b340d783f907e60ff41f5836914e60f5c04282532586161475c8b531cba0074625825f1d420c6c01b8e7d0f3e3ac21ebc3691c0e0f5c1448e9d06d2092c1fc83f307fa0fac6f3858504a63ae44038b5325f237cc72e43d79c0e07d40f781f119222e3c5ed80c50b9e0eec2ce845710be1a7425183d694e73b341b481af04e229cc2348e0694e707c4138826f010a027474e8bad0e3a2b245d5427184d207d40f880c51c0e028404e8ba6835f3b3456181af1d5607d40f883f907e60ff41f581f306d229745398ab1026a39745a985851d7106be1f981ef03e23b340fa8ac3158e09c41258dc903ca0ff40f986c91d560da45438aa314ba29cc56085c30cc6197c2ce855b026e2af45628e5d094a0c3441e828b26de025c0d74ed99d3a2b563158ebc95873b340fa8ac30d830da475542719d9a0fe40fa83f307fa0fac1388e9d0b0a3ae45a98e5d1d560c3c1b48301156109c60f88ecd03ea2b1c13486c11c0e3b6455e80a504e21c8c5394abd957a1c8c56a4ed99c0e02140fa8ac71593196c30a860707f20fcc1fe83eb0b0a3ae42798ed90d72135426d840b084214140968eb10a92104c3178ec28d830fcc0f88ecd07f207d41fe83eb0e761b2436080bd001e161426d8eb8958f2b1c390871d15912b1e563872315d91906320810e8fe31fc42294f3788f60a8407e4f33869215849f54f2f808203b23cac5cf0f29230e46187109e4f025c0874f25911e221c28f43d18efe0d242b083d10e1d3c863d1878a828f051c0d4478f9e0200dc4258414882711d4205840d0862115c3c784129e3b16bc9eb4c7d8b5e31f2751c0891d453c5e0f481ed03ce29bc0388b769bdf0d540a8856f0359378e78b8def0456378a78bc22904623bda05dc0bb1a493c3e17181269e1313e427f84029e0b194c15982669e0300dc3cd4efb885a12c42174eed87360c3a775c3a305b20a2a770c64d0d6e1d2c39e4edf8d023b7625986b29987330c3354ed98d724da21edc44307b53b5e2f187729da316b420584b71a993b1636583570da134e63278d389d6b01040774e9988622cfa1fdc3f903de0fac0f9804303120fec0c54e859c5a020c7034e718c563a02733c75d27f5395e1af82f29a3b07d40f783fd07d60ae40794c2183de07cc68e8c2102c22d8a691c1ef03e6348c612816116cd393e0f781f3163205946084e47807e03ba720c51506364c3a71cc1f503de4d326f6cded086e3d42714c1f503e601da70ec43100f138460fa81f101793806046808b1c7d37de0fa81f1017d37ce18082f29bd7021c7034ae783de07cc0968ae69bcf023475347d78362073ca2687d6820b06040824dd18b9e0eec0e84c43845a3b7a5e8d2ef05e92cfe0fa81f30446014c03f8dce965707bc0f98bd102c22caa559c1f503e6310c59f8053156535ae25a8d6a8e770a2410b40f58b56174439d40f381e6002407a4dc78b5e07126dfc07700fa12fc6704dbd952205845324db9869608526d9c07d00ee159425f84029b5f0b5c25686a69b5b0f2c2f186870eed152e1a485610336519c08645478a9618042a34d9781960edc0e94d9186921c326c2c5e303c5360e01d8192850f15ac2b1842c850b0a1c142837a9af733f435984c100f535e628a84c89aeb0b8c1094d73897e04926b8c5b927ad35b66b6847b08ee49ea6b7c3cf0bc607826b6d0f508ea43ba0bdc27d02f5226613f866882f7098c132889902f535ae16e80e3024535762ea87350ee5356e2b88d578ada102a676c3cd19d935461e487729a9b17442018d458aca4f8a696c7dd0bb2102c2b1840299cf17446734d01869e0ca20bdc27d02f6340469682169a7b161495f4d39801234d613282630426085c68583931a6934b61c98d2c9a6f194c1314d35877e34b616d837a9a4b16dc0e24d0b842e0d4c109423d847a0852680c27d02f60d4c10b4cfd897a1aca679c585099933be2ef877499db177c9f24ceb832e0182674c5d30bb21372673c5650fdd1b969ed86e50c5106161e381850bba078a669c5e10bc61a7a667c2e1072a0dea0c8c6330321333676c862b1e61331e0fa81ef03e62d5c53280cd1639330e32e86c9081932fe259868905be1aca65ec61d0cd6199c658c4b90d6532be2ee81dc994f05b420c87c98f92212a642c62f0eba1bea640c3c10bae077a63fc31b0f2e087a63ec3a127ad31ee2b3871898f3158c267854498d304b429b86bd09b1319609a8555033131560ba81a8989b0d0c3864bb38bb62eca620c5dd030a0f1c0ef4bb387921bdc3b94af78aea0d740d64ad38aca15cc0c7453f8aea))))) (q (q (q (ReplayFast.packedGroup 6 0x1dda675c02719d538460bd827d1c214d4e1848216a6a31b44365835718f54d368b7831b23b54d269d286ce9cff00cc18d8e7ea67f18cc3c1533da2ce04b48fc4f51805e3d4299bc3cd0d2633ba999d34b269d4ca618d8e589acf23546b387d2900f0ce4403446b88c611aa993c4890906100a992c539091210ba7a9c0331ea54c762c6873c9ea31e647a8531788f63702987c02d05424cf26b3c35f1acd4c3643a88bc9ea70c6c00787f7103e3d4c1105303853a4c0a6a1cd4304414c2638083c919dd4bb6293842c832f00d421b8197045a0182972c22d04394b3e17582e900f54b361e081dea58347bc0969164914311dc45052bfa38a04b48af52b1a24e04ac8ea52ab86d2095288bd203025a45aa7b7d11702563dba76bced722d5445e7b7812d222d47de9a48450a1df21849d14f77a26204ac9014f75810a415a7b7d12f025245a27b5c5e103bd3d961468cf89ebf06f41cb83a104c91f563ea88e2916b08dc40088b49eb7020c3cc40d58f6603527abc28d04393d4e6a182f49ea320247514f4da61a133279fd35d23ed3cf62bc931e9e674cdc2644f058252449276cc31d0fb1366628a93331b313b5e09491309d9b468409491529d73144c20b4eb5844601da753d227045a48626bcc0351af12b7e56f807a9d270b741bd4d798a2a4cdc6bc4e678796077a6ccc5151b3139760d281a90ae601ea71cc5ff0c12150a05ec0bd018216dc9eb446b88d6100a6f9c5d32791377604690b69b9308ac1148f9a9b730b9417580c09b3b145401a93349b3700d43cc479383ce1e4a6cad30d0991364e1cc83709ae30ef41bd40c38cda030c1cc8d709b230f2434f4d85882242a26bfc5d703b935768608475217535560f981f102a9354e1e687749a9f0a748734d47811a094a6a1c35f051a099a6a0c58f01d1109e2b484269a7f0b7c15b4d3b8116351a3c9c77b0f251a0e2ad8682839307ac0e4425d83da097269cc1eb1e6531fe0198c7e994f00d465347a183ce1e82287c77f0a1d09de252827691770ce445d480783da201a1e8c1eb07a1330e0458e92808f03a40234cb7895e2b522cac2d70b292a8e1658aa2996b0d346dc4c99811a3772648c12926412a963288aa498cb0d0463242618c9e0982418c5611061231e25688c6828f15bc0a342458a06102a121c24507ee090a647c6511ccd321613f8d3898f315846c84c55825a4b02601c34f18a92f6e2e88c7897a71aec9be4bb98d7632125d6c037043920de01e883690a716a442940bb874202ea5d5c0931e092b9e0218ae697530f3c76b4ba7879e361229fc35d0a7d2e3e1e18d5c96a315cc9dc4b4f83ee4d8a596c27f042d2b7e1ac81a895b312d40914ad589621022564c43d10661ffa562c47d054a38c2561c3e907ee0ca22cac4ad0216070446345938b2a17fc2c94ac18a36105a55fc55d0c861c3a55ec2d9056d2ac61448212954719d43534a9d85b629ce1e282b691b30fdc1f8830e91770ee42aa81650dba213610c819b064620943e5483186921c3a403c381059e30f2341c137033a13ac43d87cc839315841a481c88caf1aec9cd46238b521d2212ec2d7095a09722c1c6b50cb1114e35a86590d65098613f826084e30c744ed40e99dc203a20d7c83111c503a6750860707d603a43b981ef035e3a9c766861507f207d41f983fd04e238b40498f051d86114c236865701de1614005803f00823ae435c854909b9114e0d78ea70c9e024c76680e91d8e3c147618267051a1f4c7038e6d114a4b741fc83f307fa0fac043845508a2161422b92d31d7109c630383eb01d21dcc76381af1d4e1f4c7038ecd0c32031c138868308a6160c3188eb1092211dc3114683818e1f4c703864f0c0e0fe40fa861907fa0a34152826104ce3b0c13f80090c623a741208e291d7a3ac4248822b1bb611dc07d8a9c8b0715fc2c180c71d8e372430a860707f207d40f2861903e6114c33786310e323ac42488477109a1c8c65a8d43169e2afc3418561100e3502426c66f03ea07940f98cd715be2d746ce86830ac2201c6cd4453818e181c30c83fd07d63b0c15f84950eaa11ec66b42719d9a0fac0d78ea70c9e07e41fc83f307fa09c42c288bb1d7109c60d78ea70c9e114c146827088a7031c01781af1d4e1f4c703808301d2181c1f587730c9e0ff456a8e9d04fe098415f82170426088c10e87f725ba1154229846d08ae330c34a40e9835e3a9c07486c18c5e1a3e32781f9109903a60d78ea70c9e3b0c30383eb0eea03a432b81f90c32123c319884c8caf07bc0d78ea70fa6381c76681f50c4611ec23a8e2d1d62024c75a462383ea07c456c8d951a7e2ee438f809d013e364c64c86631afd03a630383eb0eea07bc7618623051a06bc753864f1d9a0fe40fa83f307fa07cc32b8e2d01260994750827f1d3a161475c86bd01d203bc71c800b007e01046ed823f09ba39f475882290a0a11d45968bd302c238c2074c6bd0c0e0fe430c83eb091e03a4319853315ce0ca4382465787d6188c1fe80c7057d188e0d78ea70c9e09c6130827f1db106be766860707d609c4311864b0cae06bc3b9868b8c5e213232bc6570d8226ca32cc62f0871195e0fa81ef0022003475080ed053638b2311c60707d61dd40d743d78d7a4dea138c1af04960ff41f582b70c0e0fac3ba869304e207d40f78011001a03ba138c60707d6) (ReplayFast.packedGroup 6 0x1c42302c1eb03d2079ca508aee84eb1914590865f27961b4a11ac1eb03d2079c57783970bea0f841ec81fd04e6204446f884129422c920bcc1eb158e07a40f38aef072e07b45288ea507c20f741ec81e50622011404b8111023602d446a861b1ae22c34146834d16221cec13a8b0b101e07f43fd8e33046a00bc04582210f6a034a033c17903da2b1c0f381eb14a2079475281e915de300ca5282dd0bf217d41ee83d90c9e1f4c13294cf06a20d2c1a68b231616181438d93f3164a230c3248645162a2c8403386871af518160f381eb16222c8c0f48aef0bf217d41ee8605164a210446e93b70e22313432286d516421a1c3b846058742527a0bcc1ed158e079c0f58a5103ca3a940f48aef18062c4c2fd85f907c20f74593864f0fa60994a67827f06a20d345918b0b02f23b8c32f8b210c8a1aa430287109dc7079c0f5834d16160d4459185f90bea0f741ec8b250e3e230c771822b1e0d05e60f581e903ce2bbc1d093f3198205e29f9c1eb03d2079c57783a1294108f61a5823c98070f141de94a4958f3a9460194cd27e60f941f483c5077a0f24a5285f903d2079c022809101262b1c037949515b2048c34d860b03863c5c5b68b8116f62dc45c386470ce6394423b9444958f04c42fc85f507b207a40f681e714de053c66081c3151e2a4c2dc8ac7152e535e27594130e8d53561d2866ca9a712ec20454d185c60b7413154cf84ce099416e83a106f54fce75293f3180553361e393f3833e3402601d3f3078e300c0ba860103bd4fce1a781f903d2079c9f9856f035200ec0b794cf00de533478b8b6d01fe005404894951702191c75d5495898252527a1c4111e8553360fc94cca99f07e40f481ed03ce29bca66c0150b6602440df4e5d869e102c038807500d63974a65c16f00295326574834f037e18242d781a902de135a9edc57527b509e613c94c78476084aa62c39d29314fce1a781f908161034218807100ea01ac78b8e5d0b6e05bc00a80b1037d3d6e01793f3005e3d6aa61c50302b152f61d0837b05c252f2a60c45f081152fe1cb938ea97b0b8c03b54bb874202bc0de54b9810a00743c64d71869635c2a5bc29d043952d63a5864d1dc21ce42ea85ab0b193ab645b92bb258a00dc289831d1d5a3bc2a59c03b033e36faa58c21704260bdc111943e82ab05540ac85b303853b662898ed8856305440d442ad85620ab2a57d1cd0b0a4712a56d1d50b0a4772a55c5ad0b21227e42c889f1cd952a68e587552391529e2a385450aca10aa7b5c0ed1ed603c2a4dc37f293552963278266a947130435954a18b72070a414c82911e1527e2dc87d3038552762db81c2a9370cfc41a5499829a4f5a40bc81711e1525e27184e1112d52561758122a9271ae4005948109b1524635c84daa91f0bc440c92c5158152361e282df06f5522e35b94898da21b2c2b883570e31521e35c84f309b14fb621b93eca90b16ac2b185d108055206a40840aa9070f1c195523d8aea0d7438c521783ee485c315923ca903103467384daa8ff175426e547d8ba6100a927c29b0542493aa3dc083283d51e614d82a524b522263ad8888a8ef0c3410a547585ee1ede3db8c7ea8e718cc9194ca18b9a32820cbc019032d228604588a08d07168c341425d8f0209723d0c77b0f4138460488e10a70307e49c04ceb803233aa768ced1081904263be8108a64b01049924ddd81163772551c4a11545109e2b98426a8e30a6c0448e7ea8df0a6c61d45fd853617f2156c2ad06f551b6300858ca8d30e541b854678e961cda0bdc09102f551960fb939aa65300cc99453a78e964e9aa31c31d1e25384632a8e10a8bb09fca2dc74b0ccd0c1e183823ca8af06540c64d95908e212c97c9347267636549954e7b806e39eaa0ec6b72839512e36886cb05ee1c1c178944b0dc1514e28988e7099221bc43b92bb1042365499d545184561f626cac2f705da0854111931291cf144c6ca932a849f239c17b82f31032206c95d92c3049e0872473c215042e088c13488e7043951262b18700a88b12a421d8cf70d4536762c284751b39510ea0c8748a8731d2c33247258eaa1c92a1ac51728694c2e98590b6a86b0c843cf4d078c3e1d2c7708739197a0fa468354338eaa202a986c6cd047a4c32a18c15f025d50be1a6832aa85b0f3c3bb40a78d6e029aa15c31f0a2e1e7aa13c013247150960098f44a84709a4334541f8f2e4c2a9aec74b26ba3b82a0ec74b0da1505e18e930aa61b15b438c53078a2e132418d93068f3f16143cf930d0999073601481cca82b1634074540f84fe084a69ac64f1a6950361508254a60700cc18d930297a302341b48bd08e5319dc394530386d24c0aa04c58506d218faa03c8830a41500604684549a6b003c13f8d348caf004c32b5333805e0da404493329a830fac30783f306ea35029ffc1111f8d4fde036870c8e831d0436553f38fee087a9f5c5db0ee94d3618f934c95b7194456d53e986360c7c92853e7862206327a8c0891ea14c2698486fa854f23b440a82a6a60f21bc43b92bb10424c1c9f2c61326754f7e8da812922b13fb61b48feca7ab3f0c0948faca793021c82953bf8a2e36549ad53b986ea03a2811c08b010e408a9d2d37303a61e963d288f0a74311b40c8537f853a094474f821ca6fb0da48ee537b8642087a9b1c3c906514d7639b93578786)) (q (ReplayFast.packedGroup 6 0x9d62db85b30c12039c1a780af008e00e40f681e7035205bc133827391ea0052133c071080d039e033824b03d607b40f38a51162252fc589824d161e35ac07382730b6616dc58d8267162d09ce05781ed03ce07ac5288067049652fc589824d161e0f146b580e707de24640df8c910651099e0f381eb074a2c942fc85f51726237443e826718a206fa133c1e703d62c642d7827481cf079c0f58b1903da29441338cc104ed02be023806703d607940f681e7001e023c05780e714a2045406d8b0f049a2c4c1cb8d7104e5039e023808f01ce01c40348303037e16cc2034303808e039c047807100d2053c20340e7815e011c04781ed03ce040c1cb83a5073a2a5c0738a8b0b6e0c0c0df40e783ce07b402380af00ce023c0818397150e093454080e7151a0e9454b839d060606fc2d7844d15250c0e0f381ed00ce2a1c1268a8115060f741ec8131033e053c4588a8f14fa2e4c0fe821191ba208c18141038bf217d40f681e7037a070c098814d029e16e45418a8f152e040c5c940af808e023c03381eb03da079c0578a5114fe0e8436940af808e023c033824b03d6079c08a80dd015e0e8463094bb051633041088b1904ef2c5c13ac44d163d0846037814d042902be023808f03d6079c5868071081201a62db81bf029e102a023c3f5008e01c4034814f015e02a420384bb04ce0fc409140af83ce02bc1fa804700c601a40a187b500de0534108801512be18144ac406987ea011c038806f00c602bc1a7806703ce01a404b80a9023602dc30d827504ee0f949eb8609035205bc3b8824d0f6b256c00a477192c6005213bc34f0c3617ec1f081e503ce0dec1d2839d0ee209346008bcf180a09dc5f84771869e079c3b84275808e01a405b811b01520fd40388063015e0d3c0f38281073a09d43b8c95b002a05bc0a3840684eb011c03483f500c602a408d827505030d3c0f281e727ae0dec30483c503522574a65427587ea011c0378069016e046c04b85fb07c2079c1f283a504ea2f945e58bdf17da09de0fe93ae84eb019c12582b68373532c0d44069837a06fc1f8860b0245011e05783f5069e019c12581ed03ce29fc03481b915d206f40df8a9107ca0fc41cb83a50b6616bc5438a97151e5324549824d098e1c845408f5d008e0af20dcc06903da079c0578a7f07ea019c125814d029e06e454e8a81049a2a1c1cb81c304ee16dc54541b983ce07b4541827514fd01a60f681e7015e29fc47a83f503722a2c0588281029a050c541801500d209d613a8a7c850307b40f381b9151602c42db80af14fe019c12580bd27b20f941f88a87049a0adc54041b983da079c033824b037252fc543427788ae01d420341b9815e025c0f681e714fe0fd41a78067049607941268a81153a29f40dc814d029e06dc5418a8f291a07f413b8a948373079c0f6824b14fe09345408a9d14fa0d3c0dc839d150609d610886048373115c0f2948d04ea4f5a057c3f5069e019c0f681e70742318414088f50da602bc3b88609037206a401d94ca8ee307b40f388f527ae050c0a7801500d6101a369c24b03da079c0de8cc1038604c40a78a930b722a3c54b865d271e2a1a32ec5f90bea0f6439094d687eb07ac0f681e714a20fd4140c3a1016a0a0430581c287eb07b40f381eb14a2019c1258b0d07ea2c4c1268b0f078a185e16e82b68c0b07f474d43f580ce092ca5f42a7872e0dc2140c0b519c109ce0de93cb02b1099e05b949c80cf3a9456380670122024c133827303ce07ac0f68a51292a002414081210c1612ec0e183a129a90a060f381eb03da2944a4a807319be36fc1f881c30b6e09d62dc866c84e7099c7528067012602440078009158e07ac0f683c703c217fc30185d70bc24f3c0e183f1024601e45338a61080a113452f42679d4a019c0498091158e07ac0f481ed03ce2bbc52783c71ade0784a4a8b090c061784582812302422bfc33882dd0d36394423b84431e8d095e0888272846b00ec01c939c82f300e401d83c7273902ee03b834d2979019e03383c7158e3a940f2864f02f21f4c133826505b20a041bd835106960d3411a825704ea02ec03b800b02a902ee66081eb03da299c05d81c514be17fc0f180eb089a298213acac700ce0f1c75281790fa6193c133826505020b640f2837b069a0d4411a8257007601da12bc0df19c2182c30181c52966078a11ac2d9078e07ac0f481ed149e037c6708cdf0c0608d401d81e282f33a943278067158e07ac0f481e503da05e4140828304f635c413a8257149d09d61e381c31ebe4f2c2ff861702b1095e03383c71d4a05e41408257158e07e41f083d50bda07ac0f48af504e6031c01c80e115fe00540bf81df06ea178c38d8b090cee0a9c3ac423583d207ac5838af115f619240c28ad916022bfc2148f4282f33a943278067078e2b1c0fc826302f208d406f8273878e4e7401d8106846b2b1c75285f507c20f741ec81eb03d207940f68045149e29541cb861b1ae20d441a68a5914d6294c0fe8273101e20443fd88df047221043228a6d14d216e432e83f5038505e60fc81eb03d207b416e82ab149e4e740f08c910bfe4f62033cac71d4a07ac0f681e714a2019c32794d102f207ac56381e903ce2bbc1cb81e50c3635c41a8834d16222c8c5858235161a09d40f581e716462c442fc85f507ba181459288412836) (q (ReplayFast.packedGroup 6 0x3645bd80dd002a05bc0a3840a80d324ec063834f049610ec42a8801046e08e414e81fb08fe2dec06e801502de0cc41f283bd00d22dd41268b6e81cb0d3c08380e50d662dfc5bd866f0293104423f40e7823623ac0f381e9008e0114033808f00c600e478b81ed14de01bc5b68b71127617ec2fc83e107ba0f542f680e716f6037400a843d02de0d3c42a8801046e0a749b99363170d039e08d886b11d6011c0f481e716e2023c0f68a6f00de2db40318f17018e019c2fd85f907c20f741ea85ed008a0524464870f1706039c42a8801046e0a749b9847f170e1bac06c40e78876039c20886f116fd05263fe8851046e10ec073829d08224dcc5bf86f7170d046e0f381e9008e0114033808f00c63c5c0f68a6f022e01bc5b680ab170204542fd85f907ba4edc427814916f6046c0738b870daa1bac5c186490e1d052642781e903ce17ec2fc843d01cb24ec32480e48237213c9db804703d2079c5b8808f03da29bc0378b6d00c63c5c063834f0bf617e41ee83d50bda011433b80e70daa4dcc476886d08fe10445bf81070de21c3c5c140e781b210ec32493db170503662088b7f02fa0cba055c1e903ce2dc42fd85f907c20f7432380d9046e0a7405540d98c8e1ffc3fd8833115a10ec5518c67081e2dec33786731d222e1a031c08f008e019c2fd83e103d207b40f3804500c603645378f1700de52545b68b810c8e039c5bd8ad91ad60b8c5b88b6f02361fec45686a882370f841ee823704720a6c1378df881cf191c0f681e703d229bc12585fb0bf2039c5c383c902362a8c6338b710cde0b7415e411b87920d3c4598833087610445bf817d0dee0cc2073c6470bf617e41f0867101571a9c05588b2817717ec1f083d50bda19c435387ed0eb1018e047806301760f1c0ba85e103c502ee031808f008e07a40f681e714de3c5c49d806f023a046c5b680bb0c8e19245c080e597061acc34085750cfa1b9205dc1e9008e079c04781ed14de01bc08d8f1700ce092c02280bb14e62dc414d8e4a817707a40f38b6d0bf617e41f083dd159208da055c8330879018e047834f008e019c12581e903da079c05580e500c601bc05d8b6d16fe01c478b810701ce386415d8f611dee0a745b840e79d5e07a40f38047011e02ec0738b7a820f19245c186f118f5039e23b8e2a81cb29bc0c28a7881571414055808f008e07a40f380d91e2e2dec2088eae81b3023c05dc3c702ea4e72055c08f069e011c01e8429085e10c43198f17078e05d4198408f808e07ac0f481e715de0f1c047939d008e023c0f481eb03ce2bbc1e3891703da293c01d817f002a02ec57982e30156095a05dc1eb03d2011c033808f03da293c12580bb097e036409183f105ba2bd4126938f15f103660f481eb03da011c527803b122e079c577817f011e00541e380ad03c22bf42eb85e11606113457f40bb807607ac0f48047122e079c577817f00ce023c00a81ed149e092c03e82e7153a2bd41268af9194a180c2eb85e102462c0c57f80ad089a2bf2047c1e903d6011c48b81ed149e079c577803901b2041c0f481eb008e07b452781e715de037c57a8067011e2bcc1268af9078e04540f280bb06f60e64640824b065a077c1bc85e30d764fe205dc1e903d6011c0f68a4f03ce2bbc06f8af500ce023c579824d15f2092c1f7938e811f07a40f581ed008e293c08880670496023c1f78178811f07a40f5804703ce2bbc1e38328808f011c1e3808f017605fc0ef85ff03860fbc19440bb811e011c1e381e501ca0d2c1ce837b017604540f085ff038502ee05d8047073a07ac0f68067049652fc1e381e506960dec07382db291a01dc01d80390576078c5d383310bc2192c9fd40e7837608f2072c0bb011e05540de80e7046a02ec023806703d607b41cb814911e6039411e414981ce08d405d80470292019a0dec2350176023c02383c700ce092c0f581ed037a0fc41cb8a73047a095e091860303c106f605d808f02ab05540de414981be03640f581030292005211eca5714aa093452e42358176023c02383c700ce092c0f283a102f206ee11a94bc83731874332417987ee08f41454143846e200446640e581ca005205dc047078e02ea047c047078e023c05dc34f015305d4194408f81ce011c1e381eb03da02a4088808f00ee23cc00a817f03be178445892f28153039c02383c700ce092c0f580bb016a02a408d94bf273a05fc0818257123a29cc0a14149923a050e126891e8207249400a40bb81ce011c1e38067049607ac0f281ed017601dc52a8a9d14ae0934a5f8a5c81cf05e402340af878a3a4a034c2e30515011e033824b03da079c0238039015e01a40738103028604440768a7f051a0b641d082808287019c1258047007202bc03480e702060d3c0f381bd037e0e84304895b0371040e0f38143029a1ed40dd83a105c602d403782150515039e034804700ce092c0f581ed03ce294458680b5022a0e840de8cc103860a2c0988b1f0b6616e465a8b1b164a186c32e8b1280d302bc023803903d607b40f3826900d20e74073891914a204440a481bc81cf0e740a69499037a16dc5574069815e011c01c81eb03da079c034811111ea29440dd834f02de050c0a38e5c80d302bc023803901ce040c0df8143029e06ec038806904cd06ee0f681e704e5040e07385b30b6e09d40dd82670205) (ReplayFast.packedGroup 6 0x3762099c3fd07d60ae40f881f31e92124c7358e8d172a2cdc099930e854711dc1ee8f4884770ff41f582b90c0e186424781ef03e207cc78f8f111d0e399423b8377172a2cdc5f3813302c632e211cc1ef03e606240c583110a0a08d478f8ac51e2108d675181e5a57a3c4a0f1c1f503de181c30c848f07fa0fac15c80f31c8a394c71f8e3b07ba0a740f181e526c9078e7298e3f07aa3892064c23503ea07bc06481e319f20ac4348868d04ce08e417141e39d42064475881e30476032401c8191046a185430383f90c32183c1fe83eb04ce163432886bf087618bc123844b0e320cc42a48ec71cfa07cc28d8321168a31246818d1f00b219246f841e3819208d40fa81ef07e60fac07680ef0d221a340f186070c1e099c2c682398d7e10ea0f2c03703de07cc96292bb08324acc28293e681fb05940b48b0e819306e40c88e0107d62af43038619092208e471680c908ee3ac2064c269054613ec2d7885f01fa1de434e838307560a6c14880c910b2216c77792c503ca026412f41e583de07cc44e87bf1b9607d40f781e503e610c402a84ab1bca043c03f81ab041e0f8c1a08bf28b5f13ec0f981ef113a09a422b8df7013e383470a80371d460a6c40192c52576105474c8bac89f707bc0f88b9501962dea151c1f515560a6c75042398322181c30c849107d62af4700823507f207d40f781f107e60ff40f993911e2238fc23b84fb04722a3453082a3017e115c0c38cc3280a10c4282816310b23a1c95d818d06224c4c111805900fe37a2151cf1108ee07c40fa8a7503de0a541518e0f0b5e2aa405185b3881210c43c745af9e32192c0f881f514ea373430a860707f207bc0f283eb0cc6198456e869b0d320e442d4862f0ee61c64791871b0f221d1c3849386847313ec23b866f0c0e07bc0f883eb03e622740658b7b0b5e383c325809f181a198c3308c170d361a6411c8c128b5f11dc01b81f503e207cc05f8457030e330ca02843100aa21646f492bb00f201fc01d82231d0e059410f44fb88ee07d40f781f103e62cdc5558be709f602fc22b8187198610c402a81631bd23a1c01d807889f707d455581f1172a19bc30383eb1c1e192c04f8cc90cc6198466a869b0d32334411cc3910b5218bc463877311561c6c6db4235832206e4134860707f207d40f883f30c320ff41f581f3091e0ae468e8289046a3c7c9c88f111c7e383c1ee82a5172a2aac07d809f1bd208e470e8186846b06e414486070c3206442478d1d1c020ff41f582b904d207d40f8823509f63d2477f8e531c4211dc14d85ae89f708d41fe83eb057207d40f883dd09f638ec6fd829d0b5f2e5404f8aaa89f70ff41f582b903ea07c40f9837704a22e5459b8aab1006027c96292bb1c1a38545d68b3f08621efa11ac2351c8a3cdc7a4423987fa0fac15c86070c32123c1fc81f507e607cc78f93911e2238fc1ee8239054a061c01d8b37155601546f443e1825a0b8a0c8c267032206e417186bf28ca18c476141bb8c964da20c8c2e303220ff41f5866f057207d40f781bb1e5e38b20ddcae707d6181c33783e10c661ddc30f861d03220ff415c826903ea07bc1f9860f010206ec0798371083a03a42c887390cc610220ddce3f1c76390c713829d063606ec73f43d587aa389a1f0c3eb0372181c1f9860f06e203a42c8858d0d7e51921eac29d04a2200c95d880903ea07cc0198dab296e3ad46e9419184ce181c30c866f018e12541ea819107f20fac19483e10a660b8a21dd36903710f8635d863303721c145e387330e6203a21eac3d515ce0b8e30383f30c1e0fac17143d587d6181c33783770c32031c24a83fd05720fe40f781f3066211ec59b8be71952058474b8e83063a3a221bbc3f907e60ff41f5843a837307d40f883f30c320ff41458377153e02fc008826707aa193431483e1087a18c40dc443d8c2a1864225443b85420a949c843f583ea07cc59b8aab00a630ca1f6c1ef1c9e2fd21f0c1f503e202fc00483f907fa07cc96b41b98d661d2c0dc43dd88ea11ec72243d584ce181c30786bf0b1a08ea133c6070c1e1644133437787fa0fcc181c46905150b8e1b89414857b00bc0168e82856307d40f78e46850308c41168ed484ef38d43158e4c84eb37843158df084e7382c3158e1a84af07d40f7825684cf03a41f983eb06ed095e5f18257154e0344544425783ea07bc6ea423d86be03a211dc3f307d6078a11cc2391e92391479b8f1084730fe40f783f307fa0fac0f982351e3e4e4471f8e8708f60a946618b3702c62f9a11ac2351ca638ec11bc29d08ea03f211ac4771e6e03f414d8efe83c70dc407441bd834213f40ab41bb8006000477a418589f61404201417f9ab61c620bcc56d1b7505be11d8d7500fd05560d481478ad215bc26c411b8ade0ac208ad0df08ea4362083c20f0da1039e1b491c081cb0f9c1f2830e81bb0f1c0c781dc81b7077c0f080d9807e063a054c77526be1dca047c355029a06a2034c03b0311019e2ae80570c920fb40864063a3f216149004047811e0d3c02383c70151011e0318039011e011c0f481ed03ce29bc49d806701b601a400a40ab882210ea034c16f078a3402033c1e9008e079c04781ed14de01bc5b68063022e0454088807112763c5c01c80c7069e019c2fd85f907c20f742f6804516e202ac5c0811b10d6039407386d500d2)))) (q (q (ReplayFast.packedGroup 6 0x7bc0f88a9101322dfa30dc1f503e6002c03c460586362dcc04c8a848bf70c6ca58409197d6058459d404b83ea07c406280bf0122012a2fcc799258d17d6325938289f70fec01980351ddd1346444825e892f00849fe44239d923ae220dc59127711006279949087f700ec73e43f58426503c02543ab82560eaa12bc09304ad09d65a481631a3d052e1f586310caa181c31987770c2a0fe438c82750846187c0fc803b0e961b34365873702960054268812e80a307d40f781f315120144528427780761854303878307f509d60fa81f307ea01fc200827500760fe41f5840107e60ff413b84fb07ea0a0401d83f907d60ca424b8ccd00760fe41f583290502106c18f933f1e05125e0fa81f3092d106e0fa81ef0636106c5e68a99019a311213bc25704ed125e5598a9900aa2ca2200d40f07eb0fe40fa83fd03e6236c123425787ea095c01c840087eb0fd412b43fb8f0a151212bc49704ae0fea2d7c6330d1d095e0fa81ef1bb6095c02080ef092e0a041fc83fd048e16bc666841b80760fe40fa81ef07d607cc18d832916522f3454c816300aa312420d8ab28b5f00ec1fc83f307fa0fac27dce711d1d125e1fe83f9057b091ca0742579bb607d401d83f903e20fcc1fe83eb1d6210f412b8e83048e3a3c21b822d15362e2415e8e8126ce09fc701809d18590af61fe83eb07f200ec1f982570c563a3a12bcddb1d620af46ed843d00760fe41f5832907f20ff4123825716563a8418d822d1e61100630381f503de1864077840101d90326064805e892707e4a05443b9c2a0074735442583f200fca054419806e1e5c5d644018566123a1fdced50c563be21eac26f10bd0a061ea82811df10fd60fa81f314f50f8661f8c6b01a22f621eac229188507963a586cc820307949a7403b9d560f5401d810084af18541fc861907fa112c1238ab28203040409683f903de0fac0f9825703150f560808ae70c2a186422592d885630ac46eb43ab83e207cc27a815686ef13cc26d42b1802e37f212bc1890a6e0caa11ed37701ad08ee128878305c5064623a91f682030ddc12883ab03e607bc080818d0a0a095c0c4819104761bb40098aa5001e1adc0fa83d500ee01e411182b1082e08f44258ef31eaa4d1c61c8bad1eca3922158c00f081e181c30c8037006238ec24782b0847b105c7458847080a4be498d86cf099a0bdc2bc823d05e50f5620786150c323adc225840b09be132473d886f1bca4b14956419180262a9400781f503de07cc218807908163adc26f83d5086e379401b8f3308da03bc0c843d5899221bc9628ef91ec600dc95c425783e607bc080818d0a0a0eac1288377081e185430386190046003401f803b07aa2a9424b844b0de6102c12b84df1bda3ccc0c882bd886e3af20c8c3e11ba504061d5825106ee103c30a86070c320ff41f58101001a00fc01d83d5154a0afc24b844b0dea1acc12b8ded07ea064212bc61907fa1acc1fc824707d60afc12b8e3b1ca6374c7268d5f045a316c3388c5e82030eac0f781f30202003c0c586f907a904061d5825107f207d430c83fd03e6040403b824103ee0f54552861d0dea1acca2e83d50c3a094435b83f307d60af21eec74b0e7104061d582510d6e0fcc30c83fd07d6040435986c10ca21d7415ec74b1c0904061d5837702020ac415e86c105c50af620786070c32123a080c3ab04a20af41fe83eb0c5e1b04328875d02010af61fc83fd048e18541bb840f0c32112c30383eb057e125c1ee8377057a06460c88dd2857b0ddc6f68619081e181c24b83fd07d60eac15f8251057a0fd61fc83fd048e1854207861908961bbc37c840b09be0fec2088401086e0fd477c82a51ec510061fc83fd048e37c46f28df5054a30cc65d8cd087f700c40fa81ef198e1004799805907c311f46fa43ab86ee103c1d543dd84ae38ec7298dd31c9a08b462d8c310cea31621d5c6150c0e0fe40f783eb03e61504195818c86ef094475883770c660af21bbceb11d6e0f74005800f07560fe40fa81ef07e60ff41f581f3065606341bb8e791cc629ec1ea831d1bae18c42128e7701de39cc12382bf1c4a08b41528c2e86ef141430383f903ea183c1fe81f314f60f54210840b048e137c264887710420ddc17b8301042a3a721eec3fb1d610f5615e8250875704a40f881f3273d0dde179835f28290d0697782f2857b029c17142518c0e350211dc0a707c108e600c801d1b9d078e28a851b1eb106e63038619092207bc1518cc71a1e05846084191886e3932099cb49168a1b5c5a640c98f5a1e32025c0c900963a82064c0c9001e00241fc81ef07d607cc0c4818b065614dc171404b9cfa064430a8607009604cc2a480c9001e521c1714133837207dc5528266809f0c6c1908f3a80970fe41f58329006603240078191037209a402781331aaa0bdc107804a809f3ca4785860703ea07bc30c83fd07d6123c15c8f3501e60a741ee82511c85012e18d81f3001207d403b80812652376c0fa81f300962a640248b28809707d40f9804f0096296a099c0c9032209a4004808103c6003c0f781f30266062c11c85051dd23bfc77788d106ee2ef2099c1f503de181c30c848f07fa0fac15c80f3001202040f182a3057a08ec099825105360a8477f4251810200240fa81ef03e6094459b8aab17ce200c96287bf083210c402a816300f2) (ReplayFast.packedGroup 6 0xafe904836923dd0af64f08014807300e426c420d881a102c22b820c8563003c00580f0807300e4a4040af807202ba156c0390559061601c8184854700e4a4642858072524a140c039290909de01c8d7084eb00e42354273807234d20bdc03902f5099e01c932684af00e4784425180720a1211dc039190908e601c8db2846700e4673420f80723b420fac039199d07ce01c8d4c83e300e469641ef8072204a0f1c0390b0d06e601c87ee82db00e43ee414b80721f0a099c03927e103f601c840281d300e41bd40a385ca33f204dc5850fe102667a7932f0991024605c8f0e80ff062c027c34f0359012e01c812d088614d4214842d0c3e012c2058c55107e12bc276947c809b18cc37d404b883a1022024c3690bf100e630383f30c1e0fac01c841a80771e245d04039809200ec2798deb0076137c0268eb100960fec0f180350c0e183c2c680e906be00e43cc878d0e062024962931b09920fec01a803903ea07bc65c846d11a2392412b80f325f63c5201dc04b0c2a00ec303804d0a92013c028807f1d62379c1fd804b007200d40f1878d258a0fec01a92b680ff0fec02586150076181c0268549009e014401c82571d0a01fc01a81e30f1a38b496288d080ff013475840518d7e1352027c04b0c2a181c30783f90e3216343a58232809b0fcc1f5804d01d20dc40f981f514f60fe41fe82bd07d60fcc074837506e200ec02583f9065a07cc0fa8a7b0c2a181c1fe8249009e187c0a580fd001e01441bb8544809f07cc0fa8a7b07f20ff412483f307d603a41b883750076012c19680fd04ee0142026c6070c1e04cc2c8858d0d7e013c9c1804c80a3024404d404d8c0e183c2c8858d0d7e04cc025803b009a2f6c02786290842102a027c3eb0076012c1fc832d03e607d453d83fb07fa07dc9e080fd1d42013c4bf404d8c320ff435983eb0076012c1fc832d00a207cc0fa8a7b048e01fc12b82bf0146026402641338c0e183c3268590812302441fd40fd850237c46f0822b1bc9026e1fd81ef03e6107a048c09102d205949ca409187f607bc0f98b2f02c22f5a03fc3f907d600ec198860707fa1ddc15c809100a2028c04d807f0ce60132051c61507f21c641f586070eee0fec0518d23195a347c62486730c8a3d8a051c61507f21c641f586070eee07bc0518be117fe2ff433986d71ee1028e30a83f90e320fec0f9816304ea04cc59486451ed101461fd81ef03e601445fd8c20812318641fe86b2809b0fec0f781f3009a024203fc07f07f5026e1fd81ef03e6348c0b48165164d02661fd809902d205949ca82191d4102661f5860700961ddc1fc803b06620fec691867300ff3a841908f7080a30fec0f781f3184205a40b28b20809b0fec0f781f301f9012e01d83f907d60ca430a8607009a094417182570f061aec9c086330a86012a026c03b07f20fac194860707e6183c35e804d06e2099c07484f3081a102c22b843100a218cc299870527a21cc400993cc80a30fcc1f5837101d215e46f3803909f61e6c425886100a2141420b92e91e210146133803b07f20fac194860703ea07bc30c83fd17a60ae424780f30097012c716404d89e61af49c0804d0c0e183c2c886550f0a18cc30c83fd0d660fac12b82bf081610f4a2e840d07560fe40fa83f307fa07cc187824100ee002413186630da101361f583f301d20dd427986bd270218641fe86550d661e1431983f903ea07cc20584db087a002ca2e92d680970a8c3038619092a0fec0f983ed037205a40b18b40807300e4024c469009500e603f8e07003a012401c809b02d901260268e0700a20122026ce07003a01fc0fb800300020fec0fa81f30756013453d843b1cc213cc969840b08ae10c41fa822323ee134c23a8e790b0639da03fc273003e3a72026c2390561012600e80171bae07cc0fa8a7b1cd60fec01d86150c0e0fe41f58e6f0a8614540248329009901461fd803b0c2a181c1fc81f503de07c41f581f3075601fc196854500a101fe1d583fb0076185430383f903ea07bc0f883eb03e608ec31983290a860146024804d02c61e1c04c8a5a809b07d40f88ba101322ada024c3fb03ea07bc0f881f302d21e2404c8dbc80730124205804d0072140c6eb4039814610240fa81f314f6186c03c803900a20eac7358e611c4a01fc23b8e6b07f6329c18d8e6880ff0eac73583fb0a0a146c2088e7900fe1af43f184dc814707d40f781f1151202645bb407f83ea07bc0f88b7b01322a32028c1f303ea29ec1fd803b0c2a181c2a1865d0d1a07cc0fa8a7b00fe186c1078d54809b07d40f98dfd1b9e0eac53d80a2809307bc0f980510092013458a40a387d60fe41f983fd1c2e0fec01d86150c0e150c70a85150cf9026e1fd861503ea07bc0f88619003a005c04d840501461a0422585fb075639a43028e608bf70fec2fd868d9cd6145473745fb83e207cc0ab815d001638a4107c20f00020fec34685151de617ec796468d80020fec77785fb1e511a060fa81f103e629ec6eb830d02b9028e01d83f907d60ca204dc1f503de07c40518a6f01362de2051c1f503de028c04c8a8a82db197400b801d0076185430381f503e605b453d84211bae0eac11d854482db10c400083fb007618543038543075639a47358e610636105c3e4816c8cfb0fec01d83f903de0fac70983291c1a0c6c5fc465d83ea)) (q (ReplayFast.packedGroup 6 0xcd41f781650aaa151c0cd87cd28321d242d2859b0b52261450b894b0432371c4da8111255d1bde49189df13da27944f081eb0b4a12743be838b0aaa510c41e46f58b76100c313862503f20fbc1f385d30bc2177c39b837327ae1be437a89231362277c4a289ed13ca25842d28391026a0edc0b187d68deb1bd437b46f981c64aba37bc91f1282270c4dd895d072216a409a816507661f5a37ac6250c4e1cdc37a8993131a301c4c046f5843252b45208931117628c2379c403001a01f403b84bf01fa0cd44be89d70efa24840f589c70b760114009800d080a110c27989cb00d216940c789d102ca15540cd81810a8e223c10c849d094a26bc4e68cbf13a9151e8c2918d0a26461a05bc71706ba0d6c38a835706a202dc20643899236086448f40b780260564201800d00fa01dc25f80fd0c0e01140fb81f9066a0fbc1fb80b705163494221854700d2063c1c48a2b13c6273c4d1892d129e059409a81fd22310e26009800d031e07dc1c48683128a24fc4a1895103fa16e40b29118871307dc490891d125e16e40fe91411b1644f205bc403001a01f403b84bf01fa0cd404b80b9016e0444957801302b2181c006807d008a110c2a38069031e0e244dc89e3139e24b4515894f043204d43794389802600340c78389128225144a18951122e08642dc86f382ca446a1c4c5a30d06248448e85b903fa0e222a3c98912361a0c49e40698bba01a42a346e586ca173c1b486bf839e1e943ab46a78f020b5441a46918b92173c51c460b83ee0534187443b8026003421d85e10bb2182c353843b0d7e12342e986030806180409985e10bb247d434086910da70a7490846bf8876174c30184030c0204cc2f085d923ea1a04009800d0d7e064c348829b21851afe30585fe8d4f064c2ff46918c4e004c0068625065e062c307834f06560ef44d9873f0c2b0da490a460b8876180c20186010266174c340860b0c2a1a4414d829d2202121c88846158c16057c1978627002610ec2ec85d309ba180c201860102661a048fa831b0c2a279414d8515220d182e8fa860b087612340af832f0c4e004c2ec85d309ba180c201860102661a0418d861513ca0a7428a92a48c1710ec24686010806099c30181330ba61a0493e929b053a185221dc6270026003431081d9087610bc8fa860b0bae075c26e832f0d4e0c6c4f291ff0a2a481a353c1d90c16075c8b7460b8c42003421d842f03b21a04046801101ee183c353860b23591a9e21d800d0022076407b860f065e0a3407782dd23ea031c2dd8681011a07e418d896118760eb41b481d10fd623bc3ab89ef079a0ae43b192148877076400680110ba217742ed80f7051a10ec348d1f50c2b057c1978681011a189c312831b13ce27bc61d835f0e461cfc90a443b801a00440ec85dd01ee176c2e886270c4a07e421d873f0e6e0efc6c9443b887648542e8868123ea45bc1b4853113f6161490341d98c4a07e431081d90c2a17442ed86a705761a5416f8a73056e0efc34891ff0a7645ba348d1f50c4e189439f831b13ce27bc34889da8d4f18542ed81d90d021894310869f0d7e440487b91110a760a7435346bf8c42189430a85db0d3e0764340829b136e11ec94d928b0a761a9e2ff832f063626c230ac1d90c42003421791fe83b318540ec81f90576189c31286210a0a17442ed869505be0adc1df873f218611dc4508a2913ea1a46391921483b307e430a82bb0cde189c00990c308ee287c35384dd240e14548b781f90576189431086910bc60764354cd3f0d291a9e23b828d006e16ec340808d0af217542eb863f08aa28a43078969075a2164430877b26e60cbc3d992bb0f3a23c44f080d7175a201c75146158d02189c00986250c421a9c14d829d21ee444434f8cd30ec6176c2ea8615222a13748588369220e161472046a78c4e004c3128621136e11dc23a91110d3e1d8c2ed85d5222a13744de8585220d197631380130cb91a76180943e8d370ff40fb81f901ca0ae2348c013001a1894310818b0c1e064c34f868d869e0f24195468183f207dc911862b24d919f639586648cbb15ac2b284d88cab100c0068621085a38642ec861b890203f230cc46908191856009800d00221894310818b0326183c1a780f706563644888460f802600340c593b30325182e8c6803703f246640fb9181001a004407b80ef051a17ec20c93ff209d181e313801309b2174426d46058c4e004c00686210a5a10bc2e984dc8bff07dc8c0862b23691066114801b083117ee137801f26964fba253c4a70b4a042c3a394190f7516e609e813b122d161e0fb82428a93263c4c886431305151651284111419037606e81e089f7280c33b89b289a707dc073848f83ee47321cac1f703f20e5414542d983f20b6415c446b94e626f221ec58523c510ee0fc83788807100c232840c88470f8c3ef81b0857f07e415f91e2883f01d49e0410f80ae043a20dc0450335100e30585ff04ad0ff60fb88d887f73fdc80a831d2009011e0fb80471bc63b4c1168dde87f30d1c322870e87eb0b5c08641a586aa06921f9c12b09ea00e21f6c5d301f9052e2e985ab09da099c07e814b1e55013e0c581930ade013a1f5c81910de370a1d5c47b113e11521bdc129033e062a1bbc5131032207c962887508450cc62dc83a527ad0cb626c8df309b90b8e35c84f30071) (q (ReplayFast.packedGroup 6 0x16ec07e80bd130e172c2e285bf132a262c4c687730e561b442678f410a8102f638b8403016e16ec07e85ed0bd6179438a8627001a18841ab8351066a0f9c05e89c7139a172c2e285bf13b227444e98773171e1cac38d89c90da2275c1d48385099e1d1c2a088e3085630f425f82d311f902f61f3833506ba0d441ab835b0e2a01a405b80bd0e2e100c2dd80fd07de1c3c14085cb03390a0638181f913c20bb41b889f4833b01a41a8835b0e2a02dc38b84030b7603f41f3833506ba0d5c05e870f0e0617a42f385bf0df212fc384828105a604c40ce87d10f4611e408646f9816e16fc2e2835106b61c5438b84030b7603f41f3833506ba0d5c03480bd0e1e004c006862108561cc4a6186f88e63189c4f389ef13ca1dcc2a0872b099e1b42387c1f700b2014c117859f0b9616fc38484bf024e284450482ed171e27c2384c8ff122a24341768b8f1201167e50284bf120d08ce116831d246508be75382290462490a05ec5ed0bd617942dd8013001a00440fb89231242246c49585cb0b7e24e44988773171e1cac38d8103126e0bb41d4837f0e061d1c75388e3045e30f205bc1f703f20d741f783f7016e08cc479892b0946167c49480bd060624720e2c057124d02f61ae8233016e24ac47984a30b3e24a41ad891b06ae24841a8892300d21c54313800d03ee18840fe80bd0da21014215892700ae1cc439940bd86b60d74119891b06ae24840fe8269016e23cc009801107de1b0c0ac892d017a071237cc6f90e0516e689c822d227d071620181f7038a245c2dc809d2069167e1ae88f306b6246c1ab892106a2248c0348403002600440fb833507de0fdc1f384570b3e1b0c0ac892d0e121c3c48e80c103fa07142dc90348e1f004c006801103ee07e432f874b12660dcc08182ed07520dfc381825d04623a9a2cfc8f305a607b40fb81f9066a0fbc1fb89370efa0e2c2d2859f123a0a2c04b874911be238c3d18c3d02160ec406392af123d167e22b862504d219aa119c0b700d21c5c0fb81f906b60d5c1ae833507de0fdc3d987a512fa261c47b84a30f5a0a2c4bc8387059e08cc4c280a10b3e1b0c387459f92fa100c0098159131207142ad813b0b3e24f46ff87da8467100c0068621096e03f42258405085e262411985dd0bb6156c4c68959132a165c3c947ad86b61e944c380b711ee128c3d6846913091eb604b835b11ee0d5c4be835112fe07ac00881f9066a0fbc1f3845701821c3c361874b0cbe26241b9898f0ab6167c4c0878105ae1ed2387c70f13251e963d280b700220d5c1a8833507de0fdc1f3805311fe23f448387ad012e11a448280c1093a1eec36189130e1f0e2c2d2870e8f7723f40f5862703f21b44484874b0cbe156c2cf8373121e24043c082d50f6b0ea47b947ad91fa07dc0fc828b11f207f475382ed06e224023d2c7b3016e004c1ab835d29860a021f5c9e713a60bb44fd428180d21c5438b835b06ae0d4419a83ef07ce0a0436183eb12fe25f44c486f902763ea21f5c1f70e061e9437c83eb13c604ec7d6822b1f491e963818403138e23f44e687ad139e128c1698ffb1f4e156c18f81370336250c3e881c50f463c9a140c6270da213cc0fb828112fe25f41fd86f90c563f8237cc1f707d60c743d28fea87d707dc7ee83011f4d0a060fb87030502112c1f586031ff63fcc7ee8fa71fea1504180851313a10a0638184030c4e003431281f90c4210bc7a0828101fa17742ed853b0e6e0dcc37c8fb513b605844b1470383ee1c0a3d9c0b700d21c5400681f70c420d6c1ab83510856102c28192d90f6627744c1878f0f4e0fec1f5822b1fc11ece3d9805900aa23da3d9c621001a10ac3d383eb0e6618ac80243eb83ee1eb41f587a5060225fc1158fac87d73e947f18feb1fce3f9418e85131d5a0faa3d6c1f7138e25f41fd831d04563faa3d3c1f71fba18ac7fb47a586020c747d8478384563e9a381c7031fc11be63c186f904563f523c8c1f906e11e3e0298059120502de009835706ba530c05b47898bb61cda3c1c1f9242e0da47fe473383ee3f849128437244d1cc67f5831d1fb91c0e7f8822b20091be60fb81f91fbe3fb47f046f78c0a03f237ac97b03fa265a379c31b063a448a093c97f00b2277205bc069016e12ec1fb8469024d02de05b84088b3b16744f2816112d916760b1816512c111fe4a489510822253205bc0690e2e100c3138013001a004431281f90c420d5c1a8835d07de0fdc1f384bf01fa049c092844b012e031c207842f081a17442ee85db0d861cdc07b8373057219bc9eb80b70b3a11fc49889190f4e040a2cec9d312be1e9c4e4447f87161674434847f0e92237c47088630fbe20344a5894d093a117223fc5f10b4a11fc509459d871650649b78749101a16944a540b793da275c49b8a3f12ea28044aa859d076605841c181350fad01a638a87170806004c006835b06ae0d441ae8335008a01dc03e84bf01fa16ec05b86c30de620dc20284f30a0601a40c786f50dee1be451b8937132605942aa8547033608643e589c3289a4abc06f80c712ea0ecc0e946f9801a01dc1f783f707161c0c37c89291256169424e87090e1f1d2422e886311bd1c2620181f703f2025c14581c5123a029448b4703880607dc0fc83ef07ee287c50a85a5093a1d2446f886308ba025c14581c5134a02944a846f9808a) (ReplayFast.packedGroup 6 0x4204564908515b241fc83382a50146115c0c384511b8221643238adda57630e2051c74b08124e9c051866495b319348424ac988ee2ad483e8081158a0832563c0110b052b1626f8d3c958303bc73380f0956f1af432c4ab5801e0b8a559c2290462450a54dd11f1536448a557c8eb110e1482555c15f03bd144636e8510955310440669100954f058c0b28bf69537144c8904a7783da07a453b4a998ebe1d8c38c83f70d6526864ec89cd12be2a5c4d746f58dea07f44ad89ad13422a5e1db885e952b15c42054489826a04dc4e74125832a12240924a9385d209023c1cfad0f063e92546c77b2609298e5708a8f14c62ad41dc816110bd2a2e114822b1ffd2a2614e82a521492a1e542855f1ff12a16114822b20252a0e09b89b88a230ed42884915922a147a540c219102d1d163bd83af0e8a526a53fc77b0b8e1b749f04a7d87761d5a2a1c6030c22150a536c4b901f929ae22b933894d3174c2eb80f694cf1adc326946694bf00d45604a5d89e203f2320c2cf0c81296e05f8c7d0181236646c82768133145c04c4a59896212fc0774a558d7618a4319844a94a716042e384cc949f00fc964461b890e186a484c03d07b62424215469d80521a72264c513099119463288c8f0d3e0b7c5394a158a4603f24ebc5d10b21275630893ac93974d5496e8d3a81ab020c01280fb01aa1e322d5c4d9085e3bec2e985ab050e03f21c3c2cd070e0f8a4dcc33b02ca06624d1c747282613920fac3bf03e922ee03888ba84ef0e4c13b49898ba612bc07e4211972604f410849798bb207ba4a7c56d289124fe2188cea92730f941f882b6913f18bc44f493781125032484c5d9121124a600a8621050e102a493c3510dde33fa48ec2db047e0f9c15b42638c9e09fca07826504c6085c68582db0e91245e18e81cc91fb18c447e8805088214ec07e424786b2091a48ac88711d52426204840b095e06120b7c405033e29ec0b784bb015a048c0c2853b1211244e2db8156921300fc0cf837b00f2075c08b818491fb010c21548dba79e055a468c11701dd23262178efb0265230e35c84f709b122ee16e8d728f9b0f3c3e647f18b8e1fc23e1c5c70f8522d644683ad0b92058c3e5944d039d22c6174834d01d119060da809d0c8122b6174845291575194145489f8eba194434b48898efa0eb49c6432386720864191487189561fb20a4c49f029121ae0f585a3026e2baa0a1c64502860fe2434cd1100ae191c45a485f8b9e034433b93a4902f4dcc40b82a890ab0d6411f485182524b2a2f6caa301a20edc2f6484f876617340e9470386ea0de41df82628de71bcc381911a90830f343b9483f8cca3bac3344837863a1a72419c31d1cb1208e8e188138c5647ea408c53b03dd1ef607391be838336bc0e083f487bf1ef43d1818111220f7c0cd480f86b603a23bcc779011a4bd2406c37906ea0efc46a48078d7213dca2c46238722188a401c5cb093e225a400c1e90b521c2c42947ff85d233f23fec17703bd1fee1d681d08fe31b5c3ab47ef992e31cc64447ed81960b2408647e382c20cec0cd45598ab231323eec4c70b7a3c923edc5cd18ad0d761ae857527111f460ba87cd8bc6077a3e4c4bb01211f0e36e87568f7f1efc3e18b2f02d22ca23e1c16102c631223dfcbd7161605945e641498b8a05223ddc1eb0ac2225a3dac7811b110fd625683f48f670ed43ab47ad82c6066a3d2c243048e0b845a7478fa1b6493c91d474987260efc074463f88ea0a7431f4733811a3bd20b5c3210a3605aa142c4f305091ca62c283691a7a132c43892c311a61ca412a47318ae212c407e41c58f1e07144794703863e4512093c1270e051c5e4db8a230ce628a238ac013001a06242ee818e8e1f278410c89b687130e24491470991de1fac6e846f98d0e0ae22f6d44f03a517ae0068077097e01f22dfc91f00a623ea2afd253046248722a0c0cf0229133e25d84bf08110dce25c84bd0811049647b800d00ee261c48d897f002600440c4895901de05840668f8e817b0c7405bd19d0a26467a034c4030c4e004c006862503f20d6c1a8835d07de0f9c38b8715016e02f43a9812512fe246c03484cf01fa174c2f085d9131a13740c489590b3a262c36e9199234a46c437284c7130226241b986c30e6d133e25a84b1091323dc23cc055130501a61ad835d024a246c05e80b700d21c5438b840306a2122407e849b096a11e4258855f1305122648d897f002600342f085d9031216744c586dd1f8d11e6092835b11ee0d5c4be835d123602dc31281f703f20cd41f783f7096612bc4c782d707f60a2c33280970d8651ac09d898887f718943344125816e01a438a871706b60d441ae83f7196e0492093c31f06363fea092c4030026003407e85e10bb206240928923123224bc0b483a8824b100c07e85d90bc216741d4828100a6049c47f844b09120492140c1f705023f0a1d4c1f7033a0fec140cfb704563ee20cec1f7045e06748b98233846246220cec229046502f605b80690e2a1c5c1ad835106ba02f40ce84030c4e004c00680fd0266174c2f085d9127227bc0c484dd0b3a28e4140844b0a8e284402c8703063a3f1a140c5e112ee07e41fb83e7090e122415c8125138a245410c80cb00a63e520ceccb7016d02f62018995196e04ca05bc7150e2e100c313800d0c420d6c1ab83e7016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc40668a708f6706d409b838e8f0706d41c780d1019e04dc53745b98f062acc2dc47938a9e17c23c3c0cb22151d0e0e385050b3a05a449146ef92ae250454b894c8dcf16843a145f18efa16842f845f786ae1adc07482770786299c38287190c1251b22f8c83d0bcf50643a144e98a9e2a0a273c339043221a2229c6b30c221c62228c517064227921c7c2c5071e303c0658cca871f03340678be8858b2b5c5318aac836b22745308a5101a2295a087d0af214642a431f90a4807700ec3c3816902ca2bba053d3a7071e299c2d684e9131219343a58667097203f42eb80a70c421adc365941d06ae1c6422982df05d603cc16183e90b761bb43778633154a1b542bc873907260d7c08782f70e360b145798371061e002400788d50262139c0c98cc1032a0d741228045086211442f885e70f261ab42d184eb10f2220447287e10dce06d46468ca317ba326c2fb8c8a8f27168427594130e851ab65dd8bc9170a2e6c5d185f7876a217a2f8c0fd0b761c6c2f785f70a9e17c43a188d711be238447287a30fbe1e4c3568bc50f662e823c9ca9114fa2b92356c1b50fde0432228d31f1ada11445da8ad7013a32522f3c5e715f6168c2d08b8502d22e8a2f3c4eb10f2220443f88e50fc223843a185e70d5a1b9c0da8bc90f662e8a373caed0f662ae2356cc8d02d22f722f3cc9f15c606d45e144e98d6e1d2c54a86ca814f4e9c1c78a67283a1d2c32686b70e720e4c08784c50cce029c31480110bcd0e3e9d3864d0e96199c25c86b70d9650741c785ad0dcd0e3e9d3864d0e96199c25c83570d6e3b841c983c301d21ab41c7935d0e2613a2087d3a70c9a1d2c33384b90d6e1b2ca0e83570806043c5338ee107860e4c07486ad071e03f4389935c871f180454c410f8d6e19341c78629080600440878505284a136405393a70e96199ca0e87930e720e4c2f347cf8a3647e20ecc1d924a1179e25c83710bce2bcc1df8cfa8f271adc32693a70e96199c25c86cb0dcf175454a80fc8cff18ac948438f8c9a1d2c35b86cb071e1cf439c86e715e10e3e35b874b0d9619343338621021e14149d384b908ae50741c9838f28b219fc2ba923d028a1b9c55284530c661bbc53382df05d616b44c480fd0bae2bcc07980090102064c12284310f2647e4902803503211e4e8d48187215519fe1c7874b0c9a199c31093a70972139c1f4845329160912273d41d07261adc3a586cb0c9a199c9d3835701d21ab416f867f09ce299a33fc4b90c9a16b41b88af311aa003c46d4641826e2a9a2f3c5ad0ba616321c7d41d0d6e1d2c365839306ae0c3c6ad82c4871b46b423b90b086171b7448a8510858b4e9ca0e86b70e961b2c32686670c4212e41ab8719115a084a087d3a70c9a1d2c33384b90d6e1b2ca0e83570616179c2d6810f01fa175439c8393058a188438c88ad04260c3a087d3a70c9a1d2c33384b90d6e1b2ca0e871b0a9a15d42b3810f07e20e741c986b30e7219fc3148a2b134624bc09b8950821f507435b874b0d961934333830b0bce0d5c08782c5a8060c3a087c6b70e961b2c38985670ae215d42a693a70b5a193433384b9283a0d5c38d8af10e724f6408780e91dbe09dc3a486b3078219bc1c68da31b4a327466c8d6316be2efc6c38d1718360e4416285a90c810e3657d8af9071a2f0c5e28baf16022e445cc8bb717422dfc1c782c50c83127c19d8792871b07a409b8b5516ce2d945ab877b0e86200c470410f85860ba416f82eb0c822bec0878d69193e2d9463a8ae317860d1402c809d071a04dc3e7410f8efa1d0c46e88df11c621f43d184e5021e2c045c88b8b173207ac1c78345187a0ee45e2410f826e2d5459a8a65165e0274255810e8c83368c53b8da5193a31bc66c8b5f177e1df41c7834507724e1c42945e786ae193435b8a671dc20f0c1c980e90d5a0ff431484e78dce1c64300935c86174e9c326874b0cce12e435b86cb09ce15341858a67153213a620180fc8617139c2f785e70a9a50741858131274e19343a5866709721adc36583570e3616b407e85d50bae17442748da3183636943a188d711ca1c6436a8a7c89d312e42a685ad01fa17442fb85ef0e36155c2ad85f10e86237443e84e88be30d5c6b48c9f146e2d9467f8a55293201c40228bc30c822b8a273d41d061a0c2c09893a70c9a1d2c33384b90d6e1b2c1ab871b15d616ec300824508d210c467f86d50ebe1ce45338a930bae17442e98cc113464f3452a8aa508a6249c57982c305be0bac00480771e2e17c457e84e710f221fc47288e10e86308c53e8db495fb345c66c8da31b0e36946378c9d076a19dc1c785f386722a322f8c5f30be22bec6d18801177d2bae9d3864d0e96199c25c86b70d962bac2d680fd0ace51642c64afb8b4616845e14af989ca21e443f88e511c21d0c61187951b692bce35983e90f820dc2578c64d0e96199c5c7867f1a0d2baea0e830b026219343a586670d6e1b2c1ab871b14ce3b841e180e90d5a1ddc37486e70c52268e5158a37134a0e3c2d089a295d345c43ae916c906320c42b08199a8c20662573c449081615bc03c4ae180863bea062ca9f08d21cec1448ab1081a01cc9ee80c482370d5408d48998c9e503c3ff889895b30b6c1e282b8959300ac00b8798958f0c7410f445188a241ec31986b5002218a4327809488a3409c0408477158e) (ReplayFast.packedGroup 6 0x33c4ae413d826e18849de8a3912ee04f42a786c3145d04f63978a03075a18843138705277a01a4194815f147217240e787e510f618849de86c513b21b0c517813d0b4613aa108c211147225dc5018a29142217241d684110aa2073c29088870fcd084616282a704220c8c4b242a7864625b2108c013001a00442a883230ee225a41d78411155e1d5a09bc621277a01a431387050daa100c009800d0c4a1c6c39c8737077a0ca40af818b0aea04dc4c48211054e0d5c162839b071e283c51b8975144e15442088aaf14f90e6e49d8951058a11fc4a48a7d0aa22aba153c1f9054d0b162f282c4871f0844310800d080618943138737277a004c38280690e720ef4194818b0aea04dc4c486d50e3616a41ab838f058b17a42e385cb058a281a1c7c621277a189431387390e6e1c141de800d002601a4194818b0aea04dc201898906ae16a40f482110ef6057c36a871b071e29f4474941910a50e3e4b68969068a25921abc62703f20dc41c984050da10846310800d080618943138737277a004c38280690e720ef4194818b0aea04dc4c4815f0daa07e451c8977149a28a42e481e70efa0dc4a3483f106fa0e4c1cb89ad13b2255c2d483451422107c4ca833f03fa08442028a2e868b1544208849f280e20ea191c69107761afa181c717117219dc33a8a46858b287c4b48a290aa21e8209bc6210c4a189c39c8705077a04dc335427b8aae15445154145890a03f209bc1f928d1029e3c0877f148500ee053803b0cc21032087c5db26ad042639e85d50e71041e25789890266299a079c3bd065502461e780f680d707141404059863e512a01dc74b0076522c205403b8e961934332941d014e0e6c35b86cb06ae1c4c13d80e90ec2299c01d81b9081500eea0e86b70e961b2c1ab80a70c9a1994389827b28220e6c07487610e72318453385ad13120f043a4827706de0e9c36a871b0b7616242e885f70c4200ec04880f3020e0164084815f0a7e0d741868145008a0a2c55d80b900d6043c3ab88ed0f4622bc09b8c0b1a22309a09bc169196634244388ab8821f34cc0b48c2a8213153c35681e90b4604240878c2b19ea3714068878109421f6a087c77b0eae23ac47788870fd6225c29084710942074c61341099a26367c66a875710520c8a02cc54f0dce235c472944d104a220c3ab810900b2079c0b481d30be21484191847119ad01663be8b871852016460c41098efa34545d280591a5d041e1cd835701d20e9c083815f02121b9c46b88e5289a1d5c6c78c2519ca03440e9410999c6308c6da8a971b19041e1cd853f06ba04c4186814505162aec04b80b900d6041c5718ce31ad236c469082d709cd041e373810911be2edc5cc8a7916fe2ebc3d180d1058e12ac08540f387360d5c07483a7020e03cc60d8da31b42345c5df81e70efa188c16a833907224e1a083c1070672043c3ab8bc119ba36a46d383910646209c0f487b4821f23a44759419104e0c8c5cb885319b5041e68d8bf719562a5c68640f387360d5c07483a702be14fc098830d0516025c05c80f3173e042468c40f382d20ce45478b7d183e307416b889a812303cc6378c4717aa05a404840f381e61d5c47488ef28321fac3738c75189e2f641f08c6b02d2213a079cc77190e31b46418b8d0a9e1df402cc4a1100100eea0e86b70e961b2c053839b06ae1934332871304f603a43b08a670b121ce42e885f70c4216ec301941118c216b44c483c10e9209dc1d386d50e3600ec02c809101e61d5c63b8b33190e31b4641855503d604da079c8e911d650640c086e718ea1ab459884e9189d02466388bd5186a2a5c63140598daa1c6c04881eb01e6011402c805314aa1f245668acb15a22b3c32082c481e70d14079810703361f2c472875717fe21345f741078aaa156c60d40f3868a03cc0838a7d11d606040cd85550ab6361a083c3451b1e335c68a8555109903ce1a280f3020e03440e987e70302209c0cd83230aaa156c68b4107973a33d466e8cf10efa156c250886a81e729f454b88eb0302066c2aa855b19b102460488aef15ea2bfc54b8b088123043c0488b3916c22a5c58d409183d2168c048810701e6153c5b38a971675043e0f48b5b16ba2cdc5a08b59072219cc16385f2820f12845b48a97167903ce2f887a116d502463418b1c8077507435b874b0d96029c1cd83570c9a1994389827b01d21d8453385890e7217442fb86330b76180c3a4889f18c216b44c483c104ee0dbc1d386d50e3600ec0f480f3012202e409180451dce031c3df8107021e0e3c1818683964a2c8458c864189421e4a1c7cb6716c62d1459d8b57059619d4540430382d2153c5a08b4b168e04de25085f0821f2d0c5af81691635041e1a28683154e306c0b08d1681e7029ca0e839b0d6e1d2c365835701d2193439c8c61078209dc01d8a670b5a26243a4836f01e60c0c08387bf0816112c022813681e7507435b874b0d960d5c32687390e92029c1cd80e907823184533857904ee0dbc22b80f3061a0c0a079c0f3031a0d7c134810f1932425a13dc0a704f60fa435b874b0d961c4c326866508ca117c07e875f28d21ce209bc1b5071e0d14341410f81e6190408781b5071e1f8409b87830fbd1906079803b0c821ecc6ae46418c822d5c9e28b188c83190409b8d868fc306d41c7813716f629d40658b948fbf)) (q (ReplayFast.packedGroup 6 0x5302108c047029a08441ab82a7073503ce1a780f30c4a189c1ee439b8a26146c0099487233d0d5e108814d027a011c3138625058a0cbc1ab8393071e0c0ca3343938dae1b6c4f7438f94961b744f54357865e46741ab874313de1b5c91e89ea858b011c153c62700260034312819303160d3c07983dc8423053402386270026003431281f90c4208441c7860f0326062c4dd834f01e61ce439f89f9054e495c920824d053a2694162927a871f28e40068621065e279436c8357146a10b40348cfe86af4674190924086070034310842d0ae20c0a199c013001a0d5a108ca39029a011c009800d04220ccc1abd39703150cce19789e50db2356c51a4211829a011c1ab82110c1e0cbc4f2833326b2435a199c3570422189c31288a10af207d439f421186ae28e40a6813d0d22011c38d89bb04220eec0fc90e521ae0a743ca88ef0fd6074c0af832106650846023813d029a26ec20186270026003431280d10196287c48584b501fa174c39f8211071e28e21abc4030c4e18941ab80fd0726287c2e994668727011c0a68a39001a004423680f70c1e0e3e19789e50db228d4034871886af00340088a5906ae11b41b8d4d301dd0d5e006801114b23cac50f432389821a520a6c047029a47d2153c00d0c4210b42b98302829b00ec312862707ba011c009800d029a08461088192829b0d7c0a6813d0d22011c38d832f13de29f447787eb1ba2476c340808928dd09ae17c82fd1519053609e8047002600341888193029a28e40b4916e829b1a44313862503f21c6c53e88eb276e09ac8c69199029a0c4c372873913f21b0c4ff85530e1909ae0fb816102d20c6c497921f023609ac4e8414d8d2229f447787eb11d606041d981f703f246348cc918103a60c4c063829b029a07d44d7826b8602140c37941f583f20efc49c8370829b07dc0fc839302360dc41f383bf061e26ec48f8131111904f602381f70e3625b44bb82a7065e25841da86dd0f8623ac0c0832306ae04f448c859d0aaa0cec4dc819b231a46040988229060225644af835307260c3a09ec04712ee04f44b582a706460d5c4b6871b065e25841da87c311e21b743bd856f0236257c0fa831b029a49341818a6683eb0cbc4b0833703ee07e474a918d23020bf461e9199051e09ac112895d12b625641ac81f4829b25b419789610dba07dc18d8515243e053418084f70de50d5e4b6832f12c21b748fa432392da1c6c4bb8047054e0cbc4b083b50f8623c436e813d12d61dec3138013001a004431281f703f21ce43b8916f0b3a246408d895f06fe0cdc1768f39248e49749158c3d058609ac112895b12b2197c42a806f12e20b5c47a4303880600343108efb07da10ba153c13d12d625dc4b685c7008e189c009800d002218940fc86210e36057c307819303162574188834f077203cc39c873f0ee21b0c2bc89730dae154c3f888eb276e221c28f82a7248e497414e824d2516256c162c65f0d2d0a9e265887710423134178413d8e9604f2108cedb01e505364b68013001a064c4b086dd2506494418d91b0827b25dc4b680470c4e189438d8739027a01a40798961076a1f0c47488eb28320604079896112ea153c26f862703ee1b441c98853061e24ec098814d1372246209ec4df0c4e1b2a09bc7310815011e09b874d0c42189c38281f9271e18849de80470806189c312873f0ba61cc409e8989081104f620185d300e31cc46ab40478c4204dc31387050c4a07e4023873f07324e3a023c621001a4ef409b86c50c4e1c1436a8013002218940fc871b0e5e011c1d383e9078a1a7c07b80710ee225b44bb896912be25742e38677027a256416387451d4a394414d8efc827b01a405dc1f7048101c603481f704821a440f386250c421a7c3628071140628a44ec8995138a0b1c06880bb293651343fd40bb83ee080c71b407183ce07dc3bd8a7d11de23943f58071027a034433b80bb219e437c87a89c913020bf411282f9106904f64d7897b04220b5416689bf0cbe265a05dc0d10ff501c64fa89cd130e26dc163949a808f04dc3978621277a1b1403486270e0a1b540fc871b0652057c038804703ce1a4405d813d0ef60eec53e88ef11ca1fac0e980c70ca20aec37789a1074a03a41618211152e27d4a4d8986842326cca4d897a827b1b54006801103ee07e45018a2913b2255c4ca83ad06fe0e9419f813d0cbe0a8c4d689c501ee1bd4068824d219104f651481e703f2323c52386a7289a074c06380d10576271205dc047026e18849de80690c4e1c14006801103f21c6c09e8a031452255c1d280e911620b8416d8c8f060626b44e280f701a202ea09ec6910c42189c38280690652057c36a800d03ee07e41dd8a7d11de1fac0e980c7153a1bbc198837b0485011e31093bd026e1b1403486270e0a1b54009800d002207e438d877112da25dc49d896912be0ebc2e383a50eae03a4472804712b222c417082db05ce323c4ad80f70606257447a80cf01770934874404785861dec1d7949b03da011c05d88f505d625c2038c6210c4e1c149de8069065204dc397813d0e361b540af82a70b8e08440068013031618849de86270e0a0044191877107060ebc3ab88e911da4dbc3d18071026206c42d385a312ce10144b5407192d2003400881f90c422bdc5a8804500e2256447a80ef09460b4c32882bb021a) (q (ReplayFast.packedGroup 6 0x242c50380570fd906be4dd81af0b0e262c12e827b83ee06c414d82a10abd06c60fb81b1045a08c4863425d801a004408c80ec83970a6c1509252836307dc866822921b906be0fb824313761ac40cec98b146a28cc3229013053a3fda0aac49b0622003400881f9051a0aec56c82b905ba0b7c0638a5901de262c161890b1466281c236834700ce157402b8e31028505360238013001a01b40c983c903160d3c195875d011e26ec0a6815302aa059e0b3830321ad059e14d82a1248905560fc8357242d054e0068011066d05360238013001a01b40c983c903160d3c195875d011e26ec1bd86eb146a057c4b6871b029a054c4fc81f9242e0edc0fb815513a20c3c1ce837d073e25441b68a37035e214a0aac3b70efe079c1a1837f06da20bc41587eb106a0a540e541538c4e07dc39688d90d9905364b680470026003403681930792062c1a7832b0eba023c4dd83b706f61bac51a81f70e36054c4fc872d0e6a236451b8a3113a2166c1c585c3068605320a9c045093628d43bf896d03ce07dc1d68361049a269477689d10686054c07482c3023e1e2c48587a30fd9054e31383a30d99023e0fc825d057101b64b681e7008e100c3138013001a18940fc86210e3601b44fc819d02aa1d7c3b0875d06522794380815302ce058449785750a7e0d7446480fd0262126c14b831b05da485c4e883610d8a046c047873d146e136451589510af21df42d091d523a606c499a8d9926de173413d883c852f003400881f9052e485c9228315057226ec15090d7066f045c0764315a48a07e490b800d0022047c12e80ed13760a8486b429792da058449783ad03ce003400881f9062a0cdc14b811f04ba03b44dd8357a8f2439214bc1f924b63c349c982b906fa26ec1b5829710590cde006801103f20cdc15c89bb04320a6c14e898b118a43d219bc00d0022047c12e89bb01da0a6c181c29d21e9097608f800d002207e415d82db14b201ea0a9c19d008e05543b0832913ca1d744b6806d13f20eb40fb81f902a646448bb918323460a744dd82b905b20b6c16e82df134a262c4858a3304da0ce4115825c82a707e48b1806d13f218843138155033a011c3b083290e02279417689d10d8a28dc1c2877d0eba25b41d681e703f21c6c8b0831302a6254457485a9053a26ec15c869b058604c4211415383ce07dc1ce830f01d2054c1618a2b0b422222162c31b063e476a0aac32f13ca0b149a6815485df189c0fb839d28520c3a162c32f13ca0554148d161063a45ba0cec96d00da27e41d680470c4e00340fb81f90c420f9c1fb83ef00d228d4162892f052227441a5835313ca1674380898b059a06741c1838112a2269414580b500ee0ea2166c1f9058e0b544dd86f9146506763bf819d03910a46162892f00d228d43bf83f707ce25b403689f9075a011c0fc837f05220cbc1a686d50eba262c15c89bb058e34e43228649146633f4503429180d201b44fc86270c4227943808290858b01a403689f90c4e18841a7835513ca1c044e8829185da0552108c72b0d9905568fa916506424742036c15512da011c1e187351462170c3968a370b361c6c0368a3500d20ca44f283b302f227441c58337029905e60fc934280db05540bc896d008e0f0c39a8a310b861cb451b859b0e3601b44f2859d07660cf44978211029a0df41c5839113a2182c4a8414d8efa079c0fc874711ae238ca268c3d03a20b0c0638291029908463be81e703f20d541ac89d113160e2c3a388d711c6513461e81d1058e0b3406389bb157a2692036c72d146e1df41e181e703f20cbc5618329069a1b543ae827705720cd41a7898b13a226ec497838b076e0b1c0368c7882ab05e402383c30e5a189c10882c513ca2b0c0aa42c583f2485c313862106220c6c190870124b908460fc921700d20ca44f2831b23bd05e64b680470e6a28c43968a3702f227941d985c30b361c6c0e785e70fc905e63968627065e2b0c375815584ee1b320a6c0e9127226ea09ed1730c564622079c4df0075011e31380130c4a011c0a6821101e628e4162832f13ca0c7418f86d9146a04f44e886c50e721cdc1af85790d8e13648c38f4d05e504f619789e5063e07dc18e91730c4e0bdc18086f30e96140c368413594061b5c4ff40f3808e04d40068013065e03cc0c54135842205340fc8179242e0c7409e80470806189c009800d0c4a064c1c9838f00d20d5c36186c70e721cdc4e3830307360bbc461815527b21d0c4918945026a44721cdc5130a2e464a1abc627002607e426c89e305de144c28b84c723260c0c4f342ef83f2465491e874282f308440a6813d008e0b141ab874b065e0e4c1c781790dba0bbc17b80690806189c38d86d113da15b428181a927b21d0c491894510a61f5463242ef8dba0eec1af8393071e1a4431380130c4a1c6c4e382ef0d8a1b1c40d873713da13644f192c306060e6c47487e50eb224dc0e985170f9d0e6e2d085e682f30cbc1c9838f0c4e004c31289ef063a0c7c0bc89d90d8a1b1c39b84d90606151a0bcc1f722e601a400982f706021bcc0bc871886af053402382c5065e0e4c1c782110c4e189439c86c506ae27bc50182ed13b10d5e0a68047058a0cbc1c9838f0c4a189c39f83030e721b14034813d00261b7436184d913c61c6419789c7002615d40bc8743124604ec54d42a7888e) (ReplayFast.packedGroup 6 0x13e039804f013d04764ba8a49141e289c52289c30227190c2f640b38b9217144b4409f8c06100c2c6404f808e1cd43958013001a064c1e4818b069e0cac375875d02be02f4039806d098a31a404f8113009e24ec4aa81e70b92254c3bf86110c06126c00681f70a3e220c4608c4d1076250c2d28def02a20ff44a581b9097602ca027c00d0026062c2018011029e013c0df811d08c2296a089c4030022154c2a88953141a053c25f84b714b606fa04fc15f0c42003477d849b0026044c1c1809f0b920eb40e787e7110e147c2f785530aa21f5c5068131088e013a04fc1e9093625cc4ba877f0aa616a479285c512d212bc25984b1096a0b044b3897112ca23d40638643013e0a4a089c1e912c627fc50085c90efe154c2d48f24817b011c009800d0daa02f40c9868d031502f636a8621001a01cc77d849b00da011c3138013065e02f426292d109b21cac39a8113033a146c28c850b027a47b438d831f13da1df44008944827b053c78e83ef2631044e36a811322c20c740fb91770c564682089c32f001a00444b089db0226278467684b5136223fc07680cb213d044e4b083ad03f2044c84f80d103b1044e4b085c9001a00440638a5903a627743f385510822221c28e40bd8daa0cbc310800d00e63bec0368047002218940fb81f902aa02dc4b0813d017a144c1cd817f13c2084407780f709761304089883e842307e4854829b03b303344d888ff079a185a0bfc32f001a004467684b5136203b414d90a8817b0554197800d002207e48ca91a9017a277420889e119da12d44d880ed053642aa05ec961001a004452c84bf096202f4855413d92c2188400680731df601b400884510a36117c2048a59097e12c487d80bd91fe03344f0407380e602f49e1813c82ab151c0ec924d0a2a494209ec00d0c4202f4216801302aa064c03680470806189c00880fd02661d7c2ea87670ec6137403e80f7027a151c0bf81d98a2e146c925417f82fe076209ec403008e03f43af843b0026189c023840301fa175426e8133001a188405e842d02aa064c03680b712c204f44f040b7863a0c8405b413d8022100c0238133001a03f43b3876300fa03dc2ea80130c4e137431080bd085a05540c9806d1ada0c744ee89b1027a1044068845121f502f60398013001a05540c9806d008e100c00886210ae6084446480fd02661d7c3b3876300fa03dc05e896113c226c40688115027a10ec228851b21f502f605e816912d235b418d831f27d205fe28a924c817b151c05e85fe827b100c07e813313c22584006801103f21d9c3b1807d136203dc0688a89215d01f6006801103f20ae415d82dd01dd01ce0aa80470806189c310807300fa1d7c07e894f152901f6034817e80e701b40aa819d002600340c9862703ee07e4310870104ba01cc121897f12b226441d985530db60cf47e39199231a460403e88c10e1901f62e4944d1106074c290808905361062039c15500da0674009800d032607dc09e86210c4e05543808013001a064c036819d00e646d412e862b052d01ce022825d0c42189c0aa870100da0674009800d0326011c03e8211053e02dc18e8961124627ac4bf85c90aaa0d243d680731a620a0214fc403001a188422288c88423004c968865d03c501f60aa825d052e01b40ce8013001a064c023862703ee1884216807d00f20b9c1208353053e4674289919f04224b4214fc00d00220c744b0892313d627744e383011126190c4f494a30d0e1a144d880f713c203446c24297808a1884313870100da0674009800d0326011c0fb918122ee0c744b0892313d625fc2e4855506921eb43e5944d05020b9c0398241085a0d4c6c586cd22f61cac968428192c2003400881f911fe365c4d883cd19da0b6c07782b684bb188431381550e0201b40ce8013001a064c023801103ee07e4111823300ee01f412e8281230245dc8ba917d063a27ac32289e905d635ec3428687136203dc14d90a0850300340098193033a08cc02286210c4e1c041158227236a468418e8961124627ac2aa87ad28be232c388425d802600340aa819300da011c201862104ba232407e85470baa4b4212ec4450cba151a119c281046609720cec7430b3a24620aac06d008e100c009800d03f20f240aa83f7066a01a41a6834b069e062c19786d50ebe1d7407e82b90a9a0034359819d04f6112403e427b83ee09ec5438297050208ce1148232852f378c05381f9052a0b1c14b9217053e0c0c0b1897312be25c4322924305fa34e2181c0a7124224d4499864507f2490c46682fd18790a5e14e8a8a852b25740b1891e84f707dc0fc825d052a058c4b9895d04f625c214ac1f703f224d4499891f04f719149109231053a486a12ec1f7050245cc116917c833b07dc0fc8959123625ec0b1819d22ea45fc14e9172833b246c4be89910c4e06742a481af8ad61b3a0ced1a1060220c20aac0470792100c009800d06520cac0c5875f029b4e5c07e406d808e100c009800d00da064c0c583c9069e0cac3af814d066603f20a6c0470026003403681930792062c1a7832b0eba05340aa81f9242e07dc121898b15163f7c116922082ab25b41e4832b0daa1bac51a815513760edc24d877f03ce003400881f7035e03a411f837d13160d1c166878b187a1e8c466825d1466067455f827b14b2281a12ed4a319fa)))) (q (q (ReplayFast.packedGroup 6 0xb9c2cf824901d21544022806f06fa24ac3f1833b0209023e03e809f03ee023c06082e704810306093895d019e23d2047d0a908ea42ba035c0730c42003477d804f00ca011c3b0875d0dd602ac05981f700d6023c0a9811d00f612c408980c1022a047c0928127214208ac856412781a2033447d412588ee428a08fc907136e1c3c06590a2823b013c03280730c42003477d80470eba1bac0558761016601ac03486250976047c074874d0cc904560fb918522f208ac8d5406b86ba133c006801103f201ac52c84b10576044c08e8125022a014c2df89070cea243a08acfb9022a3efa092c389036a428a08ec1f7231645fc1148fc4822707e415d895911ee263c4c3897b0cea0334857406b80d63cac08940b38966130425e807d01660d7405e8113038a3ee47df8fc5022b11d43874113824a246a05ec069023902ce03481f7152602f2055c04700ca1bac3ae876100d2013c310800d00e63bec03681f7033a0d74022808f02a602ac03a806f152602cc4ae896511ea25c416089690cea104406790fe816705a44d889e913ba23fc06588710f72219c05982c113c102ce33a81488157054c022849b001a02cc05e80c102d226c44f4811300f6277425a85510c8e27840558cf71545044e0fb84bf096223fc4f080cb0cea070408a822b219d03064b0895d0432030425f84b111ea15044b440c192e207e490b89650c8e072c86e40bd801a130425e807a80cb013c05e8621001a01cc77d806d008e189c0fc80650182044c3b0875d0e020aec194834d066a0d2c1a782950bd6049c0b1855512b209ec25984c1097a25a40e288f512ca10440678f98824f17ac48d89350aa60dcc13d41138182019402780bd0c4200340398efb0c2201b4023832f033a044c1ac938900ea01bc093816913ba23fc09c84b31552278209cc9dd13d607dc0fc89e90482190c16d9255221a49b414d89b0824f25844b98965023a25c4321812724a904760fb8a9282270cbc0598113008a04744b08973067a154c09c895d04320b1c0a1925512e2192425e896482730cf40fc83cd05760adc34382c312e219140a1812786364a1a08ec04503f205a44f58553023a049c4d883cd05760adc676866f0d0e0b744f089e911fe191406681c0824f0d1c0228603001a07e414682c7024e0df409c877707d235ec4f486450286443414d926c8273003431286210eca03a4357811f0d3212c403d4127858e0edc1a3877f03ce126c3c58c3d0f4623343f683f911fe13044f4411d83ce180c0fb81f907ce0fdc1f78355255e1ddc4e3811d1361044e19780b30c22180c0fb81f927120f9c1fb83ef06aa4abc3bb811303ce05a44d889eb138e04761db811d133207f490f90d10536488a08ec49b0c4e18940fc86211156118c355866513d21cb4287837f13b5044e0fb896112ba049c10c921f04624952060c04f001a01cc30180470022296404f83cd018102ce4bf816912b1019602780bd00e6180c023800d002207dc0328a59013e0f340598bb9090a1a1c0778117236a08cc121854880cb013c05e804703ee07e403283cd05760adc5dc869305b60b748c0918d216246d41158959130e033447b4065809e02f48b78065009e01cc03680470c4e07e431087610eba1c04194834d066a0d2c1a785eb0466256448d898112fa25ec08992171512465a089c1f702ce093445a8301027245cc7a890a080cb013c05e8073008e189c31083c30226019408e89c1029e1c04194834d069e26442f58232829f07e48cc918d053642c208ec1f5022701cc00880470786013c006860314b2027c060c0b3090a0dc2059c62703f218843bb82b915861c0204fc00d002203b425a80f680cb013c05e81f900ca0aec5dc85fe80cb01b42a980650b7a01cc31280470c4e0f0c396804f017a18840068efb0c06126c04f80b3095e12dc25c8699023a1ddc2cd870115860ca41a68277066a0d3c2f5827b123615241e840b38aa61dfc2de8a1d12ce17fc4da859b03ce1d741db82c118ae0344509409f80da154c3bf806500e6011c31383c3009e02f4310800d1df616642ff875d0e020b04194834d069e17ac1198959130e32844bd4065808e1cd41e1872d017a01cc24d806d03f225bc51e8a3f03ce17243bf855300ca285c2d2888f276e31349a189d280cb01b4023873512de172451e807300220f0c02780bd0c42003477d84af096e12e425d8a21022603bc03e8bb90719013e05e8621001a01cc77d806d008e004c0af819303160f241a7832b0eba1bac027809f07921cb40a78ad5029e004424d800d00fa03dc0bc84c1097a197c060806512de2884504890d142e269c20880cd014240a2032c011001a03dc059806512e6259c4b2896911ea1dfc2cc81ed068901960a880650efe151475941798166126c0bc8553147a28942268a1a82f3029c0bc817f12de288451d89bd0c6e17b20bfc011001a03dc0328967089a25a2032c1e702fe27d450983ad0b3201920bfc13d089a26d20bcc011001a03dc4b989c1027a28920a7c4af096e12e425d807d029d05462a985511419053e008800d01ee05444b9814f14490546008800d01ee05444b2896912e223d44ae86430822033c87e4151829e241c4db8a23140a032c32190be829f04f447d80cd1ab904f60688d5c822725bc5108a091476044c4de409f8c4e189439e81790d99) (ReplayFast.packedGroup 6 0x3f40bc81270026036c38087d10daa057c2a6892f030a15ac49686cb0e5624c42de84c70b2e068e28f84e510f622120c2c3cf0fa2100c07e81850aed059e023817f079e1884313811f024a015c20180fd02f2049c00980db0e021f440b381a304ae15da0d1c2f70c4e06ba0b3c04702fe047c0928057080603f40bc81270026036c0d1816700ae049412b416782ce273a0d1c04702fe0f3c3108627023e049402b840301fa05e4093801301b61c043e881f709be15dc0d184490485068e08f8013008e049402b840301fa05e4093817f01b6059c1e786210c4e1c043e889210aee25f422481250806189c31281f70b7212244a193d706620e5c98e40db879e15d437580da82ff011c08f812500ae100c07e8179024e18846ad93bc824f004c0069483024d05e602387cd0c4e049431292cd0e7e015c20180fd0026163427693d082cf189c0fb830f0e9a1b2a0a9c1ed03d623ca0a8c00d0022189431082af25fd053e0fc82a50542485a0a1c5970fb9049e0c78ad32785049602386270c4a07e42eb85e3024a1cdc1e08d92823f049c1f783e700ae011c201811f024a03f40d181de824f01a41f783e7008e004c08f812501b60d2c0934139838a23dc23c891a824f189c0f241258c4e18942eb85e30e7d015e1b98057024a011a047ca87011e48741169230824b189408e945b0c4e18940fc86630e720f04a34411f83f24daa08ec625287104560fc8114823318843128cb70d29045607582ba82170f1c9d54105820a0e3c51a4105872628e436c89e481570f1ca1740a783f20f2c08a40a18142290c3238a0c814319143248a0a811f07dc7f48a851ff101ce25783fa80cf191431e4057899e015c3ae8047079e0034008806705b2117c20484b100e5019e033845f07f501be029854a80d707dc173806f047d019e02b875d008e0f3c006801109661304039806583f20b7c15c4057808e0f3c0068603002250b4035808f008e029c032806900ae290c05583ef07ee180c023942d0cde189c0fc862100ce26ac45580970b29019e032806900ae290c0558047079e180ca16806b0cde019c50d8105096e36bc50680b318ce1522033c0a10b29015e0558067116606ac02b810b018e180c023942d00da121422b811d012e05cc511844d0231047622b862503ee07e441f410b9ade011a02bc0670156019402383cf0c0650b403583ef07ee19bc31381f90c42041402b899f143222ac04b8595014f031c6b74057916606ac45488670cde126c3128621095e12dc34c92af018e015c05980a7131502ce00681f70165015e1f783f703ee07e4169810b021a025c02b828b1339041645981ab0156011c301942d00ca0fbc310849b080618940fb82cf020a12bc25b8699255e031c085810d012e02740228243038624f402b8948814f261c0a4898280cf02ac0238603285a19bc03388c71465019e0558047079e180ca16806b00ca0fbc1fb866f0c22189c0fc86210aa6029c033811d115609d44638a18823b26a44cf8daf096e190c4ce40678cde0b3c463849b001a18940fb8621143212bc25b86991446282c9578411018e019c4c780b386b201e412140a78156019403480a7008e180ca1683ef07ee19bc0598457118e0466312867d1475041631294228167115c0f6849b0c4a16f42cc889110c6508c2cc849b0c4e07e431088c7135222ac04b845c815701940348047079e180ca16806b07de0fdc33786110936189c31281f90c42242c4878911015623e445582750cca2414395890d0b7a166405988b3112a1a8c47d864319da11342cf40b380d224442a980a70936225c3dd83d911e60d3c1ac810511ed02ae487866f09361894310826905a219a435284af096e22a434c89071206219c95780c7029101ae260806a811f12cc6d6807381e235ba035c6250c4212d403580df0d31019602380651add01ae31281f90c4212d430b869880cb184438c806b008e0f3c1958603285a19bc310800d1df6126c0fb80c7090a019412080e906fa01b46d680df00e6279451a898b1466242c19e82cd0c8a02ac0f6811880e7029c24d81f700e602cc4f58a4312220ce416a81ed011e18ec08cd36d03820c641174113915e231a047c08f23b607b416a833903ee08ac116922b07ea0c5c790408f83ee023a059c49b020a02cc4f08113144504161a388ff121e1b6c32282d51ece49546c092868167126c05984b7020a277450581138db602aa082c2d30822019a055c1f7015502ce0fb810513be02cc50c410583da17142a986030936100c38d844d02261cac2c684c502321b6c4f4810513d904662a98f250a3e16944418a4511820fe2089c1f713ce28ec059c6db01571914047d255246608a40e0407389361c6c4bf8991130e263c47b85530db617140f68073096e26140828993089a1cac4c6407393061524208929680db121400680110c4a188407884c10d310196242800d00220192035c603008e0f3c5554065855e0464078404780e618440328069008e1c62027c00d002207dc0fc82db047e234415b404780ca01a40278621001a01cc77d806d008e07e43b0875d0dd602ac059806b011e044c08ac2db0571044e04f82c0820b16943c0870b0e8d033e0fc8104811f07e403e809f011e25a44db8a230f020b2c06789070196041685290a3053a42ba067c9e1136e0ec40f381f701f2)) (q (ReplayFast.packedGroup 6 0xe241e89217033a2b0c539869f052a0f6415290b687b307e48f34295852a26ea1e8c0cf02ca0e6c02381f906d243148ee829b08ee06744db83ad958629ca09ec0cf02ca011c31380130c4a07e431084dd144224c44b7816113ce0cbc5618bb307ae29cc34f813d1379059631380131afe32bc26e40cf808e003431286210b260ef41df81dd195e35bc9ce83c707961a7c0678233078224c44f38a3102ca0eb2067c3bd008e164c0fc83790026003400889fb020627e44ed89b30782059414d80ce877f0efc02381f906f2164c4fd83c1077a0e6c1e891710bfa43121e8c585217a0d1c8b443c1808e07e421e91ea877f08cc1de80470b260e6c0fc82bf23d6458c85b8585063628844b789e701a22b0c2354233877a0e6c02381f90c420da426982bf22e2431418d829b28e2006c0108fdb226e08cc1c485151a510ef60238593073607e41bc94ad242e4df44fd43ad808e07e41bc86250c421a7c1d68a89136e26cc1c4847d213d0eb61cd804703f20de41d691bb232e0da414d89b2833b167418d819d16890eb602381f921fe444c88290af21d2437c1b48e40875700340088a688753189c3108a410df61c7c51f86630d8a269c10389d2874b011c20185d30b210e8e4fa8a290e3e289a1cdc39b074318ac8f8439f808e100c00985930b221744a43439b83ee47021cbc0dd03150a8615085f886d7010c0968535198a10a41b5861f087e175c52e84d8870f14d4096804300fd069e0d681a7069e0e1a1cac487119d0e4e25e80fc872319bc3c782a51a9d0e1e096934080ff01fc0c941e3870e13d409585ad0ba64f42028c1e300a10e3e07e85670ada30221c5c0df278d0e268f091ed06d248021c3c4f50256135a1c2c4f30d7213521c1c4f51e950e0635c93510b6a4b4a1bdc38106f6102a1c0c4f108cd0dfe21f840a834714e40d1437b888e03f21b8c52901f90db6279803a86d7315429a861f10090d6e017808b0f2e3c4a0e5cba703950d5e35e83f286ab110c122434786d217f21a2c32104624c5437143439226236a19fc62b2545066e1a4819a866f0b6c120433385c2203a198c08b0f3107861f381e082030c741b481008647011c55243198bba1ff218ac55114fd02e605c92fc861f17340e7430b81120a6c978878c860713bc29284d485df1104291842c805b00b401982ee805b00b485180291f1d00b6017802d06050c1622092ec83bb32bc0ee85e1085d0c0e0128fb885df00b40138f9485d70234955415d98c205720d2cdef034a0c149cc42e5845a30e2132c70304c90b762f080dc85b3022c152931685a3192c07e845f0d561992167c3db08860b344bc842a859b32dc7a042c18772205a15cc08d0e510a7e04285fa852f07ac1ef41438a9e050a11ec02f04790a4ea5a803a852300d4a474289805e51ea039c4b100e50a06162829084f7171c1854277867e0e1a06ac01701a909d6220892884bb0d6c3d2424d81160eaa0b5c03302d508fe326945c83eb19340fa4233888624220dec129037904761dd811c846300cc9bd422f878e1f42025c03d0095084e31892ea842316b44c441fd8c664c920fac6b726b907a623482890e76084c20684090d9219b4335864b0ffd079644c840883b347c418d91d683971c1437e8e390a8617742b380fc838b10c454f41b58016003c52c93a8835f00a497241ab8ba652aa0c2c3cb078a062208fc671011d015e2ec85db0d3d011e02380570ba2176c533405780ae047a0bcc485064602ca0b3c7090f2901ce25a84af096601ca0a2c6550a4e14a4197411d8b9e074a07ac1f703f20b6c11f83e70571032e07e816d27c502fe2b284bf01f9015e023840302f2015c05c80bf0aca12fc07e81af0cbe0472060c96113c203444d840bf82f2015c05c840880af011c6a28056816703bc246814480af1d2c0bc809700ae100c006801103f21c6c0d780fd02ce12e46dc84b3097a02fc07783a10d560aec07a83e7016635ec060879112b223dc4bd8993130a260416480cb070a129a07ac16702f2004420181af01fa12e405f80f503f2015c00684b301de07dc6dc86ab0576025c38d82ef048235ec060895911ee25ec4c9898512fa0b24065838b094d03060fc8011001a03bc15d808f0182061207ac403035e03f40bc8011097236e43558625008e189c03484530dd200ec07a873682cf06bc0bc862504ea1992050c0a102cd068e29380fc8143003403d801101da0304050897b131e19d44c341798346198c0d781aa814302840bc41af808e189c31285d10f1106ae0d581a30806117c07e41ab808e158c01d41a3823a197c17283950c4a189c39e804701ea00ea0ccc9631202032c4d9418583ee42d47c8822921650306060817f829e26da047c1f7011d05e60d88f9a82cf003403d81f702ce0284543923082cf003400880ed12b223dc4bd85490f0d049e0fc8616824b18442b281ee80e701cc26140578076015c02385dd0806158ca6080fc823f011c20186250e9600ec9d386670ac629b202bc0470bba100c2b280fd096e12f408e404780ae100c09280fd0c4e004c02384ed09b1011e0928057080603f40bf8167030a13f409880470c4e047c0928057080603f40bc81270026036c36a815f0a9a1b2c3958199147a28b42cb8a350b7a131c0d141998692066463c41858262011c1e786210c4e047c09280570806) (q (ReplayFast.packedGroup 6 0x46fc8f583c107521a02093c36905364312057c39b137a25744e286e5078101ee027846d008e004c00681f9051a0aec49c92af266e049c0a389d50712053c0b280cd0bb2030405b831102fe2a740578d4b086201ec122807e82cb32dc027414f8736011c0fc937d242d051e24384810199049e0fc82bb0cde013c3448047266e0e941bc8013001a004431281f70ee227ec50189fd03ce0eec0a384570b3212940938901118e22cc432845d012f025c41f4147808e07e41bc804f074a27ec146846d13e612bc06680c102e20f02093c047266e280c0fc82bb0cde4abc49c84b5117602bc06689f113b6176418a89f881a332dc066c403001a188407e84910ad215cc21640a18ba60282060c627002633a2027c04f019a030402380d1024e164c1e08a20824f011c0fc91eb03ee46fc1cd83790c4e004c3038127139a1b2408d83a30a6251fa093c30109ee44a2027c1f9009e011c09383890736051c1b484772189051e23b90b6824f033400686210c0a10bc2ee853b077d0336066804f0182011c201800d03f2188406890b708ee11ec1c4827b084e084c07e40d18736013c023836909a6033e315920e819b100c0238591009e03041cd81f703f2288406683bd295e0f0415f836506c20da41198ecb218a3b3c0af829b005e16042bd89b7053e0aec9e3866f12d2073c3f287eb26de23bc0d98759129a28a4a6283cd139a0adc17c82c307c5033620180470b222884027839b0c4e004c31281f703f2188426d84dd019a123c8f590c523ba0a6c4db82bb255e033c34a8a93241e08ac4c340cf8182100c0238591029e004c31384dd009e2ecc42082df0a6e04f2066c0470026003400887230e4228a45138bb30d920af417689cc816f0e6c3138013001a18843828193027a02dc14089e4816f011c28a82be8143011c20186270026163c0a380fc809f0e7c02381f906f202dc4fa80c1080607dc4fd81650ad2033c2ed80fd009e03343b787750dd20f9c1f4844d13e612e425d84b704820282066c4030ad203f4312862106e61a62027c5db00260044006877113ea011c0fc82bb255e1a1c42083cd0cde27f43748127009e27fc0668900819f03040b28569008e07e41bc89f50026004400680b70ee2173450180cf07760aec95780d10cde276c0e588ef0fd606c41df8b530351072e02381f906f227ec1cd862700261d649b9871d063a1b6450094ad13fe1b0c26d41b182be0eec18741658026004402381f906f2003405b87710c4e13741df819302ca0344067416582ca011c0fc837913ea27e4009862709ba27ec0068621085e018c20889f1018202dc1df8193069e00443b886eb13fe072c15d893911760a8c54e866f120227f4066c981019a06c432281c083970594060804703f20de44fa89f90026189c26e89fb001a18842178063082227c42b983c1077a100c31289b3053a0f5c34c8769072505960608013016e003431384dd077e064c1a78011008e07e41bc87710c1e0cac1e480ce816f011c0fc837913ea03041cd8627001a18841e8814f077a05940ee8caf273a27e41e389db03960c6c05b838c82cb011c0fc837907a227ec060814f1ade280c4fa8627001a18840bb8175085e27e438289db00c61b7423b90c2829f189c009816502ee1372060c04703f20de4312862101820a541d6869f029e27d44d984fb23b2479c1ebc29b21810f4602384030bae16421d6c013001a18940fc862105760614354414f81820a543128621029e1a7c13d4295808e004c0068d6f03162ecc0c4414f875a07e485b814f05290eb61cd804706d24774862829d052b11ec4db427b8736011c1ec83692425034631281f90c420aec49c92af05461a52067c04703f20de44fa86250c4226cc34f84fb01a24302060c04703f20de42018013001a004406784c502ca030408189f50ee20eb44fd8591052a17544fc8a0302c6155413d89b301a2427a13dc1f9057605fc337827b13b50eb602381f906f227d4009801102ca00343b883d10af20eb402381f906f227d4009801102ca00343b889b301a2189c26e86250c420cbc5d983d70d3e35721e8c5790026004402381f906f20594006877102fe0eb64ed81610736004c140909f08ee0f5c8b340e583f2458a060c0cf02ca0e6c023801303f203942bc813d018205fc16f92170636278485b91eb08ee1c8c1c489ef0c0a0f5c42042df8026189c2bc84dd09b6158c1cd8047080607e41b490c523ba0c6c4f08961089a11dc06689df071223fc25d86f682ff07e41d640c1827a15e40b2839b008e004c0fc82df06d243148ee831b053603044db817f065d0b7e09e80130c4e15e426e81650736011c31281f90c42485c18d82df0e4642dc0608bb30d3e27140a791e685bf07e402391ea82ff0f5c23b8388827b0e6c02381f922c60da48b840e5819e059409e909f02fe0a54510896f019a243407280d11379039631281f90c420aec0728857024d039695781f912720e6c023837903ee0b7c15182b707d62d4c0724295808e100c4eb417f83f2427c06784c50736011c201862700260034312862109ba10bc2c883890baa05fc15d8939255e19bc34a82a308ee004c0068011143e0af4514892b0aaa09ea0bfc6250c421a7c14a847d02fd0a5602381f923760da48cb413d819e05941cd8047080618940fc8621027a164430285d50ba2) (ReplayFast.packedGroup 6 0x177c3b740a1808e07e41bc805513fe023c4fc89db0db60134009800d0142064c07589b301bb023c023862700260cb406e83bc81cb1dfc17e93f68143011c0fc837900aa276c140839a80ab029402381f906f2023c4fc804d0736004c006801103ee028407580e1078e03444d9890119de05d41648a0302061dec1dc8055065650bc034834b130201dc4ff81351392014c0e482fd1fd5015602381f906f2023c4fc800d0022004c05080d102ea040c2aa804d01d626cc1e38cef14060ee42e380e112020b242f080a5018e100c31386210daa4c2439889f10956015408687b9052e239444187570a3e13142be858f13f5028618880a5008e07e41bc808f13f20134063839b0806189c009800d002218843b885c9014233bc50183bb023a1fac47780a70daa4c249b980690652062c2ba8267074a0cb41de89fb0782018c14e8c5c814f004c0068ee5065d028602381f906f2023c4fc8013002200343b885c9014a01340638627074e0fa41e483c503a626cc04f87eb11de029c197818b014213744fd9397009a011c2018267077a0f0403180dd053a144c90240a7940627e42e486d526e619cc76e89fc814b011c0fc8379011e27e4026839b0806189c009800d002207dc310815f014e0c6c4ed832f1586034405780b7069e11b41d2832d26120ca44fd857506ba0f941e294af0782099c4d980ed00c60a7408885150516070c845899b128e02941ea40d1865e189c31087cd078e1bec0348328816f003400880f7078a01f2053c04703f20de404789f9009a100c3138013001a00441de832d09ba16441e883ab0ee201f40b483c513b5023e02381f906f202dc4d9808f0c0617642ee85db13ea01f450183e9014e19c435989fc814f011c0fc8379016e26cc04785d90bba01f41e289db0bb6280c0098011001a1dc41dd85d10b760134063839b03964764477831b0fd60472047c04703f20de405b89b3009a100c6a98a03024a03f406889f5014e130408b89fd01ea19c40478980814f011c0fc837901a227d405b89b31aa6280c0268403001a004456080ef03aa029c0bb80650472260408f89fc81a3100c09280fd008e07e41bc80b71366354c501804d018e004c0068011096a12cc2578115120227f43b883bb0b9e025c0b987b9019b51340e840978c4a07dc0fc8096816f02dc026800d051a004462080f701ca158c201816d081502de146804d008e07e41bc8403019a24942b480b701ca177418c80fd079e0342072c403001a004407b809f0bb203f205bc04703f20de4066892513b60a34026839b001a004418d8219016e26040bb835900d603b2066c04703f20de44ed83b1009a0e6c2018627002600340fb8621032a07ac19d80cd03121c540ea93eb14061dec09280fd01a2164418e821913f626042e080dd0a6e1bf41e094af053a0a3c9b988f1187a0df41368333133503763698680819b011c0fc837913b60e6c2018013001a0044066816106361dc43e685dd01a2049407e40d1808e07e41bc8a03051a476427d867313ea12cc4fe40cda2c202de8b6829d01c902be009800d0022049c081407b8952190c31e40738806189c310894f026e1c02027c037268a4c4a026c07b009e02dc0268073009e003403d804d096212d403c81f9016e07dc48e81390f4e180c9e3839b02fe02bc0668505033901ce009800d03f2061455e8072819b013c0fc80b70576013424084b1096a0a3403d846d0736011c1bc817f015e0c6c4ed8e3107110136027840303e203341de8047009e02dc99b807b073607e41bc862700260034310804d0bc2062c0bf819d0e0a04f4138843a809b03341de8047009e02dc99b807b0736100c009800d0c42124402680dd085a183c1978731033a04142ff40b780f6013c2018013001a059406683bd016e034416e818a81a317641b88490819b013c02384030c4e004c060832d142a124205bc0cd02ca013c1d2807b0736011c0fc83790806034418d8147029e05b42ec849101fa12542918145016d053e02381f906f2013c03d8165019a03441cd831b028e0e943138013065a08cc1e0893113ce28c41978163009a17844b7414780260034008810313b60cbc02685d90bc2049e4fc81630ee101362018627001a188424881a3009a1cc421640d1808e07e41bc813d1366039414d909e819b013c009800d0806059409989d5002209d205bc9e704660f02057c00d00f2011c0fc83790026004409e8fb5020627c402a890080f701ec02785e1080632dc0a6407b809e011c0fc83790806189c009800d00220e9403d80af0ee227ec4d981e70b860edc05b80d1218a074485a8e2f0b0a15fca26829d217a4304060832d028e03340b690bb093612d425989f1107624044fe843508660702068c0b700f6011c0fc8379015e26cc0278199053612d41de80c1019902de02381f906f2013c1d280af13f601ec85b83c10332030425a80cc815f01ec02780d1029e013c1d2804703f203040578389090e09ec05b90b707820a944de40b7808e013c0a7839b01821764009800d06d2134c11990c503260c441ad8209046902be02780c10bbe176405b8311024e10c40574127829e00dc027846d0736011c0fc8d4b082a049c42283c110b6377422a40af829e00dc1cd8047009e030415f85df0bb20e9423681f703f2102420584df1e6635e428980af024e))))) (q (q (q (ReplayFast.packedGroup 6 0x40c192806b0d261a1c4fa89fd094218f43228337130101ae1a481eb0f9a057c3bf855300a601543b587690daa19bc02680c7008e07e41bc8403136601b407e806b13ea05442e280e906fa01ec4f8865d0ad6163c4fb89fb077a131c1e0851f053230f4445407b8b8a10440a481db0a4101ae0f587cd02be1dfc02986d500aa19bc026804703f20de434280e1074a27f448089fb095a01ec0a189f10ad627da033c04703f20de4029807714061bac4ff8bb313f2154c02680550ed61da42018013001a019c194818b00d601b40a6406b80a61b5402a866f009a011c0fc8379001a0044349868713ea03bc4fe806b094226041fc86450c19019e0098011008e07e41bc800d0ee2014c03b8a030dd627fc3bf8bb313f21b5402a866f009a031c1cd8335069e0d2c1a68103015e27244c0807d076e26cc349868713ea27f4250806680fb17240f381d30fce51340c0883505fe223203bc0530daa0154337804d018e011c0fc83790c4e004c00680110c421d4c03789b3056a01c44ff86fb18821dc42e783bb26e601ce47588ef276e1fac08e815f06520d3c63c810280e30154026804703f20de403789b3056a014c36a866f018e004c006801100d21bc419489f902be171c03881d70ee20eec9d24071808e100c313801300e2164426e4071809a015460a804703f20de44fc87530806163c4fd806300e203f4242811913ea12f420889f080e31c4c029406f8ea6015402684030c4a1884146806d0d3e123407e807100aa0134201848d00a6189c31080cb0df5014e02a804d0736011c0fc83790806189c009862503ee18840298ba9140601bc4d98cd300da1a7c1dc80fd01c215341d2890113f607b4164807313b63104a4189f9065a0cd4034834b295e27fc09a80e5139101ce02381f906f2014c5d48a0300aa1884312806f0d3e01341d289fb0b8226cc2018cd300da03f42a683b90d2e19bc1cd8073063a0c4c10c9373130223ac05e93b70e1a27fa039c04703f20de40298ba914060154310862500de1a7c02683a513f617044d980e112020b240368cd30cde031c201801305820ef436c838f13fd01be0298055009a0e6c02381f906f2189c00983cb00de057c19781df13b617742eb831b13f2305426e815480df011c0fc837900a6013407589f501be240425180c70026003400880730216520c055810300d226044ff82d300dd01ce02381f906f2014c02680eb13ea037c5d48a0300aa19bc06384030026003400889db00e62b0403b80fd15a627c409289f90a2235940a44077808e07e41bc80531752013407589f500aa18943108695097227cc1e8844d13f501ce02381f906f2014c5d48a0300aa013431380130bba175c0eb89f9182a137436e843b02a9014e1cd804703f20de42018627002600343108053140601cc42083cd0c02176c2ea88c913f2029c30784dd13b6055418e843a80e7011c0fc837900a6280c0098011001a1dc402a804d0736100c4d980f701da027c246868502660e946a8877313fa15344fd89db07ce0fa416585c3058a019602381f906f2276c4d983b700aa19bc02680c70736004c006801103ee074c3f387e90302205415483130432260403582490836040a029c0130022011c0fc8379001a015402684030ea6019403989db065e014c07b809f091a03f403b89f9031615d409a407788060154026848d0195014e0098011008e07e41bc800d0ee20134063806500e6276c197815f023a1f9c0c087eb07761dec0f3805503ee0f1430782af065650bc0be83ef00d20d2c4c0810313fe27242b0819b04ee20e4029899b128e240405a828a80e7004c008804703f20de400687710776173c3a980550cde0134063839b08061894310831f0dba1b6408e89f913fe1fac2b388ef02f203f42e881ca80cb004c008804703f20de400687710776173c02a866f009a031c9b988ef0fd6074202ac04d008e07e41bc8013001a188404789f9014a01544fa842f00e601dc3b78a0300ca02dc4ed81930dba46e423a91ac80cb011c0fc837900e601dc3b78a03011e27e403281350dba01a4a4189da80cb01cc02380770ede01540fc837913ea013403e81d52422280c27d867100ca27f203ec073008e01dc3b781f906f201544fa80a52372077c1e584fa80ef01cc02a804703f20de4047804d073601dc4ed807d03ae0a0203ec04703f20de4047805500ee276c039800d0736004c0c9828080e70154047804d0c4e0034008862100e601dc38285e30eda01f407b4077809a02dc0eb80d080e71b5402381f906f201544fa808f009a031c3138013001a00440fb862100e6280c38286fb016e0f1c0688175020602441c58ad900ca24044c0807713fa014c3388ff91fd208ac0e04091808e07e41bc804d00aa01cc501808f13f227d42e280c70806003400889b301e213ec1dc937311da21b40a489f1097e15c407e4073808e003400887751aa6024202ac08f009a011c20186270c42015404b8705266e177c67783cf013e01cc07e4097808e07e41bc805513b6023c4fc80f514061b7404b80c108760ef204bc04703f20de404789f900aa276c07a8a030dba171c3bd80a1009a031c201873113e2154408280fd074a037424d84b5096612bc4fd89b3120227f44f9809703da0b5c2cc9454820b011c0fc837913b6023c1cd8013001a15d40c7828081eb) (ReplayFast.packedGroup 6 0x115c05d8187216601547e4806708920e140d581b90baa175c38286fb01ee0d449e9405580aa0192092c12500de01c2092c06f2389047e69e845509be2164704840a822f024c08b4049853a0234024411d9e0243ba006c00d149d046600685f4822f00344284115801a2ada089c00d2471044600692e2821b0034345410b801a160a082c00d0cb1040e0068c9081eb003499040f1801a4f3200ac00d0029036e03891c4818300cc01b9166817700343c28adb237e14248e44011802202ba02cc62b23ad004600880db2395004605280590176004406080cf01e203d431580ef006e47ea07ac5850456089c1128ebb1d7e47c489891fb063a4c8c18084990a260d8c1b3944708de11cca4b83e281e31614315824508623f548fd809f1b3245aa008c0d1002203060148229018218ac077d1f1106e44c2060c503081a006c11480290c5647c456384690fee030482e40ed87fe14d40f18cc48177016403880a500b24b6403780dd086204b441180bb0c56038e8f88f77222e0c041484059814a473402c91c72382038c8df80e51f9203ac06891c281d7144c756886f19e5039618e8029122e4aec6b39051010e005c3c640e3a382161407380bf2646470a070cd9d23850166052800d238a470435c84f300de037431491c3257e4b4c28d865b00b1037e006843881bb13cca4384010702275a06dc62b2419034601e82ce80e318ac901406f80de01c2066c00d2735032e1018e588183021c3cc40bfa3820c7404680e7286e040461d850521660a7460a91c8817b1ae445140bb863a0c848b240b79c7a1fca05ad30b23cd02ce26286b700760a4c26f835f11cd02c6043905c815f475c055c62b237902a6021853518aa04b42d540a7805e0cc2052c00d1e8901d61868b4f048a01d404740a1802e1e6a04fc00d033e32440948503081a35dc0ac839d009d025e3198443007a10b4166853903dd02460068aa11e9605bc648407d9b2a01f2047c50302ba103203ed45300f73b04778407990e63b046824077863a39643cc82f70fee08541118ac680e70c7c1484071850a0e1496982ef042210ba037c5330a5a148c279838106fe03f2036c02f283d01ae13f94b080cf141403585250a5e00dc1ab840b06f64494218806680d7472c8e086b900d30c7426285050072102c10792bf08624b7c148884705ee060c9a44067a0a200740438d0480cb201c892822d063607343fb92d90f5e24fa02ac22d0a0a14dc299915f23860c6c21b87d880a72b7c03c404f8b6e02c40e1404d8a6a04b426b404786020d02006c00d0c560132006c00d008e07dc0fc87bd091d0136006839b008e01341b4920e809b07e48f240138636013a008c62b1fa90036026804703f20de4201862700260034008805500a6019c03787690ed601ac03680fd00ca27f434280f70f9a14ac06d80a880cb011c0fc837900a618843138067080601540378769009a01ac03680fd129e27dc2a689db13660ec436a80c70736004c00680110c4a1a841658699074a27ec26d83bd063608644c080711202038417387710b86074c03287e700d20d4c9db89ff0ab22722038c04703f20de403389db07360154026862100d6189435086990c4e014c201806f0ed201b407e894f00260e9426d83bd063627ec3c089f70ed61b54006801101f207b42568f6b028614ac4fc406b80a60154037876b0ed2011c0fc837900ce276c026839b0c4e004c34382af13fa1e0403880a900d203a41be807300d6037c48081ed00ee02ec4c083390f160c5c1e884dd077901de02381f906f2013403980df12020154037868713fa19bc0894073808e07e41bc805500de1a4c4fa807113f2171402987690c4e019c3b580a913b619bc02680c70806004c00680110ee20ecc0b481d30fd221b40a489f10ae2296407e4071808e07e41bc805500de1a4c4fa868713fa014c3b4806713b61b5402680c70806004c00680110dd227fc19e80710ee203bc2e683b3017e27c455f80cd118101c602381f906f2014c03786e913fe015434989f50d0e27f4250876b0daa19bc009800d002201ac18c81030c6e18f2037c04703f20de403389db00a61b5402a866f009a189c009800d002218943108a030e0a1bf43bd806f076a01a44d982af056a03a41be807101be0c640758901020627d434a9375017a26040a9833b11e20b4c61e4071808e07e41bc8a0300de26cc033862700a6188437e87050ace276c1da86d500aa19bc02680c70736100c009800d002218943b880b302f2173c07180fd26e627d429788ef0fd60ef418d884e80cf014c36a80550cde0134063804703f20de4009800d0022019c1e9807113fe01dc5d98c4114061dc403785cf13664dcc15a807280e3014c02381f906f21bac0388a0280ef019c0298055008e07e41bc86270c421c1c37d8077266e1a144d982cb13f901de02980550c42189c38386fb0ed6019c026804703f20de4006801100ee034419480f7069a1a1c4c082d513f901de02381f906f227d402980550c42189c38386fb0ed227e42a980670daa19bc02680c70806004c006801102be0c9403d89f100ee01ac0c58a590ae603f203bc2c303ee26cc1638241130101ae02a804d008e07e41bc868701be27f416b890080cf014c36a80550cde011c0fc83790026003400881f700ee280c5d986eb13f227fc033822f0f9a)) (q (ReplayFast.packedGroup 6 0x5d62418f40807f00fc02740138a2a0c6c01984752572004c42382032875059e28b834502ce05d20c4d35525ba0622092c4750249062623a8a6b2745061604380ca830331fc101932882ff15e4533410f8e6e043c39e417d88ae3aa496f4179a01e0c8c808416d82da30e20bbc0f3025d05d679f823082e700dc1bb933a82e311eca024169a68e20840b440cb8f1a4aec18e80cb158d05be319806e82db272c3fb416b84024cea0b4c31d1a864caa066c6bb0c6603320b2c35f02c71adc1494161802e4fb20aec02f002e03ec21b822d019105662898e7a82ab4184191905e82a70c8c8fe41518c5643ca0a7d473245d0506780814082930524802414d838e06320a4c1032341051e9aa887500f5050643b884b00f701ec264412984de4c4208fc01f04de3d42077c02f0615039e021801481cb18ac94f40e18c5649fa067c0110092003403480cf01c247148e3814101d64702067c0cf2399038607780db8c5602fa061c093056634da05fd20b0c6247ea034c0af00d2036c00680110c3a030c315803708ea483c2c280bf23ca038482e87d3050611a440683990cd50386043801f1a9102fe05f863e818719bc034840f006e11d406d800d00924734a5780e101ca46fc073800f0252047c04580872166414446a87d3050611a454f82ab19fa030a073c0e5237e00dc23a84252166022c08f40e581ce18fa034c0af01b60034008806901ca1b540a340e581ca051e31580b081cb19bc31a861f0c56039490787550b0a47c418e83012676206440f881b116e21d446986df09961c9438384df0e8104ce152824c81cb483c2c280e523ca04cca1a8ed6826747c418e943522d6010c3d8905d003e0a2424990be81cb483c046829d286602fe1b491f080d3036c3378049001a00448e391cd238601a431980bf237e470418e80e502661e7c7e480430a0a051c9fa886f25763d2c221941709fe13e421482672165051e26f8f4a817f02fc8e640db8092036a0a0d1c90c5e472a09dc13b0c6618bc8fe413ba42218c48ff40b1a3f618cc9064069a38618cc8e5400d80220034058806881df4724071c631238501ce902863123f10036039800d00b101ce8de800d80e618ac03980110c3a00348fd866f014611a422b905d010e007c08e400d801a012403980110c66483407780e31fa903be114802901de03ce281803a80e7004430e8073238619bc01d80a30a06115c234912520a2021c00e811c80e7003402491c1238e004431991cb00e603947e480e39e962a842d8844300160a9c1aa825709f2041c097853b0851037e0a291d8801b003403480110163012431580b0816747cc31891ec816347148e091c90c5e18c48e591bd23863ab443780a781e61322034c0490022480c90591d723e218bc318920d016647ea006c0690c56475c034862b014e47ec01b804923e2029c8fd8475240601a4008861f052600ec1af84df0a0635e4898916b00420c04179881f13961e6485f8087001901a68de91c7014e470c02491c500d200dc23a803b09be35e48af842521660a944e587f7114a19e2053c0b100b202c431580b10cde47c40088633241a0c7402492030c3e0a4c01d835f09be140c17a93bf2262207c8b5802106021f1402180a7263e511c0a090bf0af214140ca81f503ae062a058c0110c6619bc8e391bd2382472c03980e51f9200f402480110c3e187422182930e96005412d945b259e32f2039d1c1063a0124008861f237e023414e8c3b06be0a4a034c049002219bc8e184750c3e18748df829d05260d7c0b884570145012602480ab009218ac1b6801100d218bc31991c3239211d401b91c1239a131430e82e325b24afc2189303082a46fc9aa8f5280d3012431591bd2382004430f836d239a472c05891c307e6449418e80df09e64b648af832f00d210c428d8a5f00e6345c423813b0f8e05aa058c61f0c62051c8de91c9295246fc046829d06d24c0c405915f0af23152024c36d098a004430f861d238e483c1f991310042038c319862f23ae47ec905803723e201248f282e3222e3d4c0ec8d9b1ace02c2071d1d706da483400891c7098a052431891fb23e20c7406e92d90862038a0a4c36d241a004430f83f32262471c31a91f1063a0c0417888192576037c0a1916b1faa08a41184147a38e18cc8e591bd01ca050c7e441458c62474a0a1c4f31e9504f63318264827309bc11b4137810e023482a4135806e00ac7e540e1a39a47148af80e1239104ce8e691cb238a457ca1591c8824f022c23d8054824b140c122840d0862115c8fb40f788ea3ccc26f8412809f09142818129002a027c20684b7089618240d081bd11b606dc02740df825a0372060c09b1a4e366205dc51719e5019631591e480ab16146a44011815e004435a88a300aa004435a8065019a02ec31584c52382470c8e694af237e0da431f80df239102ee8fd920f23ca47c42c283690c7e037c905400d801a4172032c0110d6a015406882431146034426280650b2602ec31583790b263f248e694af237e08b40738c5281770de48e38fd5241e47948f882290b0a0da462940658d6a033202ac0db00220494279835718d2208c060805500ca18ac8b591f12262483c0ec802117a21a3c8f240678d7a182430085910605019600886bd0199015635e84f318d20a1455a91c72382457c20592d30862) (q (ReplayFast.packedGroup 6 0x68406886310886102422b809702ce103c039802d02a101be18e806e805b023409580c7005a02fc09d916d0072043a016c281011a0a74016881d22de088c998412b82ea04ec8b6812b218105d6046829d030200b484f4171a70a05c20a8c4430816137c04b815102b647a4983916282a3034431884430816137c04b811b02a2479a08dc4430236102a0a8d1e922c642dc152809880e70684068816702ea0014207807302a245a20bac00501a2110c2048457012e103c03991e302b605d485e41a182ce036e20780cf002201a406d419d800a103c008806900e5059e0b380af01a218c430f861d0886102c26f8097081200f420780df033a473c15c91dd054e041a0cec0d1081e037c22186310c3a102420584df02b609e40bd9023216a32c423d8d3d047e47720b3c00523a900e61b48038805b0c6c016415186360a74016410f863a00cc016851702a20a7445f8c3702cd012e017946300961e5a083c5b109f2041c3a5825708521744087418f805e3d6c3098e5880730c6c019803882372cb4139811b0159063659686c901d906060b8802f25ba04820bac17105b2216495d9417187218ec950416f82e20b6442c863b15b9056e13980fe82af0d7c95d8f5704c10546410934727ca2b1a002c16f0009050e046808720c904668c78e75228d00b6019802c80df2074111821b0fe61fd496192f9265a4c42002c005028601bc1b6811925b2107421092d3070a119423485910bae06d2016c02d0e65053e020817480a700bc029414b802e01b2095c29b0112012c73f411980de13cca43819d0a4614b4210814b01f902e605c8019003a3e1a028c051003200747c040519f52005c81d400580a2001205cd043002e3eba054d037002e3e9a029c29b049d012e18e8001005a08d2002c16f000900e6625802d84d252c2002c00500960014021812d0a6a053c01c4005828600b4029800503d202a409583ff02a213d410b81a5068502a60548f7900324072054c01d002e3e32016c14300a6001401680a91f2600847c640a98036006484a4053809207a402480a9007a014a054c0a903d20122054c0a9000a046401680b88233006400e8f7a81733e8400b9030815301240f480a9007a0124029c4431e960e0c55084ed00a612ec09180b9298d02a602481e90152001408c8f81003a03bc7d44119802e415a073cff1002e419a054c0490152039c01e831b000a00042218f4b07062a842768053017252c2073c0a90092001407381e90636000408c8f8b003a3ecca588151825613d41ff8c6102b606940ab4119802e006482380ef8d720fca073c04903d202a40248005068e0c6c00080e700d63f32073c00500020c6c1a3801700321ae41f9806b207102a60a1804903d202a206ec0d71f1200747d840d7802e006482240a9800a3f2c00b9052809b000418e8205041650f4563402d82560372002c0ef01ae001431986bd0152427a002c02d011a021c002808101de035c026811902a204b40734151a162407c85290a704fa01fe18e94b0805b05bc0c780ef01ae013408c807f0286429c858802d00ed04863fb880926fd03be0b7804d0232035c090803303d203bc87b90f5204e0c8404387990fee202410f937f0446503c87240ef80660c6c077806c824318c402686b9037503be03581a081af0db406b4051a5a613cc037840b276a12dc210805081db193c13f81e5281e199c1748cb0815b00f42218aa114f6005425d80ad0241035e0b7818f01ae01fe021812d0a6a012c01cc0ed0c3e137403f803881af063c077808b023200bc0268151234a469c8d1847b054a39b445288a70f524d1c06b8c3901f2088c558904d01f609647de4151831e03bc0268119011600bc198879b0fee2184969813308ae05c48dc414f8c62068a099c8330c262b1a077c16f009a04640c780ef011600bc19887f7101204cc190928b18724dfc111940f24b904ce017821f0442088ca07947881df0464045932905ee1edc02640b79ea23a7c077406da8ea4ca2026c36d02de01b402681512195013603686b90232022c0c780b70c5648ac916922902661d5423d82a509e6050c1f985790cf63f8489d804d114a36ac8bb40b781161ae42629285250e4a2423d82a502860fcc0998e6d200a454c2bc88a51b564b04200406d823201b405b90d121a6433418e81431f2600a448b8bd10fee43243cc8d67010e408205bc6b9023218ac886814307e60c747cd8dc90d3a426a036c119016e01bc318862b0116053c0c6918122fe0c74036414f863631fc036822d02863fa205bc119081e01bc0c09379016e053a0c0c08b0302063401780cb236902de91a847b054a02dca0b40ed8a6a2b8466284950c021784076804b070d068e29a8043072a010c096853500960bbc1cb80ed034e07840d641a1810e022c04690248297117c203407f87e6052c276836b00fd062e315921882330db40b781a321c6435c02481a10d720a1455a811904c6005486f90d5025a062c85141a3834606860c681a08347022c3cd886100de18c4969845702e247620cfc81f1012067a0d0c1430059067e1b48d6082bb020c0ae419d89e60e02047c08f169d01d603a9476833718cc18241998c9a516a0c9c1fb0019028e32680a2831f18c4037418d825a14d4a43418b86d202341508bd1063e43820acc469153e103421884df02b1) (ReplayFast.packedGroup 6 0x43ac085805a803f007c35a81050b0a04aa06dd2690d6a041423a926680ab3a9400b8029001207ec316926122923c6c02a926480e701cc1a040d9802e00a404287990fee067c09992150d6a041401480a18f32067c0909212813f0ac406c40558f3621dc9fa805509c2138c239846f111d026e3cc881f06d20bcc039cd5926e101763c681570681013e2c2808d06d20bcc973881f10364b7496188d3034250041758727093a0a3c9d7403f8052028201ec6b728ee0c343a5803b0d9a4c3412e400981e60022019c03700b9007e83b91990296400200dd1df002704848f9400981de01d400480e1019e004c03480e48027508422b82450862140c00d8355013e00fc0098585007a18ac8d586190066421c00f808725ed004e3159299236e004c944403f809e161401f404fa51a46ec94e92a70a2a0c6ca28401b80d2006a01ec0370079006e00d8245086205bc2c28099007f18ac94a8d992365006e034801a807b11d420a92d5089d006e08b8099048a10c4281862b00360834885401ba1fe402c114818d0c324222004c0cf01c2006c2818009041a18ac12284310d82103c93f92a1220600fc5d581b5235d002631582450862026c2c28d990a060834360840f0ca600f403980090126013c8564073808a00dc081814900e646d201ec2450862026c2c28d99284212dc3608503081e04c422586090ae600f446d93d527be06f4766409b848a10c4360866f0c564a247b692a90a263b6418e81471de2089440f88bd108e4cec99586e326360ebc529826a8037038406786c101b619fca108457003605d401e862b210e4a5c043809b0a2e068a00dc03d003618ac8049279210e4a5c014818481c301d40708065019d038606780fb01c202340b4862b25224a7c01b812481c3192c080810d067e03841b48245086205a4315803f25224a840d691ae8203192c1229421021a10c422b80e1023e18ac88181012541047e0ce9293030e442207dc0cf023e059c01e808d2842115c07d81a10c56218496e879d034a4a14094907e81f7508422b80fb0282053c31592a7211e04e494c4167819e03ec325803d048a5084086843108ae02340a081a110b2217496e92c5263618ac0d292871de202ec93c80432341050604680990c56423c94c92a9003e050208fc0cf2842115c01e811f034221843ce862b0336059a08fc62b211e047c887419b90c21e7442c92bb005e0a6c75181ff0439053e0fe80410c66066c0a780fc82cf06fc0b3902c837f443c1b490f2837b08a476c41bba0ea0a94812412ba096465c0958fba831f023404ec037024211d49aa92dd0b15020e2c2819f25ba21d404e405b806e016c0458585204a43a40958f9680b700dc92f90ed20f2016c8014079806e47cc09092dd0b0a4ad202dc083002e063c02d80788373005c0a641a18b0a4ba2021c0430c62084c0d082872769023e80b908f25524e84068407580ea023a0dbc875033d06d61af81ac836749d4931807d24d5023e5a79477011e0b8412341ad806a06b20c6c017031905f6006817c813307ec04c416983f60672047c30d011d01ce289816900e506ae06780ae829b1e6c4308877015903ee2328501081903561af82a70211034e00e81aa80bb05a40d3405b8a0a0c4401880070f56097c3ad80fb00b6104402f805d043206540a680d280b70c440418017000e1eac07d80d101aa08640e3945700b506c622b809a835b146c3fc935a835300c40d4408b8116083423b8ac4823711dc018851302363cca0d3c84b10ee069a095c475025506ae3c6825f258a216c69d41a9811611dc02a41a79d723b0426441a586d2202440f82f3040e094a04ec09d27e9068e04f91aa831b0094041818c8343186c47e418d81f6032200dc01f00363e0a084c64d0d6e00ec3a5810904ad060601a80ca81230bcc98f881f09be4b74048417d80d2484a0bdc62b22b505d6315929882e301a4315920a82df18ac9534167810a34aa0a8c12d05c5034601280d0827713cc0be92d28257021c00b8d4881a3020c068411b89be0832087c47500a9030628a8585018103de03491c881a3005c26840cb8a2a03da05fc08d0ef2349c42140b5802e02c2059c51300f102c601584371a0902b69fa8585013b137c048409981b602ba048d38b081901ce43b8cf2809b0134065403d88d25082016c02d009601cc048808d01a2110c2048457081616c426f8005012e00f4207809923dd02460488073005a09cc8ef4091816a01cc025802d012200f400a80810886102422b840b0b62137c0688097081e02668fa80b303020a7485c809901624592048c02d23e200f400a808100e60344221840908ae102c2d88097009600b420791df0166056c3d890b9023602b482b82d908f60a94048923d0c7618dc31c823d037e09fc5d8809d192502d6016800523dd01ce016840f002201a4059404ba3a200b601e8443081610242d8802d0162012a037c29d00dd012e03981a101a218c4221840908ae025c0b3840f011a02d409d804b218102d6046829d030201bc8614073805a110c20584090b6200f403980b189f2099c21482a7102101ce0d0802d0122059c06886310c3a103c03991e702764304899817b063a022c82f801d031d01ce221840908ae034404b840f00e602c40b790c280e7034431884430812115c205831d031a42dc0b880b4805b)))) (q (q (ReplayFast.packedGroup 6 0x531a001c0010006415c004801d2255000e0008f75000600dc00991ef016647d2009c00300023dd401b87990216006a001d1ed0003001c01680010006004c00e90548027002489440038002000c09b803700ee04dc00991e70c9604348f44003a3c20006003802d0082000c0008039000e00fc021831d00fe09a406a8c4a8087063c0048043003a44cc19191348087063c0aa4041811a00e401f836d006e0594039403f800e023401c803f06da00e201fc04100de01048ff82a702ca0a7412a88090076095c01f875f02fd010602086d523f247f415386b702c61d2c01d825706be4c3426f876305ee3cf4533404182a647fa01cc0410012014401c9063003a44da01cc009008640cc02180030072013c2628f6f05c5013e001819f10ea4b74004912f1cb6397c02740438006067c43a8039003a010c82d81512091010e0fd804280a301040049059003a44b2021c01d0085013e2c281a1099a132c22c845b0a0e14349d84043809e161409f84ca808304dc021810b014200dc0204043826e010c01b809b00ee4852021c13700830104021806d098a4cf4171404380c600fa020c19f240100fe96e887525d221248fc4007800e3f3c0038fcd007e0db401f80071efa010400480508083010404280530cde033402140539afa3f5a020c08500823f4403e809d1fb20c8c7eb4041810a00247d59007006e52e43cc92bb024204cc0bc403f800e3f34003803f1efa00240208051803a3e8a020c085000a0024020900d1f6600dca5c8799257604cc80d811502424062020c085000a067c3cc80371fa100fe0038009007e0104000800300aa00747c58f8506d2067c029824f10ea01447bc4055800600040048fab1f660da40cf8053049e21d47c68051853a014405c40419efa3f6c020808500da4ccc7e9808500aa3e747c7829d00de50249d08f9e80ab017c021cfd900de3f5a020c0b71fb60214036819f10ea010c02880411f1d014660a850519e5010e7e080418806010a01fc03f008200747be404180123e8a01fc03f1f0600dc046805a807f02147e880370f321fdc099819f2036048408590188053006400b903e803f021c009c475023a115c2d94007803e477c00f8f75003e001c01f8d7d0052002402887990025007e003803f008204dc0148009003e01dc06691e8808304dc6be802900120334058879900ee0484908403f800e00fc020906d010e001492c800900a200a43cd887710c202b492f4041800e00fc7ba8029000e00fc00480510f3204843fb80b700f20154020800500c101068f9840300820014318864b0916305402194a700ae0a347a781af234101e6002805f00c343e40a690f080bf100c0a74055800a4a3c0a69282807f00fc09b8009003e00a402a800520f2053483840558806002400f802900ee001402f806124ea49a48758055024e49c2030c0090052007c03680770806017c3cc87f7000a042c030814d233643b493982e5054a023a030d26721ce0e4423d80d080bf053c8f44055800a042c0a69268807f036406d401f8032005c81c40078052002400f805100aa0db4003906d24ae496404380b324ba0c8c051925b08ae0472003c03b09f213fc1b6802900f2017c01d84f909fe137c1b6874b005200240428ac90f36048443b80070166132c2bc8a67007e4a2c3af80a308be095a01fc76305a1001e01480070f562b243fb915124fe08b40b080b5086e065c0ae81af039a0324030846d0a0a467c01f90f080f300ec26f874b0052002483d9277229e021472a879910ee0484265927b0af20b443b18a6680ab007c02a905680bf41f4046809d01664204085908280ab015427992d30816119422f844b0c0215942c8838480ab002400f80510052015492f925724b2021c059925d0216043c92d40558012007c0288029010a1e640908055251a4a0403c927a80ab00a40048051010a1e643fb80070f561e6c43b884b0c9604348f691f500f6454405b90f1017e11b493f822d016a10dc0cb81af039a14140648061233e00fe1468311013d007e00f8055026e0db4004803f20de40e483880191caa01f443b907301c24fb423a9074807f0db432680f10076137c0148017007e01dc43b805f014618d422f82570ebe299c2bc84cb23c5017e01d84f909fe0db426f874b0c9a043416880d724d10156046836d0c9a00a4004805f00aa006481e903f00fa0374086818f2085015600481fb0f361e6403b88770242038405190431c3e388c22f810906be0152070c03b09f213fc1b684df0e96193408682d1211a035e3b1817f099502c605c806f01ad017e0148017007e1e6443b8861024200ec27c84ff0c9a03c43a5805f0c6a0b4430187630896299c96d840880bf0db401d84df0c9a0434051845f04ae1d7c53385790996481200fc01f01b641bc09b80092072006401480070f3201b403b87ab0fee412c83b86b5020a41cc116843701624fb40e681af00be0184282846d06220a340dd809f81f2065404f40db811a00a4004805b003240ca02dc799033e418a02ac5f906824dc4147829905f60bfc9b0401f826e036400b806d003e0b8c0969162803f036400f926f24c606cc0b086b5020a11d4939401f802e00a406c87990fee001c3d5807700da015411681cd035e0c4414691e102ba10dc0b080b10192018428280f9032a11b406d801f013e) (ReplayFast.packedGroup 6 0x7400880090016195c0f48143001e3fbc91f9065004e06e2007c011001200cc006802f0c66195c0078035809e4772017c02f0022476a00ec02f003a0034008862b04e616bc90f402f806609cc0178033801a004404c91bc805f003401681e9005e002400586d5098a057c01e812e805f00bc008800f0012002c18f851702be48fc7fe906b00ea021408c402f8022003c005831f005e4eec8e7402f8016002440f88750175007600891d6801b00448e9800d0023002c00484c502be015a006c00d00121314005815f025e01d4008400da3b2002c00480351b3a032c04691dd001a4f2470891ce801f47c400e8029001e098c0c5401d8c5600a400e921900520024005815f03d2018402180c12491007601492370c5600a490c92410052023400e92490016057c030401d801600a40258ff1004e00240a681e901cd0026002801d02624ac4004801da862002e005801b0039002e0058039025a01c200ec039001604b48ea400b805e4744019800f0356098c01780330356473c02791dd003a00cc0d5800b019a35f401d403383f602bc017c01d0132006a00ec01d0002033c010c01102e1007600e91cf00b209cc8de401d80b6008402c805b006e016c01091d100b60084046804f23ba007401c835f025a058a00ec02f1012207c00e402f80b600fc2bc80210072013c8ee812d005e47640199426805f0624003802e807f008401c804f23ba04b404882f7042e09a401f825325c2476201bd1bd0043000401c802100aa3c12010c001019e00a401b800103260c040b9802106d21854085817c804300a4046802080b7474c00088228073017403180f700b600e2031c00500ea04ba030c00502ed0176008800122c1016e0048005025d015e004812e80ab18ac76b404d806618d2022c02d1f9500761798d591a8d004e0548045003a3dfa002c0050025012600091d0800b015c282804d00aa13cc00282e3025a012420584310002473c8b091d3011a00d420b9355033d015e02a84f3081a0e1422b8579009a004c0248001239e023497492dd033d004e00991d0809b013402a871b156a1ae427992d9081a016ca44404d8d82015438d8ab50d7213cc07780bd0c9e015ca43840d04e6013402d8ec50da23bb4333405b8c9e1d4409e405780aa1c6c03386b909e614bc37686cb0e9e03f422f840c80ab004c1b691dc809b12e432787c080771adc01d864d009a028a029c24b0286022408890b480a300e407b4017802e02fa026c40508be041a003c0070005011e051845f02110116022801901510086010804680230124019801080830db401fc113006718bc01f804100a200cc02680530c564834180817280a7006c020404d80820004067862b0082064c01f803300a200dc3179289250e16142898497010e48340ac905c806701440208009007e18bc01980290036064c0298193006e023402a804d22b90156315858506d24c8c8ac4053a29a452c0759148806700fc02880530c5e01040198009000244ec31780330012015402b8513001233cc043886f258a18ac77881c52081015e0c9817a80ab064c00491550b0a144c266886f258a3bc421881b10811014e3178041001200040294033801200040198053a2b218ac8a04033806e000430e80530066069c04088210f3605ac0d54053863a144c01b861f158e51043fb87f505ee21d40c184c90dc2137c38386ce80a30144318881280a3010400080e28083475c055866f0082037a027c08d0105010631791db0c5e00fc8e880410c3e144c08d80c5008642d40ad91cf009e52b48ee81b70999013e05382a710ee208401d874b02124c3417b8e56808307a402080438102098c0a14041828a00fc3178fcb03d2010400c80750151010601580b323b500fe8ea80710002471200fc02d003d00e68ec81fb00d100be09a91d280530e8400091c080370004067401380020122003ca6707863b82001c307003500060f48001005a001a000c0090006000413180930072100c11d8029003e09e4153812315ce03f4896801f054e09fc6858b2d0612004c01f800900fe000c0358311063600ba01fc36f021100be131809304e60b8c017909d22ae022c8ae402f84c6024c59686b5020a1db407686c90d8a083437f853d212500060008029801244ac001c003005a007c0f480290005001e003801f84fe503c10b930105d20c241f482db03320dd4130400383d2000a00dc25126a6004a001c0030036098c04991ed20b20074020802f2175006e0018043006e2cb413182f70102007c01f801d0036079422b80ed0d92102c218819120bd006e1318081006e2cb417b803f00fa024c184827f1a16131436082ad003640bc130801301160dbc848401f84c6020401b9057003a007c05991f30d8247d2001c00123da010c2628037009e0074043801f01660144000925b098a000a028c0010216000c92e404f8002415a021c043009e014413982e323f1014601b827f04e62cb4131940f05c60bdc0408093044601fc028801d007d0146815908d021605b4845404f808609cc17191ee808700048f69057003a021c01b879b0086000c92c404390c2212c35c813a8037002400d807d01b90106596826305ee010201fc03f281d0106a078081007f088c02e4029805a001a00dc02900363eaa01cc037005e426200dc029003a3e12009c0e904a2)) (q (ReplayFast.packedGroup 4 0x414a003c00b035600048ec40038036006400281ab0002000c0638477041a137c6bc8095002a4582001c00d000a06ac0008009216a000c00391dd009e042c007400783560004004832323b1000e00e800d000a06ac04681810002013c8b091dd054e06ac004800308060044003401d809206aa008c1d5064e07cc008401983d206aa002c005004e06aa005c10b001306ac006801f00b6000400491d1001a016c0148001009e4774005800d000200a402791dd003a01d40168fcb224e003400c8073004600ea005c35f0015007e0d5800d000a00a4000840f003e013c02680a523b900a600280278002475200dc24b001b009c006801b004e00340008020804f01940d58001239d007e01491d0803b35f401a400f80524912006c031003e003c8ee801d1c224f24829802723b201d4017800d224e034c85a4027801e009a00ec00f23ba0104028400f801e00747e5400f8062007c007808b2169007600f802b003a00640578075224d0076018801f035242d401993c9015e09f4061801d23b236748b04033829a00c600291d4805f007c0c0801d22c1007e057801f23a5009e02091dc801b008c01890b501260032004c00900a500760048424802b002407a40118012360a007c00901fd00360048014801701040234009801a00bc31980970066) (q (ReplayFast.packedGroup 2 0x2001c1fb000306ac0008003008a00340038003001206ac04b863300320014046800100ea1ad4009814d28ca4772003c00303560004004802500be42d2001c00d003206ac000805b0006001c23a800b1fee41a401580168017016c001800b035600047e5400b801a06ac02d800708ea0064046800102c2) (ReplayFast.packedGroup 0 0x30042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36028 : (runProg 6 (evenMask 217) (s36028,get4 s36028 0) p36028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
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
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h37 h50 h66 h77 h83 h89 h98 h101 h116 h118 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,Z6827,(R u1 Z3 1)⟩,⟨Z897,Z4546,(R (R Z7460 u13 13) u77 77),Z897⟩,⟨(R u96 Z1657 96),Z5259,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z6036,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z194,Z3715,(R Z6988 u89 89),Z194⟩,⟨(R u118 Z1130 118),Z4770,(R Z7714 u89 89),(R u118 Z1130 118)⟩,⟨Z2009,Z5412,Z2009,Z2009⟩,⟨Z2819,Z6238,Z2819,Z2819⟩⟩,⟨⟨Z359,Z4006,Z7143,Z359⟩,⟨Z1315,Z4915,Z1315,Z1315⟩,⟨(R u98 Z2180 98),Z5662,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3049,(R Z6436 u83 83),Z3049,Z3049⟩⟩,⟨⟨Z551,Z4270,Z7318,Z551⟩,⟨(R u32 Z1521 32),Z5069,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2306 37),Z5813,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6720 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,Z6887,(R u1 Z43 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4630,(R Z7506 u116 116),(R (R Z962 u17 17) u51 51)⟩,⟨Z1799,Z5299,Z1799,Z1799⟩,⟨(R u113 Z2514 113),Z6086,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3821,Z7054,Z263⟩,⟨Z1164,Z4798,(R Z7821 u116 116),Z1164⟩,⟨(R u48 Z2038 48),Z5505,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R (R (R Z6298 u13 13) u77 77) u83 83),Z2840,Z2840⟩⟩,⟨⟨Z401,Z4070,Z7181,Z401⟩,⟨Z1380,Z4933,Z1380,Z1380⟩,⟨Z2214,Z5696,Z2214,Z2214⟩,⟨Z3115,Z6480,Z3115,Z3115⟩⟩,⟨⟨Z595,Z4338,(R (R Z7347 u89 89) u116 116),Z595⟩,⟨(R u96 Z1559 96),Z5132,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z5839,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,Z6748,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z6911 u116 116),(R u65 Z127 65)⟩,⟨(R (R Z1037 u83 83) u116 116),Z4706,(R (R Z7579 u83 83) u89 89),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u98 Z1846 98),Z5339,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2644 50),Z6124,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨(R Z296 u66 66),Z3858,(R (R Z7078 u13 13) u77 77),(R Z296 u66 66)⟩,⟨(R Z1200 u83 83),Z4852,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u112 Z2076 112),Z5545,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2979 122),(R (R (R Z6328 u13 13) u77 77) u116 116),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R Z483 u9 9),Z4134,Z7213,(R Z483 u9 9)⟩,⟨(R u32 Z1425 32),Z4994,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,Z5728,Z2236,Z2236⟩,⟨Z3158,Z6576,Z3158,Z3158⟩⟩,⟨⟨(R Z720 u77 77),Z4410,(R (R (R Z7400 u13 13) u77 77) u89 89),(R Z720 u77 77)⟩,⟨(R u96 Z1601 96),Z5177,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),Z5868,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z6772,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z165,Z3670,(R (R Z6944 u13 13) u77 77),Z165⟩,⟨Z1090,Z4743,(R Z7654 u116 116),Z1090⟩,⟨(R u98 Z1963 98),Z5389,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u118 Z2776 118),(R Z6182 u83 83),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z335,Z3878,(R Z7105 u83 83),Z335⟩,⟨(R u96 Z1238 96),Z4888,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2140,Z5574,Z2140,Z2140⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6380 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4206,(R (R (R Z7294 u13 13) u77 77) u83 83),Z518⟩,⟨Z1471,Z5041,Z1471,Z1471⟩,⟨(R u48 Z2261 48),Z5767,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,(R Z6657 u116 116),Z3250,Z3250⟩⟩,⟨⟨(R Z774 u77 77),Z4482,(R (R Z7425 u13 13) u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1639 32),Z5223,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2436 112),Z5974,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3458,(R Z6795 u89 89),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R Z6850 u116 116),(R u65 Z24 65)⟩,⟨(R u50 Z902 50),Z4570,(R (R Z7473 u13 13) u77 77),(R u50 Z902 50)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5269,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),(R (R Z6044 u13 13) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3721,Z7005,(R u1 Z206 1)⟩,⟨(R u118 Z1140 118),Z4774,(R (R Z7722 u89 89) u116 116),(R u118 Z1140 118)⟩,⟨Z2021,Z5425,Z2021,Z2021⟩,⟨Z2823,(R Z6250 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z375,Z4022,Z7157,Z375⟩,⟨(R u122 Z1351 122),Z4920,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2193,Z5670,Z2193,Z2193⟩,⟨Z3061,(R Z6448 u83 83),Z3061,Z3061⟩⟩,⟨⟨Z559,Z4286,(R (R Z7326 u83 83) u116 116),Z559⟩,⟨(R u32 Z1531 32),Z5078,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z5824,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6729,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z6892,(R u1 Z91 1)⟩,⟨Z992,Z4646,(R Z7518 u89 89),Z992⟩,⟨(R Z1813 u97 97),Z5309,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6108,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z275,Z3826,Z7059,Z275⟩,⟨Z1173,Z4817,(R Z7842 u116 116),Z1173⟩,⟨(R u48 Z2047 48),Z5524,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2866 u54 54),(R (R Z6304 u13 13) u77 77),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),Z4086,(R (R Z7190 u13 13) u77 77),(R u65 Z434 65)⟩,⟨(R (R Z1407 u83 83) u89 89),Z4940,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2224,Z5701,Z2224,Z2224⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6498 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z614,Z4354,Z7363,Z614⟩,⟨(R u32 Z1573 32),Z5143,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),Z5852,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,(R Z6753 u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z152,Z3649,(R (R Z6917 u13 13) u77 77),Z152⟩,⟨(R Z1041 u116 116),Z4722,(R (R Z7587 u83 83) u89 89),(R Z1041 u116 116)⟩,⟨(R u98 Z1859 98),Z5357,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2648,Z6142,Z2648,Z2648⟩⟩,⟨⟨Z306,Z3862,Z7083,Z306⟩,⟨(R u32 Z1209 32),Z4858,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5551,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u122 Z2991 122),(R (R Z6344 u13 13) u77 77),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z491,Z4150,(R Z7232 u116 116),Z491⟩,⟨(R u32 Z1432 32),Z4999,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,Z5738,Z2240,Z2240⟩,⟨(R (R Z3184 u54 54) u58 58),Z6586,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z744,Z4426,(R (R Z7407 u13 13) u77 77),Z744⟩,⟨(R u96 Z1605 96),Z5192,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),(R (R Z5895 u13 13) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,(R (R Z6779 u13 13) u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z175,Z3682,(R (R Z6965 u83 83) u116 116),Z175⟩,⟨Z1095,Z4747,Z7671,Z1095⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5394,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6190 u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z345,Z3882,Z7114,Z345⟩,⟨(R u96 Z1245 96),Z4900,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2161 u34 34) u58 58),Z5578,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨Z3031,(R Z6402 u83 83),Z3031,Z3031⟩⟩,⟨⟨Z531,Z4222,(R (R Z7300 u13 13) u77 77),Z531⟩,⟨Z1484,Z5053,Z1484,Z1484⟩,⟨(R u112 Z2275 112),Z5777,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3254,(R Z6666 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4498,(R (R Z7432 u13 13) u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5228,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),Z5982,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3464,Z6802,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,Z6867,(R u65 Z29 65)⟩,⟨(R Z931 u114 114),Z4586,(R (R Z7484 u13 13) u77 77),(R Z931 u114 114)⟩,⟨Z1770,Z5286,Z1770,Z1770⟩,⟨(R u112 Z2481 112),Z6056,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7036,(R u65 Z226 65)⟩,⟨Z1151,Z4778,(R Z7776 u116 116),Z1151⟩,⟨(R Z2025 u101 101),Z5463,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2832,(R Z6272 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z380,Z4038,Z7168,Z380⟩,⟨Z1360,Z4924,Z1360,Z1360⟩,⟨Z2202,Z5684,Z2202,Z2202⟩,⟨(R Z3078 u58 58),Z6458,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z563,Z4302,(R Z7332 u89 89),Z563⟩,⟨(R u32 Z1535 32),Z5096,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5828,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3321,(R (R Z6733 u13 13) u77 77),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z6901,(R u1 Z101 1)⟩,⟨Z1005,Z4674,(R Z7553 u116 116),Z1005⟩,⟨Z1818,Z5330,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z6112 u13 13) u77 77),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3830,Z7066,Z282⟩,⟨Z1189,Z4827,Z1189,Z1189⟩,⟨(R u112 Z2061 112),Z5529,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2882 118),(R (R Z6314 u13 13) u77 77),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z459,Z4102,(R (R (R Z7196 u13 13) u77 77) u116 116),Z459⟩,⟨(R Z1411 u83 83),Z4950,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2228,Z5706,Z2228,Z2228⟩,⟨Z3145,(R (R Z6510 u89 89) u116 116),Z3145,Z3145⟩⟩,⟨⟨(R Z694 u13 13),Z4374,Z7381,(R Z694 u13 13)⟩,⟨(R u32 Z1577 32),Z5154,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),Z5858,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,Z6762,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z156,Z3656,(R (R Z6932 u13 13) u77 77),Z156⟩,⟨(R (R Z1065 u17 17) u53 53),Z4734,(R Z7616 u83 83),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z5362,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R u113 Z2718 113),Z6153,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z320,Z3868,Z7093,Z320⟩,⟨(R u32 Z1216 32),Z4866,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2116,Z5562,Z2116,Z2116⟩,⟨(R u122 (R Z2997 u114 114) 122),(R (R Z6348 u13 13) u77 77),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z501,Z4166,(R Z7241 u89 89),Z501⟩,⟨(R u96 Z1446 96),Z5007,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z5744,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u122 (R u118 Z3202 118) 122),(R Z6630 u116 116),(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨(R Z748 u13 13),Z4446,(R (R (R (R Z7412 u13 13) u77 77) u83 83) u89 89),(R Z748 u13 13)⟩,⟨(R u32 Z1628 32),Z5198,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z5956,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,(R (R Z6784 u13 13) u77 77),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3701,Z6975,Z185⟩,⟨Z1116,Z4754,Z7683,Z1116⟩,⟨Z1984,Z5402,Z1984,Z1984⟩,⟨Z2795,Z6208,Z2795,Z2795⟩⟩,⟨⟨Z349,Z3886,(R Z7121 u89 89),Z349⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4905,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2167 98),Z5583,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3035,(R Z6416 u83 83),Z3035,Z3035⟩⟩,⟨⟨Z542,Z4238,(R (R Z7306 u13 13) u77 77),Z542⟩,⟨(R (R Z1513 u77 77) u89 89),Z5059,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u112 Z2285 112),Z5781,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3259,Z6694,Z3259,Z3259⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4514,(R (R (R (R Z7438 u13 13) u77 77) u89 89) u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5236,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),(R Z6006 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3500,(R (R Z6807 u83 83) u89 89),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3555,Z6880,(R u1 Z37 1)⟩,⟨Z941,Z4606,(R (R Z7490 u83 83) u89 89),Z941⟩,⟨(R (R Z1791 u33 33) u51 51),Z5291,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6076,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z258,Z3763,Z7044,Z258⟩,⟨Z1159,Z4787,(R Z7786 u116 116),Z1159⟩,⟨(R Z2029 u101 101),Z5483,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2836,Z6288,Z2836,Z2836⟩⟩,⟨⟨Z389,Z4054,Z7174,Z389⟩,⟨Z1373,Z4929,Z1373,Z1373⟩,⟨Z2208,Z5691,Z2208,Z2208⟩,⟨(R Z3103 u116 116),(R Z6470 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z588,Z4322,Z7341,Z588⟩,⟨(R u96 Z1549 96),Z5109,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z5833,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z6905,(R u65 Z115 65)⟩,⟨Z1015,Z4690,(R Z7569 u83 83),Z1015⟩,⟨(R Z1840 u34 34),Z5335,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u50 Z2640 50),Z6116,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z289,Z3854,(R (R (R Z7071 u13 13) u77 77) u89 89),Z289⟩,⟨(R Z1196 u83 83),Z4847,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u112 Z2070 112),Z5538,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R u113 Z2927 113) 122),(R (R Z6324 u13 13) u77 77),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z473,Z4118,(R Z7202 u83 83),Z473⟩,⟨(R u32 Z1418 32),Z4972,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2232,Z5716,Z2232,Z2232⟩,⟨Z3153,(R Z6525 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z715,Z4394,Z7393,Z715⟩,⟨(R u32 Z1581 32),Z5167,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),Z5864,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,(R Z6766 u83 83),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z161,Z3663,(R (R Z6937 u13 13) u77 77),Z161⟩,⟨Z1071,Z4738,(R Z7636 u89 89),Z1071⟩,⟨(R u37 Z1928 37),Z5374,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R u118 Z2764 118),Z6168,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z328,Z3874,(R Z7098 u83 83),Z328⟩,⟨(R u96 Z1229 96),Z4878,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2133 u97 97),Z5566,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3006,(R Z6358 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R Z509 u66 66),Z4190,(R Z7281 u116 116),(R Z509 u66 66)⟩,⟨(R u96 Z1456 96),Z5032,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z5749,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3235,Z6646,Z3235,Z3235⟩⟩,⟨⟨Z769,Z4466,(R (R (R Z7419 u13 13) u77 77) u83 83),Z769⟩,⟨(R u32 Z1634 32),Z5206,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2432 112),Z5966,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,(R (R Z6791 u13 13) u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3707,Z6981,(R Z189 u66 66)⟩,⟨Z1122,Z4762,(R (R Z7699 u89 89) u116 116),Z1122⟩,⟨(R u37 Z1992 37),Z5408,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6226,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z3990,(R Z7127 u89 89),Z353⟩,⟨Z1309,Z4910,Z1309,Z1309⟩,⟨(R u122 (R u98 Z2176 98) 122),Z5649,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,⟨Z3045,(R (R Z6426 u83 83) u116 116),Z3045,Z3045⟩⟩,⟨⟨Z546,Z4254,Z7311,Z546⟩,⟨(R (R Z1517 u77 77) u89 89),Z5064,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨Z2295,Z5786,Z2295,Z2295⟩,⟨Z3264,Z6713,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4530,(R (R Z7454 u13 13) u77 77),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1653 96),Z5252,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),Z6029,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3506,(R Z6814 u83 83),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,Z6828,(R u1 Z4 1)⟩,⟨(R u50 Z898 50),Z4550,(R (R (R Z7468 u13 13) u77 77) u116 116),(R u50 Z898 50)⟩,⟨(R u96 Z1658 96),Z5263,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z6038,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R Z6990 u89 89),(R u1 Z195 1)⟩,⟨(R u118 Z1131 118),Z4771,(R Z7716 u89 89),(R u118 Z1131 118)⟩,⟨Z2010,Z5414,Z2010,Z2010⟩,⟨Z2820,(R Z6242 u83 83),Z2820,Z2820⟩⟩,⟨⟨Z360,Z4010,(R Z7152 u116 116),Z360⟩,⟨(R Z1333 u58 58),Z4916,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u122 (R u98 Z2182 98) 122),Z5666,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,⟨Z3050,(R Z6442 u83 83),Z3050,Z3050⟩⟩,⟨⟨Z554,Z4274,(R (R Z7321 u83 83) u89 89),Z554⟩,⟨(R u32 Z1522 32),Z5070,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2309 37),Z5815,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6722,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z6888 u83 83),Z88⟩,⟨Z989,Z4634,Z7510,Z989⟩,⟨Z1801,Z5301,Z1801,Z1801⟩,⟨(R u113 Z2515 113),Z6087,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z265,Z3823,(R Z7055 u83 83),Z265⟩,⟨Z1165,Z4802,(R Z7822 u116 116),Z1165⟩,⟨(R u48 Z2039 48),Z5508,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2861 u54 54),(R (R (R Z6300 u13 13) u77 77) u83 83),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z403,Z4074,Z7186,Z403⟩,⟨Z1385,Z4934,Z1385,Z1385⟩,⟨Z2217,Z5697,Z2217,Z2217⟩,⟨Z3121,Z6486,Z3121,Z3121⟩⟩,⟨⟨Z601,Z4342,(R Z7349 u89 89),Z601⟩,⟨(R u96 Z1560 96),Z5136,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z5841,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R (R Z6749 u13 13) u77 77),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z6913,(R u65 Z129 65)⟩,⟨(R (R Z1038 u83 83) u116 116),Z4710,(R (R (R Z7582 u83 83) u89 89) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u98 Z1848 98),Z5353,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2645,(R Z6126 u89 89),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u66 66),Z3859,(R (R Z7080 u13 13) u77 77),(R Z298 u66 66)⟩,⟨Z1201,Z4854,Z1201,Z1201⟩,⟨Z2079,Z5547,Z2079,Z2079⟩,⟨(R u122 Z2984 122),(R (R Z6334 u13 13) u77 77),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z486,Z4138,(R (R Z7221 u83 83) u116 116),Z486⟩,⟨(R u32 Z1426 32),Z4995,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,Z5729,Z2237,Z2237⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6577 u116 116),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R Z721 u77 77),Z4414,(R (R Z7402 u13 13) u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1602 96),Z5181,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z5870,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R Z6773 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3675,(R (R Z6945 u13 13) u77 77),Z172⟩,⟨Z1091,Z4744,Z7659,Z1091⟩,⟨(R u118 Z1966 118),Z5390,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2780 118),(R Z6184 u83 83),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z336,Z3879,(R Z7106 u83 83),Z336⟩,⟨(R u96 Z1241 96),Z4892,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2143,Z5575,Z2143,Z2143⟩,⟨(R (R Z3025 u51 51) u57 57),Z6397,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4210,(R (R Z7295 u13 13) u77 77),Z519⟩,⟨Z1473,Z5043,Z1473,Z1473⟩,⟨(R u112 Z2269 112),Z5768,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3251,(R Z6658 u116 116),Z3251,Z3251⟩⟩,⟨⟨Z775,Z4486,(R (R Z7427 u13 13) u77 77),Z775⟩,⟨(R u32 Z1642 32),Z5225,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R Z5977 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3460,Z6797,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,Z6852,(R u65 Z25 65)⟩,⟨(R u50 Z903 50),Z4574,(R (R (R Z7475 u13 13) u77 77) u116 116),(R u50 Z903 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5275,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2478 112),Z6046,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3724,Z7018,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1142,Z4775,(R Z7728 u89 89),Z1142⟩,⟨Z2022,Z5429,Z2022,Z2022⟩,⟨Z2828,(R Z6252 u89 89),Z2828,Z2828⟩⟩,⟨⟨Z377,Z4026,(R Z7159 u116 116),Z377⟩,⟨(R u122 Z1352 122),Z4921,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2199,Z5671,Z2199,Z2199⟩,⟨(R Z3074 u58 58),(R Z6450 u89 89),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z560,Z4290,(R Z7328 u83 83),Z560⟩,⟨(R u32 Z1532 32),Z5082,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2342 u101 101),Z5825,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3317,Z6730,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z6894,(R u1 Z92 1)⟩,⟨Z993,Z4650,(R Z7520 u89 89),Z993⟩,⟨(R Z1814 u97 97),Z5312,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R Z6109 u13 13) u77 77),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z276,Z3827,Z7061,Z276⟩,⟨Z1177,Z4818,Z1177,Z1177⟩,⟨(R u48 Z2048 48),Z5525,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2869 118),(R (R (R Z6306 u13 13) u77 77) u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4090,(R (R (R Z7191 u13 13) u77 77) u89 89),(R u65 Z441 65)⟩,⟨(R (R Z1408 u83 83) u89 89),Z4942,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2225,Z5702,Z2225,Z2225⟩,⟨Z3134,(R Z6500 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z616,Z4358,(R Z7364 u116 116),Z616⟩,⟨(R u32 Z1574 32),Z5146,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),Z5855,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,Z6757,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z153,Z3651,Z6920,Z153⟩,⟨Z1042,Z4726,(R Z7598 u83 83),Z1042⟩,⟨(R Z1869 u116 116),Z5359,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6145 u116 116),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z308,Z3863,(R Z7084 u89 89),Z308⟩,⟨(R u32 Z1210 32),Z4860,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5559,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u122 (R Z2993 u114 114) 122),(R (R Z6345 u13 13) u77 77),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z495,Z4154,Z7236,Z495⟩,⟨(R u96 Z1440 96),Z5000,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2241,Z5741,Z2241,Z2241⟩,⟨(R u122 (R u118 Z3189 118) 122),Z6588,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R Z745 u13 13),Z4434,(R (R Z7409 u13 13) u77 77),(R Z745 u13 13)⟩,⟨(R u96 Z1606 96),Z5194,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),(R Z5903 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3432,(R (R (R Z6780 u13 13) u77 77) u83 83),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z176,Z3683,(R Z6970 u83 83),Z176⟩,⟨Z1096,Z4748,Z7672,Z1096⟩,⟨(R u118 Z1970 118),Z5395,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6198,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z346,Z3883,Z7116,Z346⟩,⟨(R u96 Z1247 96),Z4902,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2162 u34 34) u58 58),Z5579,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3032,(R Z6404 u83 83),Z3032,Z3032⟩⟩,⟨⟨(R Z536 u9 9),Z4226,(R (R (R Z7301 u13 13) u77 77) u116 116),(R Z536 u9 9)⟩,⟨Z1488,Z5056,Z1488,Z1488⟩,⟨(R u112 Z2279 112),Z5778,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3255,(R Z6668 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4502,(R (R Z7433 u13 13) u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5229,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2459 48),Z5984,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3465,Z6804,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3533,(R Z6870 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z932 u66 66) u114 114),Z4590,(R (R Z7485 u13 13) u77 77),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5288,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6058 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7037,(R u65 Z232 65)⟩,⟨Z1152,Z4779,Z7781,Z1152⟩,⟨(R Z2026 u101 101),Z5470,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2833,Z6280,Z2833,Z2833⟩⟩,⟨⟨Z383,Z4042,Z7169,Z383⟩,⟨Z1362,Z4926,Z1362,Z1362⟩,⟨Z2203,Z5685,Z2203,Z2203⟩,⟨(R u122 Z3081 122),Z6460,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z564,Z4306,Z7334,Z564⟩,⟨(R u96 Z1546 96),Z5101,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5830,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3322,Z6734,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R (R Z6902 u13 13) u77 77),(R u1 Z102 1)⟩,⟨Z1008,Z4678,(R Z7555 u116 116),Z1008⟩,⟨Z1826,Z5332,Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6113,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,Z3831,(R (R Z7068 u13 13) u77 77),Z283⟩,⟨Z1190,Z4839,Z1190,Z1190⟩,⟨(R u112 Z2064 112),Z5530,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2891 u116 116),(R (R Z6315 u13 13) u77 77),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z470,Z4106,(R (R Z7198 u13 13) u77 77),Z470⟩,⟨(R (R Z1412 u83 83) u89 89),Z4951,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2229,Z5707,Z2229,Z2229⟩,⟨Z3146,(R (R Z6512 u89 89) u116 116),Z3146,Z3146⟩⟩,⟨⟨(R Z695 u13 13),Z4378,(R Z7384 u116 116),(R Z695 u13 13)⟩,⟨(R u32 Z1578 32),Z5164,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),Z5859,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,Z6763,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z158,Z3658,(R (R (R Z6933 u13 13) u77 77) u83 83),Z158⟩,⟨(R (R Z1067 u17 17) u53 53),Z4735,(R (R Z7619 u83 83) u116 116),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z5368,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R u113 Z2720 113),Z6154,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z321,Z3869,Z7094,Z321⟩,⟨(R u32 Z1218 32),Z4868,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,Z5563,Z2121,Z2121⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6349 u83 83),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z504,Z4178,(R (R Z7242 u89 89) u116 116),Z504⟩,⟨(R u96 Z1450 96),Z5011,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z5745,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z6632 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z749,Z4450,(R (R (R Z7414 u13 13) u77 77) u83 83),Z749⟩,⟨(R u32 Z1629 32),Z5200,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),Z5958,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R (R Z6786 u13 13) u77 77),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3703,(R Z6976 u116 116),Z186⟩,⟨(R Z1117 u54 54),Z4757,Z7684,(R Z1117 u54 54)⟩,⟨(R u37 Z1988 37),Z5404,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2796,(R Z6210 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z350,Z3974,(R (R Z7122 u89 89) u116 116),Z350⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4906,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z5585,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨Z3042,(R Z6422 u83 83),Z3042,Z3042⟩⟩,⟨⟨Z543,Z4242,(R Z7307 u83 83),Z543⟩,⟨(R Z1514 u89 89),Z5061,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2286 112),Z5782,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3260,Z6696,Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4518,(R (R (R Z7440 u13 13) u77 77) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5239,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),(R Z6008 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3501,(R Z6809 u83 83),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3557,Z6883,(R u1 Z38 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4610,(R (R Z7495 u83 83) u116 116),(R (R Z958 u17 17) u51 51)⟩,⟨Z1796,Z5292,Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R Z6078 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z260,Z3764,(R Z7047 u116 116),Z260⟩,⟨Z1160,Z4789,Z7792,Z1160⟩,⟨Z2030,Z5486,Z2030,Z2030⟩,⟨Z2837,(R (R Z6293 u13 13) u77 77),Z2837,Z2837⟩⟩,⟨⟨Z391,Z4058,(R Z7175 u83 83),Z391⟩,⟨Z1374,Z4930,Z1374,Z1374⟩,⟨Z2209,Z5692,Z2209,Z2209⟩,⟨Z3105,(R Z6471 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z590,Z4326,Z7342,Z590⟩,⟨(R u96 Z1556 96),Z5113,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z5834,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R Z6742 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z6906 u89 89),(R u65 Z116 65)⟩,⟨Z1027,Z4694,(R Z7571 u83 83),Z1027⟩,⟨Z1843,Z5336,Z1843,Z1843⟩,⟨(R u50 Z2641 50),(R Z6118 u83 83),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z293,Z3855,(R (R Z7073 u13 13) u77 77),Z293⟩,⟨(R Z1197 u83 83),Z4848,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u112 Z2071 112),Z5539,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2930 113),(R (R (R Z6325 u13 13) u77 77) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,Z4122,(R Z7204 u89 89),Z475⟩,⟨(R u32 Z1419 32),Z4973,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2233,Z5720,Z2233,Z2233⟩,⟨Z3155,(R Z6526 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z716,Z4398,Z7394,Z716⟩,⟨(R u32 Z1582 32),Z5170,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,Z5865,Z2401,Z2401⟩,⟨Z3393,Z6767,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z162,Z3665,(R (R Z6939 u13 13) u77 77),Z162⟩,⟨Z1076,Z4739,(R Z7639 u89 89),Z1076⟩,⟨(R u37 Z1933 37),Z5378,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨(R u118 Z2768 118),(R (R Z6173 u13 13) u77 77),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z329,Z3875,(R Z7100 u83 83),Z329⟩,⟨(R u96 Z1232 96),Z4880,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2134 u97 97),Z5570,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3009,Z6368,Z3009,Z3009⟩⟩,⟨⟨(R Z510 u66 66),Z4194,(R Z7282 u116 116),(R Z510 u66 66)⟩,⟨(R u96 Z1457 96),Z5034,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z5750,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3236,Z6648,Z3236,Z3236⟩⟩,⟨⟨(R Z771 u77 77),Z4470,(R (R (R Z7421 u13 13) u77 77) u83 83),(R Z771 u77 77)⟩,⟨(R u32 Z1636 32),Z5211,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),(R (R Z5970 u13 13) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3454,(R (R Z6792 u13 13) u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3708,(R Z6983 u89 89),(R Z190 u66 66)⟩,⟨(R u118 Z1125 118),Z4767,(R Z7701 u89 89),(R u118 Z1125 118)⟩,⟨(R u37 Z1993 37),Z5409,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6232,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z354,Z3994,Z7138,Z354⟩,⟨Z1310,Z4911,Z1310,Z1310⟩,⟨(R u98 Z2177 98),Z5652,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3046,(R (R Z6428 u83 83) u116 116),Z3046,Z3046⟩⟩,⟨⟨Z547,Z4258,Z7313,Z547⟩,⟨(R (R Z1518 u77 77) u89 89),Z5065,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u37 Z2300 37),Z5787,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6715,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z4534,(R (R (R Z7455 u13 13) u77 77) u116 116),Z883⟩,⟨(R u96 Z1654 96),Z5254,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2469 48),Z6030,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3510,(R Z6816 u83 83),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R (R Z6833 u89 89) u116 116),(R u1 Z8 1)⟩,⟨(R u50 Z899 50),Z4558,(R (R Z7470 u13 13) u77 77),(R u50 Z899 50)⟩,⟨(R u98 Z1749 98),Z5266,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2475 112),Z6040,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R Z6991 u89 89),(R u1 Z200 1)⟩,⟨(R u118 Z1134 118),Z4772,(R (R Z7719 u89 89) u116 116),(R u118 Z1134 118)⟩,⟨Z2013,Z5416,Z2013,Z2013⟩,⟨Z2821,(R Z6244 u83 83),Z2821,Z2821⟩⟩,⟨⟨Z372,Z4014,Z7154,Z372⟩,⟨Z1347,Z4917,Z1347,Z1347⟩,⟨Z2189,Z5668,Z2189,Z2189⟩,⟨Z3051,(R Z6444 u83 83),Z3051,Z3051⟩⟩,⟨⟨Z557,Z4278,(R Z7323 u83 83),Z557⟩,⟨(R u32 Z1523 32),Z5071,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2312 37),Z5816,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6724,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z6889,(R u1 Z89 1)⟩,⟨Z990,Z4638,(R Z7513 u89 89),Z990⟩,⟨Z1808,Z5302,Z1808,Z1808⟩,⟨(R u113 Z2517 113),Z6102,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3824,Z7056,Z267⟩,⟨Z1167,Z4812,Z7828,Z1167⟩,⟨(R u48 Z2044 48),Z5521,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2864 u54 54),(R (R Z6301 u13 13) u77 77),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z404,Z4078,(R (R Z7188 u13 13) u77 77),Z404⟩,⟨Z1396,Z4935,Z1396,Z1396⟩,⟨Z2218,Z5698,Z2218,Z2218⟩,⟨(R (R Z3126 u53 53) u57 57),Z6488,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z612,Z4346,(R Z7351 u89 89),Z612⟩,⟨(R u96 Z1561 96),Z5137,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z5842,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,Z6750,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z6915,Z141⟩,⟨(R (R Z1039 u83 83) u116 116),Z4714,(R (R Z7584 u83 83) u89 89),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1853,Z5355,Z1853,Z1853⟩,⟨Z2646,Z6134,Z2646,Z2646⟩⟩,⟨⟨(R Z299 u66 66),Z3860,(R (R Z7081 u13 13) u77 77),(R Z299 u66 66)⟩,⟨(R u32 Z1203 32),Z4855,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2083,Z5548,Z2083,Z2083⟩,⟨(R u122 Z2985 122),(R (R Z6336 u13 13) u77 77),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z488,Z4142,(R Z7225 u83 83),Z488⟩,⟨(R u32 Z1430 32),Z4996,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,Z5730,Z2238,Z2238⟩,⟨(R Z3181 u58 58),(R Z6580 u116 116),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z723,Z4418,(R (R Z7404 u13 13) u77 77),Z723⟩,⟨(R u96 Z1603 96),Z5182,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),Z5871,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3418,Z6775,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z173,Z3677,(R Z6959 u83 83),Z173⟩,⟨Z1093,Z4745,(R Z7667 u116 116),Z1093⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5391,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6186,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z340,Z3880,(R Z7107 u89 89),Z340⟩,⟨(R u96 Z1242 96),Z4893,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2159 u58 58),Z5576,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3029,Z6398,Z3029,Z3029⟩⟩,⟨⟨Z522,Z4214,(R (R (R Z7296 u13 13) u77 77) u89 89),Z522⟩,⟨Z1477,Z5045,Z1477,Z1477⟩,⟨(R u112 Z2273 112),Z5774,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3252,(R Z6660 u116 116),Z3252,Z3252⟩⟩,⟨⟨Z777,Z4490,(R (R (R Z7428 u13 13) u77 77) u116 116),Z777⟩,⟨(R u96 Z1643 96),Z5226,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),(R Z5978 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3462,Z6799,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,Z6855,(R u65 Z26 65)⟩,⟨(R Z904 u17 17),Z4578,(R (R (R Z7477 u13 13) u77 77) u116 116),(R Z904 u17 17)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5277,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),(R Z6050 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3756,Z7020,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1148,Z4776,(R Z7729 u89 89),Z1148⟩,⟨Z2023,Z5452,Z2023,Z2023⟩,⟨Z2829,Z6258,Z2829,Z2829⟩⟩,⟨⟨Z378,Z4030,(R Z7161 u116 116),Z378⟩,⟨(R u122 Z1353 122),Z4922,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2200,Z5680,Z2200,Z2200⟩,⟨(R Z3075 u58 58),(R Z6451 u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z561,Z4294,(R Z7330 u83 83),Z561⟩,⟨(R u32 Z1533 32),Z5087,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z5826,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3319,Z6731,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R Z6895 u116 116),(R u1 Z99 1)⟩,⟨Z999,Z4662,(R Z7521 u89 89),Z999⟩,⟨(R Z1815 u97 97),Z5317,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),(R (R Z6110 u13 13) u77 77),(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58)⟩⟩,⟨⟨Z277,Z3828,(R Z7062 u116 116),Z277⟩,⟨Z1178,Z4819,Z1178,Z1178⟩,⟨(R u48 Z2050 48),Z5526,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2870 118),(R (R (R Z6308 u13 13) u77 77) u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4094,(R (R Z7193 u13 13) u77 77),(R u65 Z447 65)⟩,⟨(R Z1409 u89 89),Z4944,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2226,Z5703,Z2226,Z2226⟩,⟨Z3135,(R Z6506 u89 89),Z3135,Z3135⟩⟩,⟨⟨Z617,Z4366,Z7368,Z617⟩,⟨(R u32 Z1575 32),Z5147,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z5856,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,(R Z6758 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z154,Z3653,(R Z6921 u89 89),Z154⟩,⟨Z1044,Z4730,(R Z7603 u83 83),Z1044⟩,⟨(R u37 Z1873 37),Z5360,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6146 u116 116),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z309,Z3864,(R Z7089 u116 116),Z309⟩,⟨(R u32 Z1212 32),Z4862,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5560,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u122 (R Z2994 u114 114) 122),(R (R Z6346 u13 13) u77 77),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z497,Z4158,Z7237,Z497⟩,⟨(R u96 Z1444 96),Z5001,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z5742,Z2242,Z2242⟩,⟨(R u122 Z3191 122),Z6596,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R Z746 u13 13),Z4438,(R (R Z7410 u13 13) u77 77),(R Z746 u13 13)⟩,⟨(R u96 Z1607 96),Z5196,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),Z5907,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,(R (R Z6781 u13 13) u77 77),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z177,Z3684,(R Z6971 u89 89),Z177⟩,⟨Z1100,Z4749,(R Z7676 u116 116),Z1100⟩,⟨Z1977,Z5396,Z1977,Z1977⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6200,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z347,Z3884,Z7117,Z347⟩,⟨Z1255,Z4903,Z1255,Z1255⟩,⟨(R u98 Z2164 98),Z5580,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3033,(R (R Z6408 u83 83) u89 89),Z3033,Z3033⟩⟩,⟨⟨(R Z538 u9 9),Z4230,(R (R Z7303 u13 13) u77 77),(R Z538 u9 9)⟩,⟨(R Z1490 u13 13),Z5057,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2280 112),Z5779,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3256,(R Z6669 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4506,(R (R (R Z7435 u13 13) u77 77) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5233,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2460 48),Z6002,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3467,Z6805,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3540,(R Z6872 u116 116),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z933 u66 66) u114 114),Z4598,(R (R Z7488 u13 13) u77 77),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5289,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6066,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3761,Z7039,(R (R Z244 u77 77) u101 101)⟩,⟨Z1154,Z4780,(R Z7783 u116 116),Z1154⟩,⟨(R Z2027 u101 101),Z5481,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2834,Z6285,Z2834,Z2834⟩⟩,⟨⟨Z385,Z4046,Z7172,Z385⟩,⟨Z1368,Z4927,Z1368,Z1368⟩,⟨Z2204,Z5686,Z2204,Z2204⟩,⟨(R u122 Z3082 122),Z6466,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z565,Z4310,Z7336,Z565⟩,⟨(R u96 Z1547 96),Z5107,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5831,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3323,(R Z6735 u83 83),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z6903,(R u1 Z103 1)⟩,⟨Z1010,Z4682,(R Z7556 u116 116),Z1010⟩,⟨Z1827,Z5333,Z1827,Z1827⟩,⟨(R (R Z2626 u83 83) u116 116),Z6114,(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩⟩,⟨⟨Z287,Z3832,(R (R (R Z7069 u13 13) u77 77) u83 83),Z287⟩,⟨Z1194,Z4842,Z1194,Z1194⟩,⟨(R u112 Z2065 112),Z5534,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R Z6316 u13 13) u77 77),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z471,Z4110,(R (R Z7200 u13 13) u77 77),Z471⟩,⟨Z1413,Z4960,Z1413,Z1413⟩,⟨Z2230,Z5712,Z2230,Z2230⟩,⟨Z3147,(R Z6518 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z697,Z4386,(R Z7386 u116 116),Z697⟩,⟨(R u32 Z1579 32),Z5165,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),Z5862,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,(R (R Z6764 u13 13) u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3660,(R (R Z6934 u13 13) u77 77),Z159⟩,⟨(R (R Z1068 u17 17) u53 53),Z4736,(R (R Z7621 u83 83) u116 116),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z5371,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨(R u113 Z2725 113),Z6156,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z322,Z3872,(R Z7095 u83 83),Z322⟩,⟨(R u32 Z1219 32),Z4875,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u97 97),Z5564,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2999,(R Z6350 u83 83),Z2999,Z2999⟩⟩,⟨⟨(R Z506 u66 66),Z4182,(R Z7247 u89 89),(R Z506 u66 66)⟩,⟨(R u96 Z1451 96),Z5015,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z5746,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3222,Z6638,Z3222,Z3222⟩⟩,⟨⟨Z767,Z4454,(R (R (R Z7416 u13 13) u77 77) u83 83),Z767⟩,⟨(R u32 Z1630 32),Z5201,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2430 112),Z5960,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,(R (R (R Z6787 u13 13) u77 77) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3704,Z6978,Z187⟩,⟨(R Z1119 u54 54),Z4760,Z7687,(R Z1119 u54 54)⟩,⟨(R u37 Z1989 37),Z5406,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2797,(R Z6212 u116 116),Z2797,Z2797⟩⟩,⟨⟨Z351,Z3982,(R Z7124 u89 89),Z351⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4907,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2171 98),Z5586,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3043,(R Z6424 u83 83),Z3043,Z3043⟩⟩,⟨⟨Z544,Z4246,Z7308,Z544⟩,⟨(R (R Z1515 u77 77) u89 89),Z5062,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2287 112),Z5784,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3261,Z6700,Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4522,(R (R (R Z7442 u13 13) u77 77) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5250,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2464 48),Z6014,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3503,(R Z6811 u83 83),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3559,Z6884,(R u1 Z40 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4614,(R Z7497 u83 83),(R (R Z959 u17 17) u51 51)⟩,⟨Z1797,Z5294,Z1797,Z1797⟩,⟨(R u113 Z2511 113),(R Z6080 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,Z3778,Z7051,Z261⟩,⟨Z1161,Z4791,Z7793,Z1161⟩,⟨(R u48 Z2032 48),Z5488,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2838,(R (R Z6294 u13 13) u77 77),Z2838,Z2838⟩⟩,⟨⟨Z392,Z4062,Z7176,Z392⟩,⟨Z1375,Z4931,Z1375,Z1375⟩,⟨Z2211,Z5694,Z2211,Z2211⟩,⟨Z3108,(R Z6472 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z591,Z4330,(R Z7344 u89 89),Z591⟩,⟨(R u96 Z1557 96),Z5114,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z5836,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,Z6744,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z6908,(R u65 Z118 65)⟩,⟨Z1029,Z4698,(R (R Z7572 u83 83) u116 116),Z1029⟩,⟨(R Z1844 u34 34),Z5337,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 Z2642 50),(R Z6120 u83 83),(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨(R Z294 u66 66),Z3856,(R (R Z7075 u13 13) u77 77),(R Z294 u66 66)⟩,⟨Z1198,Z4850,Z1198,Z1198⟩,⟨(R u112 Z2073 112),Z5541,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z6326 u13 13) u77 77) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4126,Z7208,Z478⟩,⟨(R u32 Z1420 32),Z4975,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2234,Z5724,Z2234,Z2234⟩,⟨Z3156,(R Z6528 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R Z718 u77 77),Z4402,(R (R (R Z7398 u13 13) u77 77) u83 83),(R Z718 u77 77)⟩,⟨(R u96 Z1599 96),Z5171,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z5866,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R Z6768 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z163,Z3666,(R (R (R Z6940 u13 13) u77 77) u116 116),Z163⟩,⟨Z1078,Z4740,(R Z7641 u89 89),Z1078⟩,⟨(R (R Z1950 u34 34) u54 54),Z5379,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 Z2774 118),(R (R Z6174 u13 13) u77 77),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z330,Z3876,(R (R Z7101 u83 83) u116 116),Z330⟩,⟨(R u96 Z1235 96),Z4881,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2135 u97 97),Z5571,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3018,Z6376,Z3018,Z3018⟩⟩,⟨⟨(R Z511 u66 66),Z4198,Z7292,(R Z511 u66 66)⟩,⟨(R u96 Z1458 96),Z5035,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z5751,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3248,Z6649,Z3248,Z3248⟩⟩,⟨⟨(R Z772 u77 77),Z4474,(R (R (R Z7422 u13 13) u77 77) u83 83),(R Z772 u77 77)⟩,⟨(R u32 Z1637 32),Z5220,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2434 112),(R (R Z5972 u13 13) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3455,(R Z6793 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3710,(R Z6985 u89 89),(R Z191 u66 66)⟩,⟨Z1127,Z4768,(R Z7703 u89 89),Z1127⟩,⟨Z1996,Z5410,Z1996,Z1996⟩,⟨Z2816,(R (R Z6234 u13 13) u77 77),Z2816,Z2816⟩⟩,⟨⟨Z356,Z3998,(R Z7139 u116 116),Z356⟩,⟨Z1312,Z4912,Z1312,Z1312⟩,⟨(R u122 Z2178 122),Z5658,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3047,(R Z6433 u83 83),Z3047,Z3047⟩⟩,⟨⟨Z548,Z4262,(R Z7314 u116 116),Z548⟩,⟨Z1519,Z5066,Z1519,Z1519⟩,⟨Z2301,Z5788,Z2301,Z2301⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6716 u13 13) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z894,Z4538,(R (R Z7457 u13 13) u77 77),Z894⟩,⟨(R u96 Z1655 96),Z5255,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z6034,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,(R Z6817 u83 83),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3522,Z6849,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u50 Z901 50),Z4566,(R (R Z7472 u13 13) u77 77),(R u50 Z901 50)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5267,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),(R (R Z6042 u13 13) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3719,(R Z7003 u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u118 Z1139 118),Z4773,(R (R Z7721 u89 89) u116 116),(R u118 Z1139 118)⟩,⟨Z2020,Z5417,Z2020,Z2020⟩,⟨Z2822,Z6246,Z2822,Z2822⟩⟩,⟨⟨Z374,Z4018,Z7156,Z374⟩,⟨(R u122 Z1348 122),Z4918,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2191,Z5669,Z2191,Z2191⟩,⟨Z3052,(R Z6445 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z558,Z4282,(R Z7325 u83 83),Z558⟩,⟨(R u32 Z1530 32),Z5072,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,Z5817,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6727,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R Z6890 u89 89),(R u1 Z90 1)⟩,⟨Z991,Z4642,(R (R Z7516 u89 89) u116 116),Z991⟩,⟨(R Z1812 u97 97),Z5308,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2519 113),Z6106,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z3825,(R Z7057 u89 89),Z270⟩,⟨Z1172,Z4816,(R Z7839 u116 116),Z1172⟩,⟨(R u48 Z2045 48),Z5522,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,(R (R Z6302 u13 13) u77 77),Z2865,Z2865⟩⟩,⟨⟨Z405,Z4082,(R (R (R Z7189 u13 13) u77 77) u83 83),Z405⟩,⟨Z1405,Z4936,Z1405,Z1405⟩,⟨Z2223,Z5700,Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),Z6492,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z613,Z4350,(R Z7352 u89 89),Z613⟩,⟨Z1572,Z5139,Z1572,Z1572⟩,⟨(R u48 Z2363 48),Z5849,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z6751 u83 83),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z147,Z3647,Z6916,Z147⟩,⟨(R (R Z1040 u83 83) u116 116),Z4718,(R (R Z7586 u83 83) u89 89),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u98 Z1857 98),Z5356,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2647,Z6136,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3861,(R Z7082 u83 83),Z300⟩,⟨(R u32 Z1206 32),Z4857,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2084,Z5550,Z2084,Z2084⟩,⟨(R u122 Z2988 122),(R (R Z6342 u13 13) u77 77),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z489,Z4146,(R Z7226 u83 83),Z489⟩,⟨(R u32 Z1431 32),Z4998,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2239,Z5731,Z2239,Z2239⟩,⟨(R Z3182 u54 54),Z6585,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z724,Z4422,(R (R (R Z7405 u13 13) u77 77) u116 116),Z724⟩,⟨(R u96 Z1604 96),Z5189,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),Z5872,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,Z6777,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z174,Z3680,(R (R Z6960 u83 83) u89 89),Z174⟩,⟨Z1094,Z4746,Z7669,Z1094⟩,⟨(R u98 Z1968 98),Z5393,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6188,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z342,Z3881,Z7111,Z342⟩,⟨(R u96 Z1244 96),Z4897,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2160 u34 34) u58 58),Z5577,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨Z3030,Z6400,Z3030,Z3030⟩⟩,⟨⟨Z529,Z4218,(R (R Z7298 u13 13) u77 77),Z529⟩,⟨Z1479,Z5046,Z1479,Z1479⟩,⟨(R u112 Z2274 112),Z5775,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3253,(R Z6665 u116 116),Z3253,Z3253⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4494,(R (R Z7430 u13 13) u77 77),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5227,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R Z5980 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3463,(R Z6800 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3530,Z6865,(R u65 Z28 65)⟩,⟨Z920,Z4582,(R (R (R Z7478 u13 13) u77 77) u116 116),Z920⟩,⟨Z1765,Z5285,Z1765,Z1765⟩,⟨(R u112 Z2480 112),Z6054,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R Z7026 u116 116),(R u65 Z221 65)⟩,⟨Z1149,Z4777,(R Z7732 u89 89),Z1149⟩,⟨(R Z2024 u101 101),Z5459,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2831,(R Z6270 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z379,Z4034,(R Z7162 u116 116),Z379⟩,⟨(R Z1354 u89 89),Z4923,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2201,Z5681,Z2201,Z2201⟩,⟨Z3077,(R Z6452 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z562,Z4298,(R Z7331 u83 83),Z562⟩,⟨(R u32 Z1534 32),Z5091,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),Z5827,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3320,Z6732,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z6899,(R u1 Z100 1)⟩,⟨Z1001,Z4670,(R Z7533 u116 116),Z1001⟩,⟨(R Z1817 u97 97),Z5328,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2612 113),(R (R Z6111 u13 13) u77 77),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3829,Z7064,Z281⟩,⟨Z1184,Z4820,Z1184,Z1184⟩,⟨(R u112 Z2058 112),Z5528,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2876,(R (R Z6313 u13 13) u77 77),Z2876,Z2876⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4098,(R (R Z7195 u13 13) u77 77),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R Z1410 u83 83) u89 89),Z4946,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2227,Z5704,Z2227,Z2227⟩,⟨Z3141,(R Z6508 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z693 u13 13),Z4370,(R Z7377 u116 116),(R Z693 u13 13)⟩,⟨(R u32 Z1576 32),Z5151,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),Z5857,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z6760,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z155,Z3654,Z6930,Z155⟩,⟨(R (R Z1064 u17 17) u53 53),Z4733,(R Z7614 u83 83),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5361,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6148 u116 116),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z310,Z3866,Z7091,Z310⟩,⟨(R u32 Z1215 32),Z4864,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,Z5561,Z2110,Z2110⟩,⟨(R u122 (R Z2996 u114 114) 122),(R (R Z6347 u13 13) u77 77),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z498,Z4162,(R Z7239 u89 89),Z498⟩,⟨(R u96 Z1445 96),Z5004,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z5743,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 (R u118 Z3201 118) 122),Z6600,(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨(R Z747 u13 13),Z4442,(R (R (R Z7411 u13 13) u77 77) u83 83),(R Z747 u13 13)⟩,⟨(R u96 Z1608 96),Z5197,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),Z5954,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R (R (R Z6782 u13 13) u77 77) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3699,Z6973,Z184⟩,⟨Z1101,Z4751,(R Z7677 u116 116),Z1101⟩,⟨(R u37 Z1978 37),Z5397,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2787,Z6206,Z2787,Z2787⟩⟩,⟨⟨Z348,Z3885,(R Z7119 u89 89),Z348⟩,⟨(R (R Z1276 u17 17) u57 57),Z4904,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u122 Z2165 122),Z5581,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3034,(R Z6414 u83 83),Z3034,Z3034⟩⟩,⟨⟨Z541,Z4234,(R (R Z7305 u13 13) u77 77),Z541⟩,⟨Z1507,Z5058,Z1507,Z1507⟩,⟨(R u112 Z2281 112),Z5780,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3258,(R Z6672 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4510,(R (R (R Z7437 u13 13) u77 77) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5234,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R Z6005 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,(R Z6806 u83 83),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3543,(R Z6873 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z934 u66 66) u114 114),Z4602,(R Z7489 u83 83),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5290,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6074,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z247,Z3762,Z7041,Z247⟩,⟨Z1155,Z4782,(R Z7785 u116 116),Z1155⟩,⟨Z2028,Z5482,Z2028,Z2028⟩,⟨Z2835,Z6286,Z2835,Z2835⟩⟩,⟨⟨Z386,Z4050,(R (R Z7173 u13 13) u77 77),Z386⟩,⟨Z1371,Z4928,Z1371,Z1371⟩,⟨Z2205,Z5687,Z2205,Z2205⟩,⟨(R u122 Z3094 122),Z6468,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z567,Z4314,Z7339,Z567⟩,⟨(R u96 Z1548 96),Z5108,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z5832,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,Z6736,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z6904 u83 83),(R u1 Z104 1)⟩,⟨Z1014,Z4686,(R (R Z7567 u83 83) u89 89),Z1014⟩,⟨Z1828,Z5334,Z1828,Z1828⟩,⟨(R u50 Z2639 50),Z6115,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z288,Z3852,(R (R Z7070 u13 13) u77 77),Z288⟩,⟨(R Z1195 u83 83),Z4843,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u112 Z2067 112),Z5537,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z6322 u13 13) u77 77),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z472,Z4114,(R (R Z7201 u13 13) u77 77),Z472⟩,⟨(R u32 Z1414 32),Z4971,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2231,Z5715,Z2231,Z2231⟩,⟨Z3152,(R Z6520 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z714,Z4390,(R Z7387 u116 116),Z714⟩,⟨(R u32 Z1580 32),Z5166,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),Z5863,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,Z6765,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3661,(R (R (R Z6935 u13 13) u77 77) u89 89),Z160⟩,⟨Z1070,Z4737,(R Z7634 u89 89),Z1070⟩,⟨Z1924,Z5372,Z1924,Z1924⟩,⟨(R u118 Z2763 118),Z6164,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z323,Z3873,(R (R Z7096 u83 83) u89 89),Z323⟩,⟨(R u32 Z1221 32),Z4876,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2131 u97 97),Z5565,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3005,Z6356,Z3005,Z3005⟩⟩,⟨⟨(R Z507 u66 66),Z4186,Z7276,(R Z507 u66 66)⟩,⟨(R u96 Z1452 96),Z5030,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z5748,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,Z6640,Z3234,Z3234⟩⟩,⟨⟨Z768,Z4462,(R (R (R (R Z7417 u13 13) u77 77) u83 83) u116 116),Z768⟩,⟨(R u32 Z1633 32),Z5202,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2431 112),Z5962,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,(R (R Z6789 u13 13) u77 77),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3706,Z6980,(R Z188 u66 66)⟩,⟨(R Z1121 u54 54),Z4761,(R Z7698 u89 89),(R Z1121 u54 54)⟩,⟨(R u37 Z1990 37),Z5407,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2807,Z6218,Z2807,Z2807⟩⟩,⟨⟨Z352,Z3986,(R Z7126 u89 89),Z352⟩,⟨Z1307,Z4909,Z1307,Z1307⟩,⟨(R u122 Z2172 122),Z5597,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3044,(R (R Z6425 u83 83) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z545,Z4250,(R Z7309 u89 89),Z545⟩,⟨(R Z1516 u77 77),Z5063,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2292,Z5785,Z2292,Z2292⟩,⟨Z3262,Z6712,Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4526,(R (R (R Z7443 u13 13) u77 77) u89 89),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1652 96),Z5251,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),Z6024,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3505,(R (R Z6812 u83 83) u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3560,Z6885,(R u1 Z41 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4626,(R Z7499 u83 83),(R (R Z960 u17 17) u51 51)⟩,⟨Z1798,Z5296,Z1798,Z1798⟩,⟨(R u113 Z2512 113),Z6085,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,Z3820,(R (R Z7053 u13 13) u77 77),Z262⟩,⟨Z1163,Z4793,(R Z7819 u116 116),Z1163⟩,⟨(R u48 Z2035 48),Z5497,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2839,(R (R Z6296 u13 13) u77 77),Z2839,Z2839⟩⟩,⟨⟨Z398,Z4066,Z7179,Z398⟩,⟨Z1376,Z4932,Z1376,Z1376⟩,⟨Z2212,Z5695,Z2212,Z2212⟩,⟨Z3109,Z6478,Z3109,Z3109⟩⟩,⟨⟨Z593,Z4334,(R Z7346 u89 89),Z593⟩,⟨(R u96 Z1558 96),Z5131,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z5837,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,Z6746,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z6910,(R u65 Z125 65)⟩,⟨(R Z1036 u83 83),Z4702,(R Z7577 u83 83),(R Z1036 u83 83)⟩,⟨(R u98 Z1845 98),Z5338,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 Z2643 50),Z6122,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨(R Z295 u66 66),Z3857,(R (R (R Z7076 u13 13) u77 77) u116 116),(R Z295 u66 66)⟩,⟨(R Z1199 u83 83),Z4851,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u112 Z2074 112),Z5543,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),(R (R (R Z6327 u13 13) u77 77) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z479,Z4130,(R Z7209 u116 116),Z479⟩,⟨(R u32 Z1424 32),Z4992,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2235,Z5727,Z2235,Z2235⟩,⟨Z3157,(R Z6532 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R Z719 u77 77),Z4406,(R (R Z7399 u13 13) u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1600 96),Z5172,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z5867,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z6770,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z164,Z3668,(R (R Z6942 u13 13) u77 77),Z164⟩,⟨Z1082,Z4742,(R Z7642 u89 89),Z1082⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5381,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 Z2775 118),(R (R Z6175 u13 13) u77 77),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z334,Z3877,(R Z7103 u83 83),Z334⟩,⟨(R u96 Z1236 96),Z4882,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z5573,Z2136,Z2136⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6378 u116 116),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4202,(R (R Z7293 u13 13) u77 77),Z512⟩,⟨Z1466,Z5036,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z5764,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,Z6652,Z3249,Z3249⟩⟩,⟨⟨(R Z773 u77 77),Z4478,(R (R (R Z7423 u13 13) u77 77) u89 89),(R Z773 u77 77)⟩,⟨(R u32 Z1638 32),Z5222,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2435 112),Z5973,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3456,Z6794,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3713,(R (R Z6986 u89 89) u116 116),(R Z193 u66 66)⟩,⟨(R u118 Z1128 118),Z4769,(R (R Z7712 u89 89) u116 116),(R u118 Z1128 118)⟩,⟨Z2002,Z5411,Z2002,Z2002⟩,⟨Z2818,(R (R Z6236 u13 13) u77 77),Z2818,Z2818⟩⟩,⟨⟨Z357,Z4002,Z7141,Z357⟩,⟨Z1313,Z4913,Z1313,Z1313⟩,⟨(R u122 (R u98 Z2179 98) 122),Z5661,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,⟨Z3048,(R Z6434 u83 83),Z3048,Z3048⟩⟩,⟨⟨Z550,Z4266,Z7316,Z550⟩,⟨(R u32 Z1520 32),Z5067,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u37 Z2303 37),Z5791,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6718 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u50 Z896 50),Z4542,(R (R Z7459 u13 13) u77 77),(R u50 Z896 50)⟩,⟨(R u96 Z1656 96),Z5257,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z6035,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3514,(R Z6823 u116 116),Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36028 ok36028)
