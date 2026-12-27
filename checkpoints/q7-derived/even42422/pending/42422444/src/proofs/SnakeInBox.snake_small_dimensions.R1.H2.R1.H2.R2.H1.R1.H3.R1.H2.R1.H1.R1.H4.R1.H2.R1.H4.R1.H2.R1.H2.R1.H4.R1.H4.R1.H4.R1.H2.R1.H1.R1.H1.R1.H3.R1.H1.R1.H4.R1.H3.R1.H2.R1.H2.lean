import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s18759 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 945853789087875122) (lf 1204357) (lf 1204357)) (node (lf 3825639449) (lf 909824986230325298) (lf 3825639449) (lf 3825639449)) (lf 132506789388489) (lf 3473789)) (node (node (lf 117108525670533) (lf 1044913185855029262) (lf 117108525670533) (lf 117108525670533)) (lf 1056831) (lf 139104664461525) (lf 7822131141761518780444)) (node (node (lf 1319071) (lf 7748371182666264117268) (lf 1319071) (lf 1319071)) (lf 14027448525) (lf 1056889) (lf 7822257243650597011486)) (node (node (lf 105015105872015) (lf 1099005860212703254) (lf 105015105872015) (lf 105015105872015)) (lf 121510733439131) (lf 3178821) (lf 725160913396727822))) (node (node (node (lf 109962438246532) (lf 666609712141336588) (lf 109962438246532) (lf 109962438246532)) (lf 67624193450035) (lf 8389533803) (lf 8043483056850111528976)) (node (node (lf 10256777044239291973655) (lf 7748371179367729233934) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 178126521466949) (lf 140204310192311) (lf 9297969746852769595420)) (node (node (lf 1324087980348211239) (lf 8560199058696801173524) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1089988771796639890) (lf 3326221) (lf 9150566932148176764958)) (node (node (lf 168229171789875) (lf 8560199061995336056858) (lf 168229171789875) (lf 168229171789875)) (lf 14832853205) (lf 3277139) (lf 1125988427059118094))) (node (node (node (lf 5301739535) (lf 6125057699778824273932) (lf 5301739535) (lf 5301739535)) (lf 4094124085) (lf 17047617742) (lf 9150503874056812068880)) (node (node (lf 981871590655615122) (lf 9224173755661961019406) (lf 981871590655615122) (lf 981871590655615122)) (lf 1486246157188956235) (lf 69827377979451) (lf 8855419025868775440412)) (node (node (lf 12416524455) (lf 801730896981164054) (lf 12416524455) (lf 12416524455)) (lf 1761367) (lf 3326235) (lf 9298086853637220974644)) (node (node (lf 64324987297813) (lf 1098968476817063972) (lf 64324987297813) (lf 64324987297813)) (lf 14967070927) (lf 3228003) (lf 141298384551958))) (node (node (node (lf 7674638256168252850316) (lf 5682263785514463297550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228341791) (lf 16577880243) (lf 7527055291976643887128)) (node (node (lf 17044242358287) (lf 801722100888027156) (lf 17044242358287) (lf 17044242358287)) (lf 1695823) (lf 8389566557) (lf 6862999530218191224862)) (node (node (lf 11879686285) (lf 945853783786012694) (lf 11879686285) (lf 11879686285)) (lf 14564384981) (lf 3359023) (lf 8855419042361449857082)) (node (node (lf 30239992635415) (lf 945847186716393510) (lf 30239992635415) (lf 30239992635415)) (lf 1712289) (lf 3309941) (lf 1157540563290570778)))) (node (node (node (node (lf 1351813) (lf 1126010968322555978) (lf 1351813) (lf 1351813)) (node (lf 8120639513) (lf 9002920932959310135346) (lf 8120639513) (lf 8120639513)) (lf 136905372803273) (lf 3383707)) (node (node (lf 7822230220957885309074) (lf 6051225688587089690638) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1564857) (lf 9298276040562678857908) (lf 9150296715071022415900)) (node (node (lf 1351717) (lf 7453232284685629177876) (lf 1351717) (lf 1351717)) (lf 14027432137) (lf 2105593) (lf 9150422816960100646942)) (node (node (lf 3288670225) (lf 7748371185964799000602) (lf 3288670225) (lf 3288670225)) (lf 138003407790235) (lf 3342661) (lf 738678859104550926))) (node (node (node (lf 24740957921293) (lf 666609715228344332) (lf 24740957921293) (lf 24740957921293)) (lf 11585104751533025091610) (lf 7181279277) (lf 6862900443329807499280)) (node (node (lf 10330573028833030774804) (lf 6567788565847425204238) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1753288) (lf 66528440393833) (lf 7822257242551085383708)) (node (node (lf 12215189671) (lf 9224470996535902896148) (lf 12215189671) (lf 12215189671)) (lf 64327135158341) (lf 3522833) (lf 9298239963929923944478)) (node (node (lf 133602945163411) (lf 9224470999834437779482) (lf 133602945163411) (lf 133602945163411)) (lf 14832804045) (lf 3539287) (lf 747686058761961492))) (node (node (node (lf 113811198713999) (lf 9224110704167666089996) (lf 113811198713999) (lf 113811198713999)) (lf 4094074909) (lf 1974385) (lf 7526974227183351070744)) (node (node (lf 15944730714125) (lf 7748542316153569624078) (lf 15944730714125) (lf 15944730714125)) (lf 14631420107) (lf 13946297033705294348346) (lf 6862945487022662680606)) (node (node (lf 15637749925) (lf 1044925280483049494) (lf 15637749925) (lf 15637749925)) (lf 14967038163) (lf 3473693) (lf 8043618185729653817398)) (node (node (lf 103915996995733) (lf 8560199067492894195748) (lf 103915996995733) (lf 103915996995733)) (lf 17114587343) (lf 3211625) (lf 115459526115350))) (node (node (node (lf 12013756563) (lf 7453151216593801478158) (lf 12013756563) (lf 12013756563)) (lf 4228243487) (lf 2007157) (lf 8043618169236979400728)) (node (node (lf 52228882915343) (lf 1044916484389912596) (lf 52228882915343) (lf 52228882915343)) (lf 14966972619) (lf 1153060609204125884) (lf 8043591150937750011934)) (node (node (lf 1433647) (lf 115454224400406) (lf 1433647) (lf 1433647)) (lf 14564368585) (lf 3326259) (lf 9298140910026889052236)) (node (node (lf 101717107957927) (lf 1125991174495567910) (lf 101717107957927) (lf 101717107957927)) (lf 1982692) (lf 3375481) (lf 1125988427864424474)))) (node (node (node (node (lf 188431) (lf 5460875833932270125068) (lf 188431) (lf 188431)) (node (lf 16711622839) (lf 9076743951245441122378) (lf 16711622839) (lf 16711622839)) (lf 1117024664621449416) (lf 3506559)) (node (node (lf 2080579607) (lf 7453178238191565750286) (lf 2080579607) (lf 2080579607)) (lf 1548465) (lf 1684412239320891446) (lf 8043555121041219354652)) (node (node (lf 99517413531813) (lf 9076545763175022510100) (lf 99517413531813) (lf 99517413531813)) (lf 1522266157846528083) (lf 3318163) (lf 8043699237328807100446)) (node (node (lf 11879702673) (lf 7748380193164053757978) (lf 11879702673) (lf 11879702673)) (lf 9224371956933029609626) (lf 3244363) (lf 88520216051726))) (node (node (node (lf 95117487743109) (lf 747674506507763724) (lf 95117487743109) (lf 95117487743109)) (lf 105015911276699) (lf 8389238829) (lf 8855148803294062952464)) (node (node (lf 50029859676187) (lf 8560036925811680657422) (lf 50029859676187) (lf 50029859676187)) (lf 15638077641) (lf 113643749955258445145505848) (lf 9150422815860589019164)) (node (node (lf 31338833174565) (lf 84666958954518) (lf 31338833174565) (lf 31338833174565)) (lf 64327135043605) (lf 3211543) (lf 8043618180232095678508)) (node (node (lf 1089971177462849682) (lf 8560036937906308562980) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 8523604059) (lf 3408225) (lf 1044923634168954900))) (node (node (node (lf 927837191354318991) (lf 7748380185467472363532) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685107373) (lf 16175145169) (lf 7526983234382605828120)) (node (node (lf 51129237069837) (lf 9224281842053018107918) (lf 51129237069837) (lf 51129237069837)) (lf 5167996941) (lf 1144052860663513274) (lf 8043555122140730982430)) (node (node (lf 12483674284) (lf 909818389160312854) (lf 12483674284) (lf 12483674284)) (lf 5973401685) (lf 3178789) (lf 8043681238323460374586)) (node (node (lf 6936804533563976614036) (lf 9002956954059747770404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1056857) (lf 3342701) (lf 135250735710230))) (node (node (node (lf 1220629) (lf 9076464695083194810382) (lf 1220629) (lf 1220629)) (lf 12819325103) (lf 1675407238955171892) (lf 6346391615862070296604)) (node (node (lf 855771900802187406) (lf 6125012668180596998164) (lf 855771900802187406) (lf 855771900802187406)) (lf 1827023) (lf 115457138711704186634616894) (lf 6863008537417445982238)) (node (node (lf 1450159) (lf 945866977925742614) (lf 1450159) (lf 1450159)) (lf 67626206978075) (lf 3350935) (lf 88520619204628)) (node (node (lf 135802505322663) (lf 9076707902657212792870) (lf 135802505322663) (lf 135802505322663)) (lf 134155989721252) (lf 3506553) (lf 1098968479837356068)))) (node (node (node (node (lf 13490069637) (lf 6567680478356856487948) (lf 13490069637) (lf 13490069637)) (node (lf 16711622825) (lf 9224471026222716846154) (lf 16711622825) (lf 16711622825)) (lf 1117024664621220008) (lf 5829873768000938803216)) (node (node (lf 47832447000599) (lf 9076491716680959082510) (lf 47832447000599) (lf 47832447000599)) (lf 9445588753034933305504) (lf 136905775308983) (lf 6862999529118679597084)) (node (node (lf 1026919682362613892) (lf 9002812830075578630164) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 120410953392339) (lf 3514795) (lf 9298086841542593069086)) (node (node (lf 16174686381) (lf 7453286331179692605466) (lf 16174686381) (lf 16174686381)) (lf 6241869853) (lf 3539279) (lf 945844441963970574))) (node (node (node (lf 918820095555379332) (lf 945832893064855564) (lf 918820095555379332) (lf 918820095555379332)) (lf 16845856947) (lf 17114734799) (lf 7822230214356251344912)) (node (node (lf 1270064576834289691) (lf 7453286324582622838798) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1663051) (lf 9445854497302006923448) (lf 9298077833243826683932)) (node (node (lf 101716168335525) (lf 1098962979258581014) (lf 101716168335525) (lf 101716168335525)) (lf 134704470319253) (lf 3522841) (lf 7822239241346715402292)) (node (node (lf 64325255864371) (lf 7748434241857140441124) (lf 64325255864371) (lf 64325255864371)) (lf 8523604047) (lf 3514795) (lf 90170758299670))) (node (node (node (lf 82209907429036952849072140) (lf 7748434228663000907788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16980091061) (lf 16443662547) (lf 8855148807692109463576)) (node (node (lf 121506572230805) (lf 9224470993237368012814) (lf 121506572230805) (lf 121506572230805)) (lf 114362968260748) (lf 2072701) (lf 8043564129339985739806)) (node (node (lf 1417261) (lf 1107976775717404694) (lf 1417261) (lf 1417261)) (lf 8120901717) (lf 3326247) (lf 9371864826031473524794)) (node (node (lf 9002857884217955877012) (lf 7748434242956652068902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810649) (lf 3506545) (lf 801729254693158938))) (node (node (node (lf 1243039680132481045) (lf 801718802353143822) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 17114325175) (lf 139104933028053) (lf 6862900449926877265948)) (node (node (lf 270367) (lf 9002704743684521541652) (lf 270367) (lf 270367)) (lf 5436448841) (lf 17114816703) (lf 9297978755151535980574)) (node (node (lf 1433767) (lf 1126010965704917014) (lf 1433767) (lf 1433767)) (lf 67626072694811) (lf 3473729) (lf 88520081457164)) (node (node (lf 1107986675685277862) (lf 9224317884044176670758) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 62129453998121) (lf 3244411) (lf 945847192018108454))))) (node (node (node (node (node (lf 1196164) (lf 1044932980890206258) (lf 1196164) (lf 1196164)) (node (lf 8120639541) (lf 945853783786160178) (lf 8120639541) (lf 8120639541)) (lf 132506789388457) (lf 3506557)) (node (node (lf 117110136348821) (lf 1098956382188781582) (lf 117110136348821) (lf 117110136348821)) (lf 466993) (lf 139104664461493) (lf 7895918118056491204636)) (node (node (lf 1319069) (lf 9224110708565712601108) (lf 1319069) (lf 1319069)) (lf 14027448521) (lf 1056881) (lf 7896044219945569435678)) (node (node (lf 12819226791) (lf 1108013059601661974) (lf 12819226791) (lf 12819226791)) (lf 138003407855819) (lf 3227973) (lf 88520215674894))) (node (node (node (lf 109962438312068) (lf 6051198665889813790732) (lf 109962438312068) (lf 109962438312068)) (lf 67624193450011) (lf 7584178221) (lf 6346391609265000529936)) (node (node (lf 1253401) (lf 9002749776382260445198) (lf 1253401) (lf 1253401)) (lf 14430101705) (lf 1144050661371822294) (lf 6863008536317934354460)) (node (node (lf 100617059377319) (lf 9002920916466635718676) (lf 100617059377319) (lf 100617059377319)) (lf 1089990970819895442) (lf 3440913) (lf 9298140884738121613342)) (node (node (lf 168229171806259) (lf 9002920919765170602010) (lf 168229171806259) (lf 168229171806259)) (lf 14832853197) (lf 3293523) (lf 88520618328084))) (node (node (node (lf 25840603766799) (lf 6567779557548658819084) (lf 25840603766799) (lf 25840603766799)) (lf 4094124077) (lf 17047617710) (lf 9298077826646756917264)) (node (node (lf 981886983952629915) (lf 909805195021025294) (lf 981886983952629915) (lf 981886983952629915)) (lf 1486246157188972619) (lf 68727731871803) (lf 9150566931048665137180)) (node (node (lf 128105521160359) (lf 90164517175318) (lf 128105521160359) (lf 128105521160359)) (lf 65426781003799) (lf 3375389) (lf 7896161325630509187124)) (node (node (lf 101716973740197) (lf 1107975676206022692) (lf 101716973740197) (lf 101716973740197)) (lf 14967038159) (lf 3260771) (lf 97867339808790))) (node (node (node (lf 10403094675) (lf 6051198666989325418510) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 16846315731) (lf 7822230218754297856024)) (node (node (lf 34636696870935) (lf 81368424038420) (lf 34636696870935) (lf 34636696870935)) (lf 1504253957957607438) (lf 8389566525) (lf 7527082316872943042590)) (node (node (lf 12684992677) (lf 1044932977064558614) (lf 12684992677) (lf 12684992677)) (lf 14564384969) (lf 3162419) (lf 9150566947541339553850)) (node (node (lf 65424633258023) (lf 1044926379994939430) (lf 65424633258023) (lf 65424633258023)) (lf 9445732885817342951584) (lf 3342709) (lf 1044923634571608090)))) (node (node (node (node (lf 10000375941) (lf 1044950573076250706) (lf 10000375941) (lf 10000375941)) (node (lf 12416639157) (lf 9224281861844227407922) (lf 12416639157) (lf 12416639157)) (lf 136905372803241) (lf 3408255)) (node (node (lf 7822230218758660702340) (lf 6125012664882062114830) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1564849) (lf 2023543) (lf 9297870667660967264284)) (node (node (lf 160531650773029) (lf 7748380189865518874644) (lf 160531650773029) (lf 160531650773029)) (lf 16174948557) (lf 2105585) (lf 9297996769550045495326)) (node (node (lf 7583703057) (lf 6567788572444494970906) (lf 7583703057) (lf 7583703057)) (lf 9224371956933029675210) (lf 3424585) (lf 747686058359308302))) (node (node (node (lf 42333143965709) (lf 7453151215494289850380) (lf 42333143965709) (lf 42333143965709)) (lf 12685107379) (lf 8389533773) (lf 7526983229984559317008)) (node (node (lf 972878685320454292) (lf 747675608032788494) (lf 972878685320454292) (lf 972878685320454292)) (lf 1753294) (lf 66528440393817) (lf 7896044218846057807900)) (node (node (lf 12215238823) (lf 738675003700232214) (lf 12215238823) (lf 12215238823)) (lf 46734814781461) (lf 3277077) (lf 9298275992726942973982)) (node (node (lf 133603213598867) (lf 747687702660694052) (lf 133603213598867) (lf 133603213598867)) (lf 14832803997) (lf 3391835) (lf 1157516373631746068))) (node (node (node (lf 95668115996815) (lf 6567788564747913576460) (lf 95668115996815) (lf 95668115996815)) (lf 8389107765) (lf 7584161873) (lf 8043483061248158040088)) (node (node (lf 33537051025429) (lf 8560199055398266290190) (lf 33537051025429) (lf 33537051025429)) (lf 1679437) (lf 140204713140467) (lf 8043537107742221467678)) (node (node (lf 8560118009301034123428) (lf 1098968476816801814) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16577650899) (lf 3490077) (lf 8043699250522946633782)) (node (node (lf 134702859460787) (lf 9002920925262728740900) (lf 134702859460787) (lf 134702859460787)) (lf 778329) (lf 3178861) (lf 127554154201110))) (node (node (node (lf 14161240211) (lf 7748299121773691174926) (lf 14161240211) (lf 14161240211)) (lf 8523341871) (lf 68727597867093) (lf 8043699234030272217112)) (node (node (lf 52231030431771) (lf 1098959680723664916) (lf 52231030431771) (lf 52231030431771)) (lf 1695947) (lf 2089087) (lf 8855247890182446678046)) (node (node (lf 1360121175547961358) (lf 127550328700950) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 16711885013) (lf 3359031) (lf 9371927886321861476428)) (node (node (lf 135802102669479) (lf 7748542329347709157414) (lf 135802102669479) (lf 135802102669479)) (lf 16443580645) (lf 3424633) (lf 747687708901818404)))) (node (node (node (node (lf 319503) (lf 639588114377064460) (lf 319503) (lf 319503)) (node (lf 12416622761) (lf 9224317903835385970762) (lf 12416622761) (lf 12416622761)) (lf 1117024664621449384) (lf 3539327)) (node (node (lf 30238650343447) (lf 7748326143371455447054) (lf 30238650343447) (lf 30238650343447)) (lf 1548449) (lf 140204444672243) (lf 6715398554930970476572)) (node (node (lf 95119098552453) (lf 9224119715764967358484) (lf 95119098552453) (lf 95119098552453)) (lf 185823237144659) (lf 3350935) (lf 8043708244528061857822)) (node (node (lf 16174686383) (lf 9002758790178584969242) (lf 16174686383) (lf 16174686383)) (lf 6241869909) (lf 3260747) (lf 909805195020738574))) (node (node (node (lf 95118293049477) (lf 801717702841516044) (lf 95118293049477) (lf 95118293049477)) (lf 138001528610995) (lf 1639378441600843852) (lf 9150296708473952649232)) (node (node (lf 50031738724379) (lf 9002758783581515202574) (lf 50031738724379) (lf 50031738724379)) (lf 1712329) (lf 113643749955257345633878072) (lf 9297996768450533867548)) (node (node (lf 57727112241189) (lf 909811792090447894) (lf 57727112241189) (lf 57727112241189)) (lf 119311307530389) (lf 3424537) (lf 8043618181331607306286)) (node (node (lf 1089973376486105234) (lf 9002758795676143108132) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 6376087583) (lf 3440993) (lf 1098966829697499156))) (node (node (node (lf 113261375897743) (lf 8560036924712169029644) (lf 113261375897743) (lf 113261375897743)) (lf 16980091067) (lf 1153054011328954544) (lf 7600770210677578252312)) (node (node (lf 85837127663781805736280084) (lf 8560235084195285319694) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 6241755205) (lf 1144052860663316666) (lf 6641611579735509680158)) (node (node (lf 1425580) (lf 945847186716147734) (lf 1425580) (lf 1425580)) (lf 5973401673) (lf 3260709) (lf 8043699252721969889338)) (node (node (lf 9002857885867424759972) (lf 9076743930354720194596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 106390194915959185433296928) (lf 3285391) (lf 137449758998550))) (node (node (node (lf 29139004497941) (lf 693632409685639182) (lf 29139004497941) (lf 29139004497941)) (lf 12819325087) (lf 139104664576213) (lf 6420178592157042720796)) (node (node (lf 999903581619609754) (lf 6567734525950431543316) (lf 999903581619609754) (lf 999903581619609754)) (lf 14966972559) (lf 14093889002893577273406) (lf 7527091324072197799966)) (node (node (lf 11879702695) (lf 1044946171204288534) (lf 11879702695) (lf 11879702695)) (lf 67626341195803) (lf 3375425) (lf 88521021857818)) (node (node (lf 855785096552530086) (lf 9224281855247157641254) (lf 855785096552530086) (lf 855785096552530086)) (lf 1908841) (lf 3539321) (lf 801732003941990438)))) (node (node (node (node (lf 13490266245) (lf 7453124193896525578252) (lf 13490266245) (lf 13490266245)) (node (lf 16711622809) (lf 9224480033421971603530) (lf 16711622809) (lf 16711622809)) (lf 1007723) (lf 6862891436130552741904)) (node (node (lf 3691241495) (lf 6125057700878335901710) (lf 3691241495) (lf 3691241495)) (lf 1459212463857270853) (lf 140204310421719) (lf 7527082315773431414812)) (node (node (lf 1026919682631049348) (lf 9224173758960495902740) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 133605092909203) (lf 3547567) (lf 8043735266125826129950)) (node (node (lf 16174686377) (lf 8560090975604278968346) (lf 16174686377) (lf 16174686377)) (lf 8389369941) (lf 3162451) (lf 1044923633766301710))) (node (node (node (lf 918828892453732493) (lf 1044912086343401484) (lf 918828892453732493) (lf 918828892453732493)) (lf 138001260109979) (lf 17114734767) (lf 9297969740255699828752)) (node (node (lf 120407060603027) (lf 7748434229762512535566) (lf 120407060603027) (lf 120407060603027)) (lf 58829979623499) (lf 9445854496202495295672) (lf 8043708243428550230044)) (node (node (lf 11342766245) (lf 1107970178647539734) (lf 11342766245) (lf 11342766245)) (lf 1098999269854716114) (lf 3162395) (lf 8855256909476329340980)) (node (node (lf 29140480991253) (lf 909817289648930852) (lf 29140480991253) (lf 29140480991253)) (lf 6375989279) (lf 3539297) (lf 91262015512598))) (node (node (node (lf 10035389090458612408334) (lf 9224173754562449391628) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 12684992669) (lf 16443662515) (lf 9150296712871999160344)) (node (node (lf 121506572181645) (lf 693635708220522516) (lf 121506572181645) (lf 121506572181645)) (lf 990906280989769868) (lf 8389615733) (lf 8855220868584682405918)) (node (node (lf 3288703013) (lf 1125991174495322134) (lf 3288703013) (lf 3288703013)) (lf 5973385241) (lf 3424553) (lf 8043708259921224646714)) (node (node (lf 9002857885867424645268) (lf 8560090982201348735014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810641) (lf 3539313) (lf 88521021358106))) (node (node (node (lf 1243039680132513813) (lf 78069889155086) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 17114325167) (lf 139104933028021) (lf 7379409283991684235292)) (node (node (lf 270365) (lf 6125057704176870785044) (lf 270365) (lf 270365)) (lf 7583965257) (lf 9445881521099733975230) (lf 7379535385880762466334)) (node (node (lf 12819226767) (lf 1044950569250865174) (lf 12819226767) (lf 12819226767)) (lf 67626072629275) (lf 3506497) (lf 725164211797442572)) (node (node (lf 1107989974287311014) (lf 9224416963235979001894) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 66527500509225) (lf 3277179) (lf 1098969579348983846))))) (node (node (node (node (node (lf 1155205) (lf 1098976176418750514) (lf 1155205) (lf 1155205)) (node (lf 3825541145) (lf 7748542335944778924082) (lf 3825541145) (lf 3825541145)) (lf 136904835899593) (lf 3539325)) (node (node (lf 6641530511650192507012) (lf 1107963581577740302) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 96718788214909369626001440) (lf 139104664330421) (lf 8043492070646436053020)) (node (node (lf 1319065) (lf 6567788569145960087572) (lf 1319065) (lf 1319065)) (lf 16174948559) (lf 2105599) (lf 8043618172535514284062)) (node (node (lf 11745419407) (lf 6125057707475405668378) (lf 11745419407) (lf 11745419407)) (lf 120410684874907) (lf 3260741) (lf 141296773808142))) (node (node (node (lf 109962438312080) (lf 6124985642184786214924) (lf 109962438312080) (lf 109962438312080)) (lf 67623924949019) (lf 8389484621) (lf 6420178585559972954128)) (node (node (lf 84628054252200188107210772) (lf 9076536752677232869390) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 14362984648) (lf 1144050661371822262) (lf 8043600157037493141532)) (node (node (lf 100067236446375) (lf 9076707892761608142868) (lf 100067236446375) (lf 100067236446375)) (lf 1089990970954113170) (lf 3457297) (lf 9371927861033094037534)) (node (node (lf 102816619602099) (lf 9076707896060143026202) (lf 102816619602099) (lf 102816619602099)) (lf 16980353243) (lf 3342675) (lf 725164212334313492))) (node (node (node (lf 43432789811215) (lf 738667309266403340) (lf 43432789811215) (lf 43432789811215)) (lf 4094124061) (lf 16107815086) (lf 5829873772398985314328)) (node (node (lf 981886983818403986) (lf 945833992576860174) (lf 981886983818403986) (lf 981886983818403986)) (lf 13826097355) (lf 69827243499579) (lf 9298140883638609985564)) (node (node (lf 15637749927) (lf 909817289648668694) (lf 15637749927) (lf 15637749927)) (lf 103367511432038939215151126) (lf 3391773) (lf 9298113875234985246772)) (node (node (lf 134702591025331) (lf 1125990074983940132) (lf 134702591025331) (lf 134702591025331)) (lf 17114587351) (lf 3309923) (lf 10805084182))) (node (node (node (lf 12013707411) (lf 6124985643284297842702) (lf 12013707411) (lf 12013707411)) (lf 4228309023) (lf 16846315699) (lf 9297969744653746339864)) (node (node (lf 52228882915351) (lf 909808493555531796) (lf 52228882915351) (lf 52228882915351)) (lf 14027448523) (lf 114852675792889672658288700) (lf 7600869293167915466782)) (node (node (lf 11611185293) (lf 1098976173398310934) (lf 11611185293) (lf 11611185293)) (lf 16711885015) (lf 3277107) (lf 9298140900131284402234)) (node (node (lf 65424633258007) (lf 1098969576328691750) (lf 65424633258007) (lf 65424633258007)) (lf 2900074) (lf 3211639) (lf 1098966830100152346)))) (node (node (node (node (lf 11074117765) (lf 1098993768604794962) (lf 11074117765) (lf 11074117765)) (node (lf 12416639145) (lf 9224317890641246437426) (lf 12416639145) (lf 12416639145)) (lf 132506789159081) (lf 3441023)) (node (node (lf 7822230220957683957892) (lf 6567734522651896659982) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564833) (lf 1684415537923154006) (lf 9371657643955939688476)) (node (node (lf 160532187643941) (lf 8560036929110215540756) (lf 160532187643941) (lf 160532187643941)) (lf 16174948553) (lf 3187075) (lf 9371783745845017919518)) (node (node (lf 11879702701) (lf 747682205102555162) (lf 11879702701) (lf 11879702701)) (lf 8191345281055680184474) (lf 3539273) (lf 1157516373229092878))) (node (node (node (lf 1207006484530069517) (lf 7748299120674179547148) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 138001394393267) (lf 8389533741) (lf 7600770206279531741200)) (node (node (lf 1269787) (lf 7453232281387094294542) (lf 1269787) (lf 1269787)) (lf 1646665) (lf 66528440393785) (lf 8043618171436002656284)) (node (node (lf 1384489) (lf 747682203089190934) (lf 1384489) (lf 1384489)) (lf 64327135158293) (lf 3293461) (lf 9372080983420424912926)) (node (node (lf 837769598330101906) (lf 7453232293481722200100) (lf 837769598330101906) (lf 837769598330101906)) (lf 6376087639) (lf 3318163) (lf 801729254290505748))) (node (node (node (lf 113260302041231) (lf 747674508521160716) (lf 113260302041231) (lf 113260302041231)) (lf 8389107741) (lf 7584161841) (lf 6420178589958019465240)) (node (node (lf 51129237069845) (lf 9002920913168100835342) (lf 51129237069845) (lf 51129237069845)) (lf 5167996997) (lf 139105067032763) (lf 6862963501421172195358)) (node (node (lf 12550791341) (lf 801731996492808214) (lf 12550791341) (lf 12550791341)) (lf 16577716439) (lf 3359007) (lf 8043735279319965663286)) (node (node (lf 99517816152213) (lf 9224281854147646013476) (lf 99517816152213) (lf 99517816152213)) (lf 778321) (lf 3244397) (lf 141302814277654))) (node (node (node (lf 14161436819) (lf 8559955861018387841038) (lf 14161436819) (lf 14161436819)) (lf 8523341855) (lf 68727597867061) (lf 9298077831044803428376)) (node (node (lf 86441664369572614550798350) (lf 1107966880112623636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 13893197967) (lf 69827243728991) (lf 9150395795362336374814)) (node (node (lf 11879702695) (lf 135247849619478) (lf 11879702695) (lf 11879702695)) (lf 16711884953) (lf 3359035) (lf 9298276018015710412876)) (node (node (lf 105015642841255) (lf 8560199068592405823526) (lf 105015642841255) (lf 105015642841255)) (lf 15638241445) (lf 3449251) (lf 909817295487451172)))) (node (node (node (node (lf 319511) (lf 6051171644292049518604) (lf 319511) (lf 319511)) (node (lf 12416622745) (lf 9003056054142271029322) (lf 12416622745) (lf 12416622745)) (lf 1080992018976014504) (lf 7526956208386795044880)) (node (node (lf 3691192343) (lf 8559982882616152113166) (lf 3691192343) (lf 3691192343)) (lf 1515681) (lf 140204444672215) (lf 6862972507520915324956)) (node (node (lf 125905692598437) (lf 7453286327881157722132) (lf 125905692598437) (lf 125905692598437)) (lf 185823505580115) (lf 3449251) (lf 8855364983772758523934)) (node (node (lf 11879686313) (lf 9076545766473557393434) (lf 11879686313) (lf 11879686313)) (lf 6241869901) (lf 3293515) (lf 909815644944941070))) (node (node (node (lf 112711552835717) (lf 76970377527308) (lf 112711552835717) (lf 112711552835717)) (lf 16845889723) (lf 1639371844128178220) (lf 9297870661063897497616)) (node (node (lf 50031738740763) (lf 9076545759876487626766) (lf 50031738740763) (lf 50031738740763)) (lf 15638143177) (lf 136905775554793) (lf 9371783744745506291740)) (node (node (lf 10920940896786848227364) (lf 945840589646282774) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 134705007206611) (lf 3473689) (lf 9297996778346138517550)) (node (node (lf 1089973376620322962) (lf 9076545771971115532324) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 8523604055) (lf 3473761) (lf 1125988427461771284))) (node (node (node (lf 44531361898509) (lf 9002758782482003574796) (lf 44531361898509) (lf 44531361898509)) (lf 12685058221) (lf 16577896691) (lf 7822131139562495524888)) (node (node (lf 85837127663781805736280076) (lf 9002956941965119864846) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5167947789) (lf 1135045111048782010) (lf 6862972508620426952734)) (node (node (lf 1523884) (lf 1044926379994693654) (lf 1523884) (lf 1523884)) (lf 5973401625) (lf 3309861) (lf 9150503897146556252218)) (node (node (lf 9002857885867424759956) (lf 9224317882944665042980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827033) (lf 3457393) (lf 738678859909857306))) (node (node (node (lf 46731190542357) (lf 738668406630432782) (lf 46731190542357) (lf 46731190542357)) (lf 12819292335) (lf 139104664576181) (lf 6641539521041959993372)) (node (node (lf 999903581619609742) (lf 7453178241490100633620) (lf 999903581619609742) (lf 999903581619609742)) (lf 1695887) (lf 14093889002893308837950) (lf 8043600158137004769310)) (node (node (lf 12819226791) (lf 1098989367538040854) (lf 12819226791) (lf 12819226791)) (lf 67626072694859) (lf 3408193) (lf 137449759055994)) (node (node (lf 9076653869361651925158) (lf 8560235097389424853030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66528037642313) (lf 3187075) (lf 91270270189606)))) (node (node (node (node (lf 92369178460292) (lf 9002650696090946486284) (lf 92369178460292) (lf 92369178460292)) (node (lf 1531963) (lf 9224416987425234813010) (lf 1531963) (lf 1531963)) (lf 876619) (lf 7526974222785304559632)) (node (node (lf 5838725143) (lf 6567779558648170446862) (lf 5838725143) (lf 5838725143)) (lf 178125984563269) (lf 140204310421687) (lf 7822230220953321111580)) (node (node (lf 1368103) (lf 945837291111743508) (lf 1368103) (lf 1368103)) (lf 133605361344659) (lf 3178765) (lf 8043744273325080887326)) (node (node (lf 1466419) (lf 9002812833374113513498) (lf 1466419) (lf 1466419)) (lf 6241820701) (lf 3195219) (lf 1098966829294845966))) (node (node (node (lf 918828892453707908) (lf 1107962482066112524) (lf 918828892453707908) (lf 918828892453707908)) (lf 16845856923) (lf 16174932143) (lf 7527109330774125920272)) (node (node (lf 102815008776339) (lf 8560090969007209201678) (lf 102815008776339) (lf 102815008776339)) (lf 12175328519692063703115) (lf 2056315) (lf 8043735265026314502172)) (node (node (lf 128104447402149) (lf 1125984577425457174) (lf 128104447402149) (lf 128104447402149)) (lf 990910679573217428) (lf 3244315) (lf 8043618184630142189620)) (node (node (lf 64324987412517) (lf 945846087204765732) (lf 64324987412517) (lf 64324987412517)) (lf 8523603999) (lf 3162467) (lf 91270269943830))) (node (node (node (lf 10035389090458612408332) (lf 9224281840953506480140) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 4228341815) (lf 16846348531) (lf 9297870665461944008728)) (node (node (lf 8117414157133615939732) (lf 738671705165316116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 120960038027404) (lf 68727732084797) (lf 9150368773764572102686)) (node (node (lf 3020201997) (lf 97861098684438) (lf 3020201997) (lf 3020201997)) (lf 5973286937) (lf 3457321) (lf 8043735281518988918842)) (node (node (lf 1499191) (lf 9002812839971183280166) (lf 1499191) (lf 1499191)) (lf 1810593) (lf 3178869) (lf 909815645750247450))) (node (node (node (lf 99516071190675) (lf 909805195020648462) (lf 99516071190675) (lf 99516071190675)) (lf 516153) (lf 136905641205941) (lf 7526983236581629083676)) (node (node (lf 270361) (lf 738671707312914452) (lf 270361) (lf 270361)) (lf 5436416017) (lf 1056895) (lf 7527109338470707314718)) (node (node (lf 1564847) (lf 1098993765584617494) (lf 1564847) (lf 1564847)) (lf 104576584825608357357895706) (lf 3522881) (lf 747686058225090572)) (node (node (lf 1107989974220161190) (lf 9224471006431507546150) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1621361843598065704) (lf 3391869) (lf 1125991177113255974))))) (node (node (node (node (node (lf 1220741) (lf 115459526115396) (lf 1220741) (lf 1220741)) (node (lf 8120639529) (lf 8560199075189475590194) (lf 8120639529) (lf 8120639529)) (lf 128108474212521) (lf 3359103)) (node (node (lf 7822122132367603810436) (lf 1125977980355657742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1564861) (lf 9298276040563618382004) (lf 8855148809891132719132)) (node (node (lf 1319057) (lf 747678906567671828) (lf 1319057) (lf 1319057)) (lf 14027448465) (lf 2105597) (lf 8855274911780210950174)) (node (node (lf 3288719377) (lf 7453223280784909303834) (lf 3288719377) (lf 3288719377)) (lf 138003407855771) (lf 3293509) (lf 725164211931660302))) (node (node (node (lf 1155085) (lf 6567707499954620760076) (lf 1155085) (lf 1155085)) (lf 11585104751533025091634) (lf 8389484589) (lf 6641539514444890226704)) (node (node (lf 10330573028833030774806) (lf 9224110705267177717774) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1687752) (lf 2039929) (lf 7600896313666168111132)) (node (node (lf 11678318759) (lf 9224281845351552991252) (lf 11678318759) (lf 11678318759)) (lf 1744981) (lf 3490065) (lf 9150666011339979096094)) (node (node (lf 133602810945683) (lf 9224281848650087874586) (lf 133602810945683) (lf 133602810945683)) (lf 14832853149) (lf 3424599) (lf 738678859507204116))) (node (node (node (lf 43433863553039) (lf 7748371178268217606156) (lf 43433863553039) (lf 43433863553039)) (lf 8389107771) (lf 17047339182) (lf 6862891440528599253016)) (node (node (lf 1286173) (lf 1098956382189158414) (lf 1286173) (lf 1286173)) (lf 14631403723) (lf 13946306041455445885018) (lf 9371927859933582409756)) (node (node (lf 12416524453) (lf 945846087204503574) (lf 12416524453) (lf 12416524453)) (lf 14564384979) (lf 3440925) (lf 9298140896832749518900)) (node (node (lf 103915996995749) (lf 7748542328248197529636) (lf 103915996995749) (lf 103915996995749)) (lf 14967038111) (lf 3342691) (lf 111061479538710))) (node (node (node (lf 14161191059) (lf 6567707501054132387854) (lf 14161191059) (lf 14161191059)) (lf 8523341879) (lf 16309182643) (lf 7527091320773662916632)) (node (node (lf 34636696870927) (lf 945837291111366676) (lf 34636696870927) (lf 34636696870927)) (lf 1712335) (lf 1153060609606779068) (lf 7822230222052832739358)) (node (node (lf 846773498580074636) (lf 111055641018390) (lf 846773498580074636) (lf 846773498580074636)) (lf 14564384921) (lf 3309875) (lf 9371927876426256826426)) (node (node (lf 93696104730989123407855638) (lf 1107976775717650470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990885) (lf 3252619) (lf 1107974029354909722)))) (node (node (node (node (lf 11074183301) (lf 1126027460996972648) (lf 11074183301) (lf 11074183301)) (node (lf 12416639129) (lf 1126015363751493700) (lf 12416639129) (lf 12416639129)) (lf 136904835670185) (lf 3473791)) (node (node (lf 7822230220957885309060) (lf 693632412504244238) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1548473) (lf 1684415537923153974) (lf 8043537106642709839900)) (node (node (lf 160532187676709) (lf 9002758786880050085908) (lf 160532187676709) (lf 160532187676709)) (lf 1728595) (lf 3252619) (lf 8043681222930297585694)) (node (node (lf 11879702697) (lf 7453232287984164061210) (lf 11879702697) (lf 11879702697)) (lf 9224371956933029675162) (lf 3162443) (lf 801729253887852558))) (node (node (node (lf 1207006484530167821) (lf 693631310174011404) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 12819325107) (lf 7583932461) (lf 8043492064049366286352)) (node (node (lf 32437673631771) (lf 7748380186566983991310) (lf 32437673631771) (lf 32437673631771)) (lf 1477237858288402505) (lf 113643749955258445950812216) (lf 8855274910680699322396)) (node (node (lf 26940786663461) (lf 801725399422943254) (lf 26940786663461) (lf 26940786663461)) (lf 64327672045637) (lf 3326229) (lf 8043618178033072422952)) (node (node (lf 1089973376620331187) (lf 7748380198661611896868) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 6376087631) (lf 3375457) (lf 945844442366623764))) (node (node (node (lf 113261375783055) (lf 7453232280287582666764) (lf 113261375783055) (lf 113261375783055)) (lf 12685107381) (lf 13577380161131920359472) (lf 6862900447727854010392)) (node (node (lf 33537051025421) (lf 9076707889463073259534) (lf 33537051025421) (lf 33537051025421)) (lf 42336231399437) (lf 1144052860663513306) (lf 7527046288075924013086)) (node (node (lf 12483674284) (lf 91264028819478) (lf 12483674284) (lf 12483674284)) (lf 1108007568621101266) (lf 3490079) (lf 9371927874227233570870)) (node (node (lf 134702322573461) (lf 8560235096289913225252) (lf 134702322573461) (lf 134702322573461)) (lf 761945) (lf 3309933) (lf 134151224066070))) (node (node (node (lf 945853788618653843) (lf 9002677718788222386190) (lf 945853788618653843) (lf 945853788618653843)) (lf 12819325111) (lf 1675405039931916340) (lf 6198817663272125448220)) (node (node (lf 86441664369572614550765582) (lf 1125981278890541076) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 13893197967) (lf 14093889002893577470014) (lf 9297969747952281223198)) (node (node (lf 11879702671) (lf 137447141310486) (lf 11879702671) (lf 11879702671)) (lf 1794139) (lf 3506491) (lf 88520216551438)) (node (node (lf 135801968418983) (lf 9002920926362240368678) (lf 135801968418983) (lf 135801968418983)) (lf 16443547813) (lf 3473785) (lf 945846092506480676)))) (node (node (node (node (lf 11342585989) (lf 6124958620587021942796) (lf 11342585989) (lf 11342585989)) (node (lf 16711622837) (lf 9076897073632771997770) (lf 16711622837) (lf 16711622837)) (lf 1117020815994978472) (lf 7822104113566684741648)) (node (node (lf 5838675991) (lf 9002704740385986658318) (lf 5838675991) (lf 5838675991)) (lf 1450145) (lf 140204444672183) (lf 8043564128240474112028)) (node (node (lf 1026915284316102788) (lf 8560090972305744085012) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 185823505596499) (lf 3482023) (lf 9150512888952648220702)) (node (node (lf 11879686289) (lf 9224119719063502241818) (lf 11879686289) (lf 11879686289)) (lf 8389369947) (lf 3342667) (lf 909805198712061966))) (node (node (node (lf 774704907479523460) (lf 909804095509020684) (lf 774704907479523460) (lf 774704907479523460)) (lf 12550824091) (lf 1639378441197944876) (lf 7527082309176361648144)) (node (node (lf 1270064576834273307) (lf 9224119712466432475150) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1908937) (lf 9445854497302812229816) (lf 8043699236229295472668)) (node (node (lf 97318121824421) (lf 1044919782924828694) (lf 97318121824421) (lf 97318121824421)) (lf 121510330785941) (lf 3490073) (lf 9371783754641110941742)) (node (node (lf 1482805) (lf 9224119724561060380708) (lf 1482805) (lf 1482805)) (lf 6376054815) (lf 3490145) (lf 88521021014038))) (node (node (node (lf 10035389081661512728588) (lf 801717704049704972) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 12685058205) (lf 16846332147) (lf 8043492068447412797464)) (node (node (lf 85837127663781805736230924) (lf 9224317870850037137422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 120960239378634) (lf 1144052310303523002) (lf 7600842271570151194654)) (node (node (lf 1523886) (lf 1098969576328445974) (lf 1523886) (lf 1523886)) (lf 5973385289) (lf 3326245) (lf 9298077849736501100602)) (node (node (lf 9002839869819446395028) (lf 7453286337776762372134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1826977) (lf 3482023) (lf 747686059164614682))) (node (node (node (lf 46732801155093) (lf 747675606019391502) (lf 46732801155093) (lf 46732801155093)) (lf 12819292319) (lf 139104933028069) (lf 6715326497336932417564)) (node (node (lf 1318945) (lf 8559982885914686996500) (lf 1318945) (lf 1318945)) (lf 5436465169) (lf 17114816759) (lf 8855256897381701435422)) (node (node (lf 11745419407) (lf 1107996566926999574) (lf 11745419407) (lf 11745419407)) (lf 50033349713947) (lf 3440961) (lf 725157614727577612)) (node (node (lf 1107989974287311026) (lf 9002956955159259398182) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 66528037642281) (lf 3219847) (lf 909818394999078950)))) (node (node (node (node (lf 109961364504708) (lf 9224011624975863758860) (lf 109961364504708) (lf 109961364504708)) (lf 67624059232283) (lf 8255266891) (lf 7822122127965194256400)) (node (node (lf 47832447049751) (lf 7453223274187839537166) (lf 47832447049751) (lf 47832447049751)) (lf 178126521434181) (lf 135805995245751) (lf 8043591149838238384156)) (node (node (lf 3691323431) (lf 7748542319452104507412) (lf 3691323431) (lf 3691323431)) (lf 1089990970954121427) (lf 3293453) (lf 8855419026968287068190)) (node (node (lf 168228903354419) (lf 7748542322750639390746) (lf 168228903354419) (lf 168228903354419)) (lf 8389369885) (lf 3227987) (lf 1107974028549603342))) (node (node (node (lf 2080514063) (lf 6125012663782550487052) (lf 2080514063) (lf 2080514063)) (lf 9224227824150620029082) (lf 17114456239) (lf 8043618164838932889616)) (node (node (lf 837756402579759250) (lf 9002812826777043746830) (lf 837756402579759250) (lf 837756402579759250)) (lf 1486246156383649867) (lf 69827377979483) (lf 8043744272225569259548)) (node (node (lf 11879653543) (lf 747687700647411734) (lf 11879653543) (lf 11879653543)) (lf 1098999269854716052) (lf 3293467) (lf 7822338320538517733428)) (node (node (lf 64324987412501) (lf 1044925280483311652) (lf 64324987412501) (lf 64324987412501)) (lf 14967070935) (lf 3195235) (lf 91268122460182))) (node (node (node (lf 9731956877) (lf 666610811652964366) (lf 9731956877) (lf 9731956877)) (lf 4228341807) (lf 16577880275) (lf 7527046284777389129752)) (node (node (lf 8117414157133615890572) (lf 747678904554274836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 120960239378572) (lf 8389615709) (lf 9297942726354516951070)) (node (node (lf 11879686309) (lf 909824986230177814) (lf 11879686309) (lf 11879686309)) (lf 8120901657) (lf 3506473) (lf 8043744288718243676218)) (node (node (lf 34638307680295) (lf 909818389160558630) (lf 34638307680295) (lf 34638307680295)) (lf 1777825) (lf 3277173) (lf 945844442769276954))) (node (node (node (lf 99516339626131) (lf 945833992576483342) (lf 99516339626131) (lf 99516339626131)) (lf 516145) (lf 136905641074869) (lf 7600770212876601507868)) (node (node (lf 270353) (lf 7453223277486374420500) (lf 270353) (lf 270353)) (lf 7583965201) (lf 1056893) (lf 7600896314765679738910)) (node (node (lf 1433743) (lf 1108000964973576214) (lf 1433743) (lf 1433743)) (lf 138003542139091) (lf 3547567) (lf 945844441829752844)) (node (node (lf 3825655833) (lf 9224480013630762303526) (lf 3825655833) (lf 3825655833)) (lf 136905372803301) (lf 3416479) (lf 909824992068845618))))))
set_option maxRecDepth 524288 in
private def p18759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a415f4af1837a067a2e2c2cd057e0b8415382ad0b892bbe0ee812d02512bb6254846e8bcf179c1f24aeb8276049a574c22d03652b9e10681f695cb04ec08b4ae3859a0ddc5174ae1837e067a09cc13903ed04de0b98137024d2b7e513829a95b70c1456d4add8022228a56dc19b14f92926166832b05410b0e2dc82c30682292256cc377054e0aa41708341058629bc2dc4ac794aa1552560c2a7055a0a72552c2f5054d2a860dd88b094f30cb40df8aa094e70ab417082a694830cac2ee4a31837a22c6520819e8bff28c415f45f78a3218422fac2cd054117b603481b28bcf295418945df94de0b022eeca5f0625174e22b8a668b9b0b4415f45c9802222c22e2c2cd053916e61bb83168b6f17542d7447387462a9207dc35d08e5035e07d80d689030d6c24045ad842629ca2b8c20d0b6d14262848a788967140425944b18a0212c206ac0fb01a9034e07d80d289e313f427844f389fa13ca277c4fd09dd015e07f8056895f1404257405d81fe017202cc0ff00b102a607e80a8814b03f405240a781fa029a272c4ff09c9153e2dc854e8ad315c42b445418ae21502297c5710a5d14862b885208a7f16b429f452d8b5a14b228fc5ad0a3d169e2f685a68b1717b42c545ab8bfe16aa2ddc5d30bbd14ae2e9852a8b6b179c2e645b38bee17222d8c5f50bb90f962e283e487a716ec1e945af8b6a0f4a2bdc5b307a515e62d883d2850b16bc1e940f98af60a12077c579050903b607c80ec80b703fc02d408181f203ba019c03301012afe0838ac6957b041455e4ab781fe2ada53ac399157d29a60068a688a0f084c53a4061820e018207ac10101e903ce08080f28157041405544e98a0e13a225dc509097512e628484b8896f142425b44fb8a0a13ea273c50709cd17ae0828ac080ff0e9c03f455b8bda156a2bec28507a617ac2be45738ae60a122bfc2850afe15f256bc015128d2b5617a82aa95a70dd41618a3994de0c5a304c2cd14711586304856095a305140934a35844a106c51a4acf846e055a566c017000500d601a8166959705dc0954a8782ca0b7a2fdc5d30bf500c601881668aa30f9454385508bf301ac1c5450f8a1e17e2564c5c3062d171e2e383e48b1b011402386d88a730dec20f8a2e890303ec03a8205015111ce05482af0b1a14e212dc47309020fa2040c08104b6037a563c19700c10c2618483a307c5113e281844e958b141c10b847b096d037e08180de95871184047c06d06490226047800101112b061078abc8a4b0f4c29280ee957f03ec12280b301a52a060078a8086731164033833906452af61b380aa957705dc0ab4ab980ce2a12103c207026916362bf858c8a4f16e42934ab783160bfc02c4aa5954a0e3a3b3c4550d8f0fac1f4454b8b72152a35ac45507d11a363b386c70d6a02d43464ab185d60b223b3cab10e1a02c43b34ab587de059a559c2ed05912ac605980af0e492abe0318a8485df0bbc16245d780fa2a122aec5d70ab92ab60028165022d14ce2f685329557002c55245778aee0a12554c0fd01520174553c5330bda148a2b5c6090ad514de2dc8536954b018c0014aa380ce0c82292c54d0b5d145e28b85248a9b18242a645e58bee1792550c313153f29340cf45a3800e168a54ec2a1151f2a3c086452982ee049a28dc51b0a512a6e2c082a08b7b16f41f24a2187ca288415f476b853a2a3c08545d58a2e17523acc75909861daa244c00502cd121e24483e7090d2a660048002952f01c419f4a9580ce2a4e0058002806b00d400145fd8bfe17f2548c2a10b12155c0874a8f8aaa161e2d68586951b11641f44a8b8a3614e2544c29d0b030f942c08a878bea16f2542c007000508ee232823b00d206d2541c2cf146503760e0810e81770f4c27886070b5d01fe12b810300fe02ec06e4a8187da046253fc45707d1114e285830d08a529f628584528aeb15d414249d593aa0a122f5c51b0b7516de09181f28a2b14542f545198a3216dc1e949d58ae6181e30486068a6317dc298459f93aa0ddc4e6453d8172167c2f3853c94f708cc0f68465036929e620784ba94ef11741f44a75822209540e94a7384aa065414c40f1820203c23d5c7a90f560a62538c46507d129be2c8859e8adb18242b64a6d8472055a27ac4fd09e9035e27f839f050a035c2ba85458bfe1512535c503089e0a142ea85d70af129a60b2803694cf0fbc1f445a380ca000a288c5a308e214442f045cb8bea172a2dfc5bf07c9156600282de8a27144c2ac47858a161414221817f0f09299623183e88b23179c2c84a63855a0aa22abc5130aad14362868551021d298618a8a5f85422976513859a94b7032405b4a5986820c5a52bc1a1149a0c5252ac5ad0b45170e2e183e494a70f9418a85c38b8616862e985a094a30bb41554a4f862e068c526c5a30b5a159a525c1e3146b0f9451a81a294930b841554a47819201ea3c2c013002a1e12522c1e30345290e2e183e49483043c2b18a3f8bea154251eca3507c928ee0de81a08a3b17d428e4a39883a28ba510ca210b2128de1f281a1146b170c2b2c5d30ac928b651682c294670b04518ca29053916562d68594945f0b04516c50f0b2128ae16082a11453163c513c5f50b0104860968120944b057416880c9005d288e00280028a1f143c2e0c5c107c928862f385c0943f142c28281790885) (ReplayFast.packedGroup 6 0x1d6c1af82fd008a16bc07f85170192015a1a8c1030d5a0f7414984bd09ce1d941cf824d02021c141de826d020a19a4083863f09fa03dc1f0829706a215fc30985f309ea122c5ec876114fa0fcc5ed876308121d4417e835d0af92f6e1ee8293097a139c3b281050cd20d7c26d84b297b303dc2bf85db020a19a4083863f07be0a5417f8ba50afa0fcc1af84b90ec50d460808705077a09b40828669020e18fc27e83df052a03dc10281ff0412080439787490ec61cf45eb876105fe2f6425c8217091612643ae84f50ebe0d442fb4bd987e6103c22787510bb20d7428c4bd787c20a5c2058a7c95f316bc28b805a81df016c28b80ee8103024c0ff8af901011a860808103098a13043504bd58202040c25f87378e6e1c2a3a2c20b03f50c7e1c18745063e0ea45e9c36905312f4615382ab055a0d04229435986b211ac2574bcf960213ea1e3c3c701e5085e10b847f09752e360bf815686070aa418182aa884f03740e083e50603109c23841cd858e0c0416441ad846e003c0e681ad03660f9c56781550232063413a816317192f362c285a115ed05ee1948aec82df05ec0b781d8979701a40d9820b03692f260dd8bc7821e06845e2c159043a055257bc32b062903b6130822915ee03b25e1c15d02152f0627b8440977f007c004814a977b05e42224bbb820e04141d2c005003d0c4619483a506212ee61a18a4e976f0cac5304bb589b62dc25d9c10702022ec6176804c971301a45c44baf89b60cc40e08470975b136c5874bab8a6615da5d4c24d09c92e9e5b0856680930c1c02443a78426082c09440df874e037a5d2c18b05fe113a553c20906be029c553805a9747010c13480808b5b0de418a436986d20d84154445386260e9652e829e860b114c1828a7c832314bc2c44165874a139a006c16502a605542d6800c809306440248060974309d41378156973f134c5cec4d708ae13a21e4c3c904f213ea5cdc4471733064c53e43db858a0c26164811b854e0aac1df8308801b00340b28aad07b62e6408d4b5396a6139255fc0090292045c01082b105ea2afa5ccc24f031e07625cbc3ab01bd051e004814702310f6e0b2800d155a084c08d42dd801204ec08b825502310b6616e83db05b12e3e5c78aba84a3055c128815286130d8c1844b9582ae2e3e093815304de08345c74b9382ae2e3c0a940f584e603d25c8c17902ad2e3e0ca825103b12e3610681d897171ee45c3c107020a00245c34b898202040c11b80be970f04ec00e4b85820e0404025c17700952e0e081810500ca021a5c0c17902552dfe1e1829896fb13dc2514adb8886111c56d812696f711940d94197859a0afa018c19700612de623281b08a13126427c43c586ca12e218cc36106320d3a10cc2190a11080e101846d095d0db61e28279094213ea055c36d01552dde1f48b75880229f25b9ca7d1677139c2a7cb0109d101562a7851900aa03b223ac47507d11d161c182c68b5b054c13881548a0b141459d43098a0a0c221f1c5050b590a6628283e283b3141414c41d783b20a3c0eb46a18a161c8a332c7450cca01d4350473781621aca39ac7350e6e12fc3994b7188e20c5452a85e0958f2b1c18a4a37883628da547ca8f053d29661968a5281770ef413680ba946706fc51e46b78d6e1c440578752943f06ac1f447cd80d60e1c06046cd8ce21b4405986cc8e8f06f43a345b3847a05521fec5b30bca0ff457784908f830dd42c8478d8b060b843e645918b82164452185a1057a0b8452c82aa8f0b0b34519450b8eca02bc36245058a0a1e142858443143e05fc3c680110f812dbe079804a96db0ddc18a4b6b8a2a15ea5b4c565033d2d9e0ac8b0e87f30fe40854ac986862b225b2c7030de202643274b6389c615f25b0c587053d2d7e0b3815295cb00245724b0f961e10da5aec45d069d288620f8a20891b12a42464b5b86522a6a54fc313037a2a7a5acc15902152a261568a8896af0b2c14e431186520c425aacb1f06212d4e2fe85788a9317542a44b518b020a7a5a7c375062d28f651e819e969b08f40ab4283842212e207fc0ff0b5e15ec28b853300b60a0c0544b4b87420e425a4c463070e01ac1914b47802a25ea3e6c591057d1f2e3e687cb053114862908596968b01944854b17859a2c5a5a1c32706de0c8a5a0c1dd02512cfe008894e967b07940d14b3b84aa063414c47e1854e0d8c1a7425989ae13441d282588fbf1f843ef829896730ca42384b3783c6067a59ac3dd07c2040c08382d700712cce194890e96630b44166884c95d311940e38ae8860b0c1415349d593aa13ca597c59105812cb61bb85c107ca164452a82c296570d041554b298b1e2c9e51385f4964b243c031899296470cc42fa4b2186262c7e156834105512c7603681b483fb08340fe4b1b8b0e0a82267c4d7099e094c274425984b213a227cc211096d0ac617382b1054d0a2603681b283fb13e40fb41f983fa0a240fc4b19843a291258bc2c106de0c8c19382a0962b00544a14b13859a2c2a588c07301512c3e2e585bc961b122c1a74b0b87ca2c262c38ac195e60b845604b07944e0a72582ca6f06292c0e19683129603115c3634aff83ca2bc257ec5210b1117fe15582a905c20ab42ff4afb856e0a9a57cc54f01f12bde2a7856e95eb0adc1544af3859a2882208c415082208641b284b69453)) (q (ReplayFast.packedGroup 6 0x18bc12284f500ae0f7c07b857f0aee03e430285330a4e0dc4387840b0dd2089c390821908d211ec32b840f89ca1c8a113c081015e040420586e909ea041c31780f7013e09142bb853301f2149c1b8870f06e61c7c2b9856d0afe181414983dd044e13a4242839b0e35102e07b8081015e027c12285770a662c4427a439b80ea02a2113c081048a02bc02b81010206195c39184e508da10b423486e90d9a141c0ce822686e70f8414b840d14f90dc617e8345815205ae064805c813f040428185010e3e2f5c390408189ea041c08080f702060a4c1ee81050d0a1884130809f0d8a13a4040847b08f21a7c04486bd0482080403b835b0ee20b8c3478bd70d82062c0b542e3831205ae5d580a881030f741498103013e1b1427384e908ae0404342826109ea0f8414b86c305c629f436083450102090434f848307d1020608181070c420bfc0c5835f0412140423481010d0a03dc2bf857301f217cc2b0852709660fdc34783730102010c0228697087e1aea040c10102061a1407b808102d61a941b8869686e7040c083862102021a14074805a86e30a5414b812306b3174c0a543458206027c36283dd05262e7427342e387ba0a4c27384e908ae135c0d7c3d7051a1d9c5e7409f8202040c3428261020e188427a84d9048e027c361820906be06bc269834507e60b8c0c3818b0d2e10ec36042e389b2134c10484ff0206041c31081010d0a03dc2bf85990bb61a8453586c108721aec1dd804505c50d16081829707c229f4360810108561adc140c3e107ba2ac416b41af89fe040c083862102021a1402b83d701ee0f8414b828d035e13ec34683bd05020fcc53e86c103162752140c10102061a141de84ff020e188407b82810d82062c17f857f0afa17cc27084b2850304040818685077a13fc083862101ee13cc30686110c2614542bf84b3030e138434b8519087a0bdc35d41af89fe040c083862100ae040407b848b035e0fcc25885e90be6181c2bf818703161a5c360843b09de1a320d7c48b00ae13fc08181070c420f7c08080f707c20f7414b8a7d101e1b040c583f7085a15fc34786910c2617cc27784af06b2080c34684690d7a1a7c283833b08c201b40da84a11585027e12384ff0202040c3428261020e188427a805707be0a5407b83e1052e027c34681af14fa12e425d86c1091611a40c584ef0c16184c2fe857f09ca08041cd869f08fe1af20d7c103020206bc360842b085a1adc348810707c20f7408281e7081e156400e41e7820e0a4c14b8105004a007c0a48488835f041c08280ff97ae1024012409f89b20f7c1eb8295051a027c27d84b708ae135204fc4d90202040c34284f500ae124c24b86a5012613543e9405787ae040c14983dd051a12f4273805709f603fc2498497092a079c140822509ea0d14057850b0d7e1a9404f81ae868b04041ee8293097a139c39186f50e3a02640d7c7c309b606bc3e7847d07d10a06080810507ba0a4c25e84e7020e03dc08183e1052e1c1431f87650d5a19a43af874909fe0e7c126809f06aa0edc0ff826509b61f3c25a8a7d0ec2062c17f857c83cf12f41eb828d09f6122c1ee829309ce040407b810506e20de41b981e7043e15ac27f840b01620a045b2870306aa15ec2d383448817040408186790d461aac04981ff06aa0d142d48a8b014d079e0808103081503fe02b83dd052612f42738101020603fc0f3840b816a02cc261868a83cf12f41eb828d09f6122c08381030bde079c20582810162186c17f82f70d5e10e4353440b843e0d7c10483dd052612f4273856b09fe0dcc1b8810701ee040c1f08297081614641f985f114fa12bc26e857d09be02c430d818b0d5d137e08381010c52062c38341e787ba0a4c25e84e70ad6087c1eb828d09f6122c26f81e68bdf0404081870901621ac22b5c10102061cda26fc10702060a0405882690c361a5417f843b0d5d0a0608381010c520bfc17b870708721bfa10fc1010206041432380b10c9d079e13e828106e60dc407b835f0a3217c40f340ff897a0f5c146805709f6122c1ee829309ce041c08080f707c20a5c08280ff14fa17bc10f87050c7e1d9433487630ec213fc126820906be062c26f851b151615fc07380e304472adc06480a4843f041c08080f7043e088c27a80af0e421c8c317856b0e3d17be08380f70206041435686c50d86188432586c1043e088c2b5c4ff04120d7c0c5857f09bf17cc0f3c4db095d03fe25e83d7051a015c27d848b07ba0a4c273810102060fcc07f8225043e088c26f81e70d8602bc39041e789ea122c08380f702061404104835f096217a42f785f30ad617542bf8b6b08162f5405783bb076e039431086bb0d7e079c0c3843f09421a4a5eac107020218bc5d281870e3e10ec36c4b6b820e040435080af0c5e2e9417b871f08721c4a350c107020618845d282f70d8210e435d44df87ba0a4c25e84e70202040c32b84df0d89195e057839f0e4513d60808103020a195c057864a88171404104835f16d612c207fc107020203dc08181050e0a18fc3b286ad0cd21d8c27f839f04120d7c25885ef0be217545d2876108721d6c1dd82f70a31015e1ee8293097a139c083810101ee040c1f08297020a1a3427e86a117aa1c1431f87650d5a19a41de839f06a2062c0c481870ec21cbc39a8a7d0816103421e87630ea2) (ReplayFast.packedGroup 6 0x85c24c84790dc21bc42b5824b00e6080413380d6819f027c26f81010e0e02ec083862907e6017429385d9089d033608081070c52040c33c83e107ba009c01582df0df9027e1f08297013d02ee08081070c520f8414b82ff05fa1c1c37d809f881229f2049c0750202040c04086790732041c314821f01ee0f8414b851907a6180c28d8a8b01261c1c53e8bd708121b2437d8189040a0dc2049c0750202040c04086790732041c314821f00ae0a4c1ee818b012611a4274856b08561bf408081070c52027c013805c813f0f841ee82de81270404081867905260f745d4870b09d211e423d87010dc208041cd4081820e040c03a80b10c36027c35782ff03160404049868d09fa02041d9821f00ae0f7c14a80f705260f74279860f0c22175422783f30196139c2b583970a320d7c2f780bb0975032e14983dd173d02ee234860b0bfa184407b8103072e139428c824b06b61a6423f86a8813f040408180930d1a13f4040810700ea02c41d9821f00ae0f8414b810514fa0fcc05784f30ad618343088613072e145404f80ff0bdd027e08381030c3603dc104835f0966146427182f70afe1a9c0c3843d0d29024e0408107020601d4058861b0766015c1ef8295020203dc1f0829701261abc53e843b087202bc34a86a700a202ec2b5818700860bdc3d084ff09ee2c043cf84b70f3a17bc25584ad16c5024e08180750162087c02b83df07ae0a54146809f019617bc11386a301261f4c27b81228197041c08180b10c361a5417f85030766087c07b835f01760a142a680911745027e0408075020e040c058861b05fe140c1d9821f01ee10fc35380450176027c2f7822702d61a8c355809306aa149204fc35f013d02ee081829307ba0e5c1c986b30d52029612d84e8813f041c081861b05fe062c28180f715f10206083810300ea02c430d821f020209fc13680e701c609a4132868d0d2a1a8c21d82270d5e17bc17f8aa680eb040408180810e0a02943b0807504da09a4346843b0e6501d608180810d5a040438283e1052e02943b08a7d015e142c126839f020a19a403a876306be082404f81070c7e015c07b80bb0d1a0ef427986110c2614642bf82f7030e1d6c21e87328177041c31f81010e0a03dc21d84390e661d6c0c383bb05ee15f2057c29307ba2cea052c105010219a403a876306be082404f81030d5a041c31f81010e0a03dc0c582ff015e029406580cf155102be0828669020e18fc080870501ce038c55340a5815e0bfc0c5857d01f2033406885270a6e2adc07080a4815f062c07580e901ca03e42938537044501d604f8081020a19a408186ad020e18fc080870500ae0f7c14a80f705260f741248075040a07fc100872f0e921cf45eb82270ec21a3417f83bd015e13a425b82190a16122c3a8839f06ba02ea057c1050cd2040c35681010e0a03dc234847f08f61d74285839d06b62d4a04fc08102021c1402b810305260f841ee82970a0613fc3ba87610a16153c53e4075810209f4124809f020a19a408186ad020e18fc080870500ae0f7c14a80f705260f7414b80f90aea15dc293853701de17f42ad875100ea1cbc240875d015e13a425d850b07e6102409a876102120bfc216805d0e62009c0b34075810209f4124809f020e18fc02b8bd700ea0bfc3b0427d82021c14081826d04ca1a3411387488493040c04086ad02021c1414983dd0492093439e83b90a1501d6082866902061ab4083863f02021c141ef80f701f215d429b85fd01de1d4410c80af0eba0e741ad80750afa039405240ef8a6e149c1ae8370815f11a423c850b073e139204fc1070c7e06240c5872f17ae1d82040c057020e040407b810309ea020405782450c5e027c1e583d1079e0d6c1aa835d06be1c6c38e870f0e4203bc0b5868d04fa0d642bf818903161b2c1b9871e86b30f7c080820504021b2c374847f043109f61ef82950202184c30284f1091612dc2348479081d05ae1ef83d7052a0a3424a812389722f3c25b40ef8202040c12e82630dea089c346409f8202020405781070c5e091427a8057052a03dc0818293013e1b2c0c4820502461a34077871f0a060bfc0b5825d0dea089c39083f704fa2aa402e807100e6148c37485150ab612cc10384690212076a13ec205031204040818293052e009c01480c90d9a02a40b3853502121574103416b840a062407c82e30a4e05aa077c107020218bc07b843908761c4c02886d905ee163412f876f01dd048e27a8205020e0404057862f0312091407b84fd04c60b8c2bf80f90192184c293805d079a13ca04fc101010202bc083862f09ea015c07b810305260f7404f812304fa07fc10482010dea1c843748bd70e3e0bfc113868d06b2122c24c871d076a13c430885190cae0ee623d84e886b3040405781070c5e09141ef8295158a12e427c86570e460fcc23484e50c0217545d2422787be0f5c14a828d092e12e45e784f882470204057810100ae040c113825f04ba098c36c86f50d1a048c21d871f06b21c8c21f83b908170f5c14a828d09f607d423284d4877313dc210842b059228bc404435982460a5414983dd052e139c27481af06b1089e04080af013e041c080862f00ae03dc081829307ba089c0c3818b0db21c7c1b9843d08761c3c389868d173e0bf41dc84e709e6195c2fb4227810202bc04f81070202))) (q (q (ReplayFast.packedGroup 6 0x1dcc1eb8295052e0a34391870b07321314122872d09f6017403a825f04ba088436f86f90fb210fc2508ac305921f7c1ba87dc80eb04040838635031603dc07c854b01aa00a40158b0e80bb0414080865d03fe082437c82270e55011e02b81010206030c083829307ba011c27387e900ea01dc391870b0c6a1314396843b0872020402e86de80ef0a5c1f0810107ba0a4c02384e700ae040c06187e900ea29f41eb828d09b61f940498705097e01dc386409387ae040414684c309821c9403bc76709f501d6383871f09861ca2023c101008e032c03a843b087e1c5203ac0cb008e040403a86d708721b6a03ac0cb008e016402b81010206030c14983dd020a01d404086590e5201dc274408182020f8414b8a7d087202bc38c407589ee040408180c30ee60f7c14a810701ee0a4c08284d9073e093426a846508ae12dc3f2807508721bfc329862d0e2e097c0c3820908da03e402886e480eb09341cf8295020e040407b8293020a196438386310e4e097c0c3820908da03e437580518a960202023c05900ae040408180c305260f7403a8b9f05c2041c08083e1052e024c53e843b00a21e1c04f8635008e1b7a04fc29307ba153a02ec05100b9024e1ee829302021ca427481050cb2040c03bc09f04b61bac04480730f4901d626c84d305c212f402b81010206030c1ef8295020e13dc3f384d508ca115c3ec84b700ea1e1c028843b030a1f5c20581e30ded01d608081030186015c3f280590ee6041c03b80750c521c1c023843b0da901de08381010c5e1c7c21d858c80eb09341cf8295020203dc1498105075e01d403b82f7014a10ec32686dd06be11b42bc80930da50296126839f052a040407b8293020a1964393835f08da15e437580938a8a02060ea807101a501de08381010c4a10ec3184075849a0a5408381010526097c023863308da189c0ea807114ea150c02dc56d0451016602b81010206030c08383e1052e19e4342861900b21a1c53e80af0d16130c3f484d3087610e403a40598206040402b80c300b2016c34540758ce6014433f805d808e1e1a02dc3dd052613a40818101020a191404f825b0cea1a0404480770f490166224810102061a1433c80c300ae0f7c14a84d9098610b43f4867109a613dc26a87e707ce119422b84b70fca1a2423684a90cea1f8c283841280af0f7c14a8107020203dc081829307ba041402b807500b202d405986450c320204343850303160bfc049805b0d1a032c13184e709e61a2c305860f0c0e0e5c12385fd0baa0a14272844f06be11a41f984bb0d11016e049810300ea016405a8107020202cc30c80810d0e0bfc28180f705260f74054805b174a1764052851880b701d402c80b5016602a40498103020e040430c80810d0e0bfc0c58503020a191402b83df052a03dc14983dd052e0fcc02d848b09ee139c3458397048e10b42bc857b0a321b342fe851509ca11a425d868904120fdc10180f90cde19d412e81110a0e19dc0f7814a80b70fcc0548103020e040430c82ff0316140c082864507be0a5414983dd09721a24104805d00b602961cb83930d160294340405b8152040c08381010c320bfc0c5850301ee16bc28b801100b50176081810702021864082864501ee0f841ee80a70a6a14cc28b857b00ba0e5401382df0cf902a60818101020a19141aa835f0d0605ac3444093820601d402c80b3016a040414983dd0126091c120868b0cea13a404fc48308e9024e02c8075016a02cc080810307621a341d7867f087e19cc12f81050c8a0eb4341816b0d120824083861901021a1c17f818b01ee29ac1fa82a30cf5020603a8059016602d4080810301020ec41d7868d087219fa040c07500b202d405980930102040408183e1052e29f4057868b048e0e5c27f8107020a015c07b851907a6180c2af8a8b09ca027c054868917ae0092054c46902020414081864507be0f74104846b01522a5c340409f88d2024c080810307c20a5c53e80af0d160fcc0838619020a191414a8293013e0dcc344866f041211b40c482070cea02a4084807103b5024e0808105020619141ae835f0cf6027c344408180b2040403a80b50166040c1f0829714fa02bc345824709fe041c30c81050c8a015c07b83cd05ee0bf433f867b087210f404f868d0ce61a2413181870412275202cc07500ae041c08080f702060a4c1f083dd052e087c04086790c52034404985ef041201641e682ff05ee1c1c37f8439087a2dcc34686d50ad609ac0c3824d13a9016603a821f012617bc1af820901a2040408180810cf20e64083862900ae03dc02c868d076214641e9861109e609fc06b405981a201d410f80930bde0d7c0808103010219e41cc80f7019e0f4c28d81070c52039437f80e308761b540c38047019a0162071c1010102034403a821f012617bc1af81030cf20e6407b80cf07a6082408380e30c5103960688075043e024c2f7835f0202040c0408679073203dc06783d30412041c314843901c7137c06bca8b0a360d12067c075020202041d786ff017710fc0ab409381a204040408075020602ec0678093075a0ec4381816b0d190346080808102060a4c1f083dd052e140c27e84ff0e0e1a343858a7d035e13a2067c1010102040c33c8075043e0f7c14a835b06aa0d7438087030df605ac346809f09be033406784b90976) (ReplayFast.packedGroup 6 0xf9c4598329066222bc432800b00ce2a8c0468349068e036e06d829905620fc208dc11b0481064e10382028237064c17582c9058a046c134c3270f3a0cc40fa419383260d040d6c2eb0555064e07481ad061e064c17582c9002a106c134419383262a6a0d6c1ad024509f61568310835b06b4189408b86ce022a136c06710bd022e005808a840f088c464826b117206f4103426b847201da134c87f0706221a133c26304cb1e2407342638446227a130c01510f1097e1d08298848f1624123425d8682179a12dc41d15c5092e11188cc84930054441424184460902123ca63053d091611b85ec848322b400a887c8453070451f85b101ba10c459c4227960a0b02111c41d04430b3454d421f83c228f210dc217040f081c10cc2a10b1216142ab85bb0602043a103c429084a043c1038470842f290c2e38a9b0b76155c2388431021d08262148425021e2ce4103c5bb0aa5081616688b88407106c20e88d084032cbc2c141ff85d62bea0fac105020602243c041af865203e20d6c59b144e065e15081938596062e17582c4831308941bc8a4e830f0e3c022416b837a0586112837914ad04d600a887e82471e64073411190d60cc446a40ff858a0b24165836f14c103f6194832b10dd03ee5298a9b01df0dbc07740f985d62f4207bc0150f0503be16582c681db0de420d8a5281d705840b8815281d31e2c073c2eb07b503960c98b7681c72afc57d40d7883a2bca069c0fd01f5034603481ac819f05d409340cd883a065a065cb950255023e233808e81870efc18c40bb88ba2df2059c30d16e902be0bc8446815709d42b840a984ee0f1a053c3650a11029610d80aa813f119c58e407788ce0a22019c3ab006501d6183806080bb0a8416582c70bea227a02cc29307ba13a202bc1bd0a220c4a02ac5bd0b6211c2028c4a907f9011e146829503ed011602e80510202040c061805715621f7420e8059008e041c02a87d514d21dec03a87e909aa136421b85cf0a3e165415f802d05c2041c0808045009a1e1a03ac1010206030c02b8ab100b201543ea87dd083a2c3c02881010206030c02b84db14ce1f9202ac28100a2040408180c300ae2ac43ee841d00b2011c3b9810701ee0a4c1ee810500aa13a43f284d50fd2136c21b87570d72190c33685cf0ba2098412285870aae1f6c14e80dd02160d7410282e280ab040408180c300ae1f6c02b81010206030c028807509aa1fa41408ab10fba107402c805500ee10dc3ac84bf09821d4a03bc1010206030c02b8ab10fba107402c805100ea015421a844909aa0f5c14684fb0aa2042c09680770fc604cc3eb809382f2049a03bc3eb096a104a02ac107020a173c2e885870aae015203ac1010206030c02b8ab10fba107402c8107020a136421b85cf0ba2161c2ab87db00ab0a7408582ad025a0092028c1010206030c02b8ab100b21f7414a810705260f841ee8297051a014422e845508c2117c27387e90fca1f643ef84db06ea1da416d8a690faa074c3a340518202040c061805715621f7420e8059008e0f7c14a829307c20f7414b828d0fce01d425e8b9f08ae119423184cb0fca12dc3ec87df00aa0b6c049805100ee1da41cc86b880a31f94270805081270ecc1db808194720b0202ac107020629a43ea8157037a05e43eb81e3147901463f284e30fb20a341498295052e1f7c20e83df020e040c1ee805100aa1dec53487d503a606f43ed833b06521cfa028c295020e040c149861d0c7a1904130846d045218dc028856e80ab01543aa803f01d901563ec87e50ee603dc255805514962e443eb405584c2015203bc7e500b21dcc08380f702060f841ee80770ef60b6c3ab86b90eda190c13082450956015602a856f045101de3ec87e5052a041c081829314d21f540e98157171a06f421f87870e82011431d40758202040c06180570fd201dc3f281010206030c02b8ab100b2017403a407787ae0a3427d80570202040c06187e907ba0a4c27387e715621f7414a829708b2116c3ef87d906ea01dc08081030186015c55887dd083a016404084c116ce0552040c1010206030c02b8ab10fba1074083863f14960d443eb818702f21cd203bc0570202040c06187d90fce0a54146815702f21f5c0fa81e30e9d01d620d8bac808f01d402380bb0591011e08081030186015c02c804700bb05640aa405981021f72023c1010206030c02b80470fba107426c8b0e808f016403b824500ea13ac02e80470202040c06180570ee60f7c14a80f7020a13dc3f384d507ce11942318457096e1f9404987e30952113422587210cb61cac1cc84210b7e1794247848d04ba07fc1d683550af9024e3f282450892041c080810507e6104c04f80930e42196c3768633073201cc5d2854901a5027e1f987d9052a0a4c0db850703aa074c038813d0fae027c0f184231479027e08381010da2188c04f8ba48127041c080810501261c8c31a865d0dde2e94039809f8bb2152c53a409387be04041ee846d08d60cec37340779562040408180c300ae1f7404080770df9020616687da80ef0f841ee82d680eb032c02ec1010206030c02b87e900ba011c21583e107ba01d404087050dfa1b5425f80770e19020608083e107ba130c26087110db21c9403bc43f05920b5a03ac16902ad017608081030186015c3f4841b07ba0a4c273804700b2)) (q (ReplayFast.packedGroup 6 0x1366035896889af1074244c5c7147a155c24444d592a6019c46f44d392f6019c47444cb879a171a264c8df00c624b2262c4c500ce018c4c844c5921601ac47844c387521e5407544c18fba03aa25fc909075221a2075c0eb032912de25b83ed07de260225bc94907d6252a25ac94507da25ca259c4b312720fbc49544b380d61132258c32b16a111f623e83ed07de285223ac47500c6261c1f689a088eb23fc1f6892088db11d4031846c895f25ec0358936892725c403589328873124c0338438895b23940338970895712ac0338063133d12ae48f806b11e912a64728063126512961f588ea894723740338946892f01ac0318900832f0cc40cb4495802a27ba249c8db015a01ac21c448f86ee177c1948b6c891b0b540c8c191148d086e0df821a89132bbc086448591fe019c4e34481802a27aa23fc015121111f64e583eb139111ee47b83eb11f10d7e195828106bd11e644883a9131d11d64d183eb134111b649183eb124111ae10e8b8c88c326bc1d488a0889b251c1f7897c8897258403288e6805f2bf40174449968a276221dc93500d2258221cc8e700c624d221ac97d07d625ea218c86b0752242a216c06700c6224c1d48990885721841d488f088530574017442789ee135a1d5c0630756246a212c32b06520eba211c8bf07522772210c98b07522232205c40b1179106643383a91209104e42583a91031103e13980f288170ea44ed440986f20894133c41b0a1e099a202c985075222221fec8fb0752218a1fcc815075221021fbc17915d504560bc8153022a049a1fac90f075221ba1e9c0ad00dd0f460ee8b80832f2d841e5419582f2065c0a98127032a059a1c9c33107250f3e1988b50872706fc1c943cd8aae04321e5c1bd0779050e03280eb028604141ee810307be0cec044421b8662086a1dfc01112d104360dd810c877b15542b38bc687770a042e343ab87120b241f3838907550ee653c81e313850ede498806912b90b6e0dd82da876b159c2aa8bc88767237403289408763018c03488e0875f23ac032896483d707ac09543ab969a08f421f84d687532e141d1c177171e2b2a1cfc5570ad22f1a104c329037a08221cec12d003903fe19480fe80af0ca402b439b803e0074156812d0ed50e661f285c10b7a161c2da8a3f06a20a72140c557050103ae07581790282049a1c7c225146d08061bb841d059a08045244371847205521acc1c1066201e40c8c19105410d461fc843486330fac13fc4f717362f02132c32b01fd098e1e08b4a84ab0d2c57a424b94e60332053cafb028a049c09480a706b109062c38a5500ff2c8414f405980b201fc10c8a2280ff06dc03f824b0482022c18c800b083a0b342de8a3f144e043414e812d055a175c011424b80fe098c0db821b049501fe13283f1000a2bd4001834100fe022c032825480ff06dc03f859b062609fa18cc8cd06522322188c3e7045e06d413a815685ef0b2416283bf07460e3a12ac25503a60a5407342b580020adc01140378206041c01b4289874e076202ac4db083601520a1c19702f2074c0a1820b024909fe10d88d484d30dd45da425584aa093c0aa426789b613220ebc1d703b608e4105809e843301b403381d6842f0f9c17b4209842e082410c4111949a0c4a046c2750a0901fe00081b7147e289c08782a102b20b2c163807f00790166046805904d20d12075c19702f203ac095815704de0762045c0fd022101660458a9500b1064e137837080bb0f9c133405981160d44045808d07e20a2402c830f00ba0c440c9405d9146218c44e8875114a06fc0f2805c84cf0d1c1b4832080b3023404583f1056a0a241a8826706220c64073810507ba040c3cf80590f061e3c19f81e504fe19921cbc5e315d9073616481cd16fd0e4e5d381a086e309c40954099833e026403c435f8b120a7a1aac32106aa0c920c9c223119a064c10b405d833e28f42b3841b083a161c453889f070601721adc14502510216082810301090c46188886f037622fa1acc2a3087a10621aac3a1067d0d460368a22856b0d1c15a82a885130f9c1a582a90556101420384a3087e049a13fc19f1162159c2188b1a840b2da42a9419782f20942045c08d01161e6411180e71191022e045879d0446039c466408b84fe065c04583f083df155c2b4828881172aac04580f9040a07ba0cbc27f032e088c3ca834582f2032a0cbc1970b1216142c385570b76109c18cc78101cd08162c485850ad2168418a831306820aa4203812903ba2bc445c8377111907be150829f040a0ab4154834100ad022e1f3806503de0adc15482a707860d3c1b0808a862306f40e0886686030c4c17fc34115e90bf60bc8a6c85ef13dc25242e386ee0b0216dc5550ace0a26144810c856306f415882a10b12155c2b4810f178a28ea158c2cb058e0dbc18a8b710b3610c42864057837a0c4c02b859b147e289c087843105410a260968b41033d08a6513822905410a162cd85a5147e0a062b48bc884ff2284132889f04fe2aac4448377062a2c9c2cd427f84ca227c450825d10c507be03281ef0361097620e85811491092615982a68483228c19488a0840f01b40d8411b84ba0aa206dc3a107520b1a046c11b040e092408d83e7040e0904134832706620054136832106920d1c42f800b01b60232120c249065204d2103c269064e) (q (ReplayFast.packedGroup 6 0x2cc008842109c20fac27f89f689c30ea44fa442191a60fac46a4123802a048a18fc2ab06060f9c174831e824702cc0918421098a138426b898a89c302cc03589d909af10741dd44218246138427280670a02004426b84208a03004421544e5816601bc008842c891306ec24444e1824601ac0318011016610c426b83a91175135e0dd84d684970b342c3859504960a72091c12309c201ac4c7851b0022222a270c0b313d6146c260c011115d048e09180110212130428d878701cd048e03580b300220ea409188c88987261403188fa891f0bd45e84483859e0a821fcc05907f10b6e1af82da87130e241634423837a0e7a1d5c1bf00f202540cf429b820a0a4c081829503a60222059c30f01660a6c038842307561074247848300d2004408a84e0891f130c1d5848f083a108c008806909c309cc23d44c38756107421180110985123e1d5841d08460a6c03880b3061e120e03780bd091d11ee00a88ac805f0574017442382860a6a017c2d5019200bc15043ab82360a6a157c48309a10a6e23d84e100ca018c059829b083a09cc247429b855e02cc270806507de11ec031801108460a6c1d584f304e622e214dca0905362672211c01109c2019415783ef01660ca400a842285370b341bb82e30b1e164c51385a116aa0a6a270c0b3055e088405683ef08f60044139886909e621ba23dc4b1055d0886110806908f61e9420e80e711e911ee1f7822100d223e419483ab0f4a039a1d5c47509c108864798221083a106c1d5891484430fbc48c87ad0442039c48a4475859a14621a8ca27053a172c51f8350855f0abc166841d08ea004423d806500d20054215447b802202cc23d806304e6223223dc01101660c3c03780bd10cd0c263f9830911510abe23d806501660abc2a284e38752123e00888b8855f0c3c15783f307e211ec031831888f70c3c23d82af002a0fcc1f883190a0111ee0598534855f02cc157841d059a11ec03280630022138c24780150815138e5ad84e288f70abc166841d0166139403484750a4e11ea272c52709c913fe0538af4855f0abc03280b309fe14dc16a854306522f4400884bf05da0ea42a2c01513ad12fe02c8818855f02cc27f853705aa0abc1948bd1002214f41768015097d14f602c88108a6f14f405984ff07e214dc2a1c065100a28241ed82ed002222fa29ec0b309fe0fc4157853786520bfc2ee42af8f66248c1ed82ed00220aba29ac0ad00d21384299c7ad07b60bb4008886689ff0fac27f8065140e200c1ed82ed002222f227fc7b109fe2482059c0b304ba02cc166841d0a66005423a83ef059a107428c8329022a2c92299c0b3083a005416682b9002214cc23a850904e6222a299c0630a1202f443242218652088205ecb8d02fe0bd405e80528a4f0ca428cc5f50f1a2f4223ac2e315b2163c1568b06855f21bc1f5886c81ff151c2c582ae8133290415085890a5e15a404c40b388ea03fc059832917a20bd408a80150a150386070853d062911d625880ff816603fc23a81af037e09941af8567033e07740f08b8113591456008889a81ff02cc104830f033a02b403780ff0a2902ce059851907de00544f78473875211ca292c1dd036e28f2291c063112d14865c380e68a330fbc08a85190a370bb45d983da8a330054288c011116512c617580e7058a0f741f08103020e29a416f40b3833a02cc195814309622f44287c2f50a2101fe2d2858900fd12c60ce826501650d7e195824084cb0cac1af82851641050e175826482370cac08d84b081ff050c07f801105da005444d414388d20c3c1f88143032911d623483f107e6082423a850f00c61f5418480111111143e3d383090022218a1fec01107f907d62c38a5501df0a840778314816707d4059850e8a2b145428bc015135914561d485118022227a08dc2ad0235061656a818515960bd405480528a1f142400a80ad04e6142e00888ac8a1300040758b35032902ce0fa830f015a02cc0374507802200543f5830911350c6617580e705560f841eb83df05ee0c641a740b3816602b400880150a0e03a613980e88a0f0fcc1e3c0eb05d60a5c1828bbc816702cc00a84df07520f1c1f58473802223321e3c3a90022232a139c2f5171a2b540bf805304e60f1a236c7f107b60bb456e40b3861e000417580e705920b1415582a7052e0f5c1ef8473069e02cc5e041f588da07d4283806308f300540088478898300542604507802a140600884be84ff004443441f583ea0c3c1f9827e87f7124414e815906d30fec085427f85d6039c13f82ab07ae0f7c586427f85d6039c15583e10fce09fc17b41f5861e018c1b480e705260a545d981d1002207d2236c46d0a020fac28387e500220c2444b450787d6018c3d980e68a0314043f1801106122252281c0db17a5140603187b109ff0044184886c86d3036c1b4833c86130bbc176830889fb257403288e289f323941d788db09e7107427944f589ea01b4032891e89eb2814033891489cf251c03689408897112c03684e689df13bc47044f3859a123a278c2d1144a148416044ef80c624ba21dc43b00d601b449744eb944a20e2273c44b00ce2382272c91707d62462271c99d07d6266a205c40b07d6108a270c4e100ca01a447a44e19332018c48a44df93da0fac4f744c18982263a26ec94700d624aa267c3e7099d) (ReplayFast.packedGroup 6 0xaa415682d90452079451a8a3314310b6616685fe8453286c50b82250725088e02f845f07d1088608c8525025105a649d81e11329048652581e3043a28f40ab81b702d2048408c40eb80be0fa418d831d05520b1c1568b5681af26940358a1081ab158c2d88aec80bf017c06b80eb01aa0456277806500d2236a06ac0d500ca03ac02f852711ca0194075805f05b1035606b805f01d6112c06a896307d610941d78bd109e60bac4af40d581aa04241f983f1015a035c02f80eb08960c3c293831912bd03ae07581148403155c07f40eb81d6088c10081430656035402f897307d625d4114859b060103ae06a810907e60fc4110806d015a0c64111820101aa03ac084805f0a120ba2075c2230402017c0754223844201b402f87c901ce088405680d500be01b4084827310fe004c2848952844302b4038806f061e035c02f87c30a4e039c13640d58446017c06a80d70766112c1d8892f00ca0882111c0ad01ae017c06a844b07660fbc1d784f30446019416c84f88447035c02f87c301ce257a06ac0d5022b035c02f843b022a03e612e80f8822b035c02f8143087503e6499806912bd035606b805f01aa12dc1988115040203e425a411589ce0fb44b1806d12f503561f98223065608045e880d508d20fc4175820100be045407582e980262542111c0d700be139c174833101ae017c258822304d90ba627383ef089a01b44b2426d92be01b44b841af9272018c47540d780be035c0d7826d0a4e12a2136c1af00be09b403182d98f46039a136c05f01ae1edc1368109035e028c073850910e6004c264426d80be035c0d78439042e0fbc136806311d60ca43d18bd105c2033407388e484db017c06b81af0872085c1f7893906521edc5e882e1019a039c499421791ba018c49541af835e099406b805f042e124c20e83bb035d085e06b805f05d6039c16487b7070a1f220d7c1af06560b4c13681af06be178407f856915c20cac0ee8bd100be085c17584b4842f06fc59c84db065611bc253817b05d625e410b897685a7107423a426d835e097406ac05f01a9086e3ea80e7130d035606a83ef096225d206ac0d5128906be06b805f09ba12cc02f80d7066212c4111849283230d2c15441238266043206bc52701ad03a60ce806e81af03a409180d7043609b425881af061e02b402f81910632029a136c05f05a6134c26a846907da029a10dc123043612c4136424d85aa05741cc421b87e603a409180d700be135408a83c681d3086c07481230a36035c02f8197041209341f682d88437048c074846907e612c41f840e98246086c02f851b01d10b9618b8a5d053903a616c83eb01d10b66009888085a710d426980670949086e091851b043609b41f7805f01d109b61f983f1061e1382126c01310e9086e091851b01ae017c0cbc01304da21fa091c05f0436065c091421b80be065c2848950832f017c0bac01301d7028c43e40d781ae03ac0ba84b108d2017c10d80a7127d05d607584b102e906563fc80e682eb03ac06b805f02ea14d40c8c95707d625520bac05f07e60f1c3de80e681d7035c02f80eb024704544a840eb81ae017c4a887c701d503fe195807e81af017c06b40f18a3603a6009888281af02b400980d70a361e0c07340d784e621f206ac7b901cd017e00a852700bd032e065806b00da2232065c89300d222ea04ec2ab05c2035a02fc05f013a004425880a31159017e04e805f135a146c28a409d822a0274036806b00be032c06a84690662004420283a9113a06fc24683f881ab035402f83f307d611b423e40d5878e1422065c09d00ce017c1fe40b390d6019445d40a789fe0fc204ec09d0166004445780a3817a09ca04ec05f0166004408a846080f3070419880a280bf0054059805f002201b403481090a01017e00a8011024601e4074809d014e0704198805f01470b3c0c8405f8212104c065805f059a0cc40e0800106b22a74051839c819711a425f40a78022029c03380790831027600880e908d20424053821900ce048c056807908320704198809d1172275c3ff83a2813b146c184878f01960f6c17482e50a061b9c04d809d01221ce43a185eb0cc5033659480cc814f0054059807901d211a408483f109fe276203cc01501d201e400880d500ce004405680a704e606f4234810910ca0cc42468059102d029e23481090432019c21185e30b1206f41d480cb014e03c401382d502ba0b64518809b0dc503c623481090a7a016419885f51035029e1d48109014e009c0ca40a780ce042423483f10a7a01645d78777103e029c18f40d5815a0424059850080f303a40598011085a01e4218806b085501e61e5852d0846178c2c4810908d20fc41f981bd032e0cc4150807b00f211c417c82d505a6093406a835d01fd03a600a852701d203c4008817507e604241e3830882eb138c4eb40f181d2004420540e9802a048c1a6801107ea06ec07480f1015a09cc45682cd083a2c241de40f189ca03a60918011015a14dc07440cb820203c40ba80ca8a6f042429ac3c708930fac27f43f580ce02b41fa83eb08921394139886489cb0424284444980ce042428d83c710c9108600a8448869b005409184210a4e1392179c34d05e60aaa293c41d1625140613988af0f3203aa272c0b3002213944f583a91191139608483f307e2138605683188843))))) (q (q (q (ReplayFast.packedGroup 6 0x96c056821b015f0e744a8409d813a005404e85270952146c110409d80fa122c0ce8051013a02bc1a18057008e2c92057c09d09920ef40d7409d80be0fa422b8527013a02bc1d181ef8a36039c008878a815f01f4245819d008f0d140238b80813b01f424584c90a4e027425440a581121e8a04ec0e705d60a341eb84fb015d01f604e80a5048e017c1f48051013a01f412d80a503de115c1048a1683df07bc123c51b002a004c44241ef848e25da052c07d04b602740f780a483eb004445a41ef851201f207dc0ad042d02964bb89f107520c0203ec09d0732005404e807d07320ea400880a4813b014402f83e908ba115404e825b01f608240f781f50a36004c18c888283eb146c00988d883df25d418c8a1881f7027412d805f07d2117402880fb065206f45e881ef02c227cc17680fd916e00444ad40fb813a096c02f83e908aa0c3c07d80cf815a033a07dc9ef08e625d204ec05f07d2115422e805101f603f4104809d0a36004c1d840fd80a20af410483b281f7017c1f4845508ba01441d7841b057a0f1c07d8329037a136c0fa85e1167103ee07d805f07d211540d7851b002203f21e3c3a3013a0ef619481ee857b0dd415e43af87660ca40f783ae857b0b3420e82bc848f0c6450d41ef80a206f402b81ef0682091a1d9c92900c626a215ec2e505c20af42c78593144e168414e8b1f062d0b9615382ab055a0d0417243b18a4621ba1d7c99700c6244a1d1c90900c6263a07ec3290a4603f21ccc93b00c623b2169c06500d223c2052c87100c6226203ec99500c62442028c0a500fa0144144c0ad04370c3c067c05f042d029603e8051028601f405282b9019e018c10d425d8f16003440b40a5896201f605282d300a201f4052839905120e8c12e84c88747014403e80a504b60e6602f800102320e621cec7c706890e66144895085bb2414031898a85130b74144805f00020464166841d04b614641948b250ba60e6403187c112250e663e0899687270d0c0888b3c85bb0b4c051850a85a7000402f8119970e0462144c25d07ee0a2215ac80906890a2611482f50a1502960288289014a014419582d305b90a2603e82b50726130c1d4801105110e4e028825b05bb01f43f6834513590ad6028832b05a60ad215fc78906890ad6287822885132224031886282eb29241ba8bcc80fb01f4258817484530cac5e842218442018c00988728443004c42f421785d6039c15583e905ee0f5c1ef8b5c82eb00540ba805100fa085c25482cd083a04741148329035e174c2c88375127a018c1104229802a05d4028821705a612a210bc25d06562f4417a818d802621f20bac01500a2096c0ba4149883625e209dc95f00ca239204ec9a300c6248a03ec07d013903a617b82aa813b02740288015014b251420e82cd0b220ddc10b409d80fa0144195801517a20b844a2841d059a28a4524407d81ce2ecc009878880a3029404e805101d204ec02f807c8277017c000813a81d3029404e805100be273c4d78afb056e0514093843d08290296074809d072501f60a482b700fa029415a40e981d2063420e80150959063608e809d057d06161bd82c080fb0524540807d0569038e0a482b7155a038a09ec0110f3104ee405811913e902960528416813b017c06b809c82330b74575813b15ca04a408c818d04ea0a2204ec05f013a019c028813d073223a209ec05f013a019c090806b00a20e740c2813d08fe017c114418580220054431818511f50e76008801510da0614486439987d20c6c57a435d85ea2bea09ec13d01250c660f08a3480a30e641ae839900a2107407484ab095a02b418c439980a2106c074805f00ce048453287b501cd048620e841b14ca249a067c7a701ce23fa028c12100a2033c15f8195072700543e480e686b3108422542bf857e00545898970857f2c4c4f5405182421fbc073812101d2128c24b8989002a26bc1f285950b7e017c24282cd05820afc1bd859f05c20fa453b82a70556115c4e982ad068201444e84121861203a4090806b030a019c58988e500ce2c4c13f412180ce017c09082cd06b210e400a84c486b328bc1bd8a650443244c0d3c01511dd048623f88e481d302741ae80e8822f004c43f40e981d2027408b841b083a284c4cf8b4d014605e4464801313d502f64c880bd06b1045e074809d07260484067c05f00020fa409d8119022e049c11080cf074e069c40085048243017c1f480a306b2017c09085bd144e115400a8493164625f2090c5c70a26048400a843a8243000400a812112fd0e4e04e8b13138d03a6074809d06bb039c5d987ef0f321484009819486b322bc0088952869b004c09a431f802a25c2074c0e9013a017c18f841b083a0fa4509846514090c7e04e831d815a2c4c4b88319802223240c2848081d30274056807101d108a6166822906360fa204ec09d0613017c06b409d813a01b402f8309083610741f4846314150c2604e805f07d201b418d845905520b6450482ad079d027602f809d01af0fa418d81ac813b01ac02f809d01ae106c20e83e908c6269a06bc223013a017c58980d684532a2415440d780d6124c06b81e514662a344d1409d80be088c11483e908c60c6c22c809d12f225d40df838e86030044467422980be0fa4231831b08b208a420d841d101228644e68331037e0034246885c8453) (ReplayFast.packedGroup 6 0x4454c889a8143029c01e80110006001c00288650142205a053c2ed05920dbc17782cb019e026401e80a701720d0c0f28143062e08742ce859b01e2055205cca851221029e542890c80fb026405380b90a36005403e80ad0a2a0fbc288832901c20044204818081730054056851b07d229dc22a851106520bac07040b5807a2a6203ec07d0132029e17584f7058a2f04223830b173101f618780ad032e0054008803d116e01f4542886481430cac0dd8125148d02660508099061e029c27f80a0814f0fac57d8af5056e05141e1841706ca0d3a050c0a101320fac53f80a7068607940c48011002a22dc28d89f306ee11ac0a140a787d629fc00a89ff002222d428d80a713e1028605c8329033a02640fc83f3061e04441a181e501f20e4c53c83130bba00442ce859b0b4a14c45138569002a0a7c0cf82f90372045415680ad05520a9c06983c301420d3c05a83d906c20e343a641158a36226c1f682d504b9044601e8111002a2a644da411186520ac400a84f313e1038e1f680e28133096c04c40b9802a00441ae88b2814f0ddc112841f0222150405c409981320454053844914ed029e0538a7707da145a053c109035229dc1f580a683530fcc53b8209002a137a0c3c52902ee05845c9411594ee0fac1f680a7022a0fb4283411587d60fb4053851b07d600f4001811506560ca400a8007121d045600882b1002a22ca075c0150a29026604c80eb07da0fac0d483eb05d6045415582a7080e100409484a1088103ae04c8187002a27cc00880ea830f1d9c17581af022b061c17580ad01c30c3c16482c505ee0dbc16582a5062a0ab456f859a813303841f683eb03fe029c04c40e183fe1ad401e80e103e20cac194811483e308942d685a50ad20f440d140e181c20ca44f781e105fe0622070c22506f216b407085a50ad2068c0f089ef115a0bd456a82a7068209f204cc0990652125204cc48f013106be1f482a70556127c24d8129081a110204cc2250b5a03842d285690346078444d8099116506a650c82091399065e17682f714a1061e194818681c308941bc80e0830f00544fe411592462a4c57d82b7028a001c08a418185da22da0b5c013114d05a62d2858901790496295852d0aa605a2085c1dd024a042a0b4c567179105860f88181025504960968124828707945dc413b802a27ca090caf705760a8208ac12700920082088c3770b4a165c16140ff86ea2bda07dc5c315ed03e61a1832902222bfa078c5e5147e289c1fd40ef83ca0d0c0c440eb8752234206bc36f05960b92067c32b05da0bbc16482cb06de297c57b40cd8376067c2b480fe81970f7c1ee833b053502e62b481a3013602e204ec0110f010266194816a80fb06ec195816080a30a341ee8293047e061a023c37713e500f601e8309008d00f602380cf0079011e0288099008e0c3c03685270a8a09b2031c31f13d5011e0238527007a017c53880631426106c18e406380be011c5388527007a018c195822905ea046c0768203002225e2023c0470079014602f807d14ca014403181bb007a035c1f4839f063611642c4809d05520ab414f8331071e286204ec41d013902f619580ee813b16242cb85c480fb00f40ce804780c601c41e9403d80fa01b40358047007a1f64073407d808e01f421d803d0a360044065404780a2018c0dd803d008e0e7c2c480ea807b00f4035830f013a10ec00882730195027601e806d00d6018c028805f0376026453280cd03f2027405e88b1033e159c2c3815900a2042402f83e902a60c6c22c82ab0552086421e82ad0e7610bc14e409d925a24ec499893d03c60272066c223007902f60f28168813b107c51e409980be0262023c07d007a011c04e803d008e146c03e811712a5027600a8194808f017c1f4819d008d01f601e814300c500f601e809d00fa004405180ca81670814086407d813a00f402f807d0132120203ec05100c606ec01e809d00be107404c821f017900f604e806304520b8401e82f500f902665c083e90352011a03ec32b019a00444488069117100f6031832b00a206ec03e809905960b5416680ff0376000429785570ad201ec087819f018e05640f0803d109d027604e80b30146045c05e40b3813a124c20e805100c6122421d409d80c603e403180ff00a20a04031407d80a20b6c031c07d00c60c3c033806d089614cc03e806300ce0c3c02f812101e1018e03e809d06b2018c06780b300c6096c04e807d0a8a019423f40b380c601f412d82890275027603e83a9013a112c00880b2813b017c03180ad00fa096c07d82170752004404e40fb80fa018c12d80cf027503c658984f4813b22e4032886880c701f4031809d00fa005408a409d85a60b72031c07d022a0ea4008806300ca0272031c86700c6223204ec06910c101f602f83e900fa0c6c033809d01ae2b5409082d904fd01f604e807d00be0fa40ce80a3008e00542604047970205e41a28047093e1274093844306e60aa204ec07d0a4e12b428d809d032e1352074c01311ad027603e8527095a017c06b87c9068901f6074801500a20274074807d03ca0d0c12d818900ae122c187819d00be03ec1f480f108ae0ad44f940f1808e27ba074c09d015a01f4187805100be096c0d781e3041228d41f4821b01e2115c07482ed0443004c443421b92ea115c4bc41af813a)) (q (ReplayFast.packedGroup 6 0x3c16a87c4801f003c001803d0f89003e00e87c7000200d43bc82950202040c1498009000e1ee43e287a3001e1f0c0e881bb005e1edc02b80c10f920dbc5db402f82060f841ee80c905be1a6a007c0070f461f1400487b917121edc017800f06561f22007c0090f721f1400387a317121edc0178327006a0a4c14b800f043a059c0aa402f806a00bc3bc400f8002001c3d180350ef22e243db80c9001e1f3c22d80090f720c8c1b780b70a76147421440358f8a007e0028035032d007615c800f0f9e0a54080810305260f841ee801f06de007402287d3047208f43e187b706ee1f2419c87a3006e0fbc3dc81d105ae06ec34d80b10dc500de0078a7f0f9d007e20e800f0f9e0b042c785930aca00dc53f801e806f107415c800f0f9e0a54083810305260f841ee8297051a0fac1f787cb0f721f1416b835102b2057401d8778803f0ae400787cf07ae0a541ee828d0d6a1f441f4845b08b21f0c0fb838b1702011458c87bc803b0dbc1bd83750f6e1f240358086801f003c0268782801f00dc2348295052600fc003800f170600e40e9400f807e00dc1938007036e041c08287c5003a007c09682ad151e003a01fc03708d20a5414981db00732e1c0c4403788d20f7c08183dd020a019c3d1803708d20f7c1ee833f007201343c18101031200fc0618b8a80cf022419d8067000e021201bc7c5020604141938331014900d601a803680df01ac02bc385010d00e60838103020a18e430f80730c2d003e5c581888017002c2328a6d001e02e411c8b8907be0a5453882fd0072015c07b80bb08ee12ea02bc1ad030d00e61ef83d7051a0a8c5e08115069d002e00581b90359003e15480ab1602013414a829307ba0a341a0803907ce0fb427481b900ae07740fb834b0942032c26884cf043a08f41b781d700de003a02bc0ab03722c041ee829300720f9c2748341009a0d6c03c819101ee08f41f680570312026207bc4f709a1030e0e086e680af1f0c3e487c50f72015c3e74079809a02ac0dc835b16020f7401c83ed07be0f5c080810307c20d3c3e681eb05ae079c061829b032e03dc03c41e781562c0401c83dd099e0a9c21f81e702a507ae1c18ab081331e3c3c3879901321e420dccb0107ba0a4c01c83e709d20f7c1eb823900160114268838309ee0d3a055c293052e06e4055837117762e1c0b341d783ae1f0a055c1b903d6041c1498297020a00945c38bbb01562d7a007ca4f001d07ae5c081b880730f7c1eb8a770071075e008878e8373041c08281b90049073600a87f483730a540838297020a2efa03cc7f70ff61fd43f5877d0f5201e43eb403994ca0d3a005cb0107c20f7453882d707da0f5c083810305260f7414b8b8904720dc40228167071a00e4135800b03ad06be20e85cc8353119411c81b4832f041c0818005007102ce0dd80b2810f040408180c0801f201c0ce83df052a041c081829307ba0414406833b001e1ebc0ea8ae1037e0cc42b3869d0c72161c150829f00560ab41d2877e801f0f7c1ee833b02060414043800f019501461eb8050831f00443ca418787ae0f741468045022a0e32026c10702020bd4026403585960f841ee8a87006a05640a5c001020e0404082801f003a061c3dc814b009600443c4414b852a0a5c15b814a8313004c0c4403587c20f745438293052e00d20c4c0110f7903de00980f6830f041c082839a80930124012418189720f141b58320825304a40c7812a82ef05cc093819b088905a6221816185e213ea0a7c22d16f505162bc85ab06f9020e0d2806d01de020c062414384ae2e5a078c33501e102361058371011a29b209dc0a30005049622d81b2808f011c4fc899106f627aa023c04706f20dd44c74047808e265a077c46700da0c8a06dc0db01dd045604f874500ed044e08889e113ca0cb4483411182222ccc485411186620cac4fb410b80d202fc13b81b481f3058c0aa40f388ce081a078c459064503be1b081cc81db0b3c16040e58b7229bc17140d382ba043a05cc30d01c9028620e8b1680fb2b2c2948abb014209bc573401780fa096c00b408b83360c1200bc08b007a005c05c8099033a05e45c0812703fa2b6a05cc19d01a6004405c40d382ee2b2c2948003041a07dc143819304ee053c0258113006102e646780ef11a1005e0088016814f0db456d4017811600f400b8795068a022a00bc0ad05e614a40b0800301e6005c025408b84b600440458015115a27c4235803d07260cac542890881170044045847b08ba0fa4056803d05e6000c05385d302fe055c1288153046a00c45b740a7807a000c04c800907e1022e09d831901c2242419580ec80fb01f40538011007a146c00180b90116034c07885d3057d03c60f28343031200f40018009114d034e00488a48173146c05c80f101f20cac07080d281f307941a1807f07260c4c2298557043a16740aa85e502b20da424840f18a3602643cd83448173146c3cf8344814f01f4008803d014e02b405c808b0d6a0fbc15f408b807a000c18780e1011601fc297856901e20eac00488a281e3002443140e1807a2a12053c03d015a02e401e8011014e05a454280d38f020d12067ca8510dd029e2ab856902f2029a05cc00305da0bcc0b082a701e600645d840a782ae054c10e81590216068a050c177170a07ac0c3407d80fa005428d80a1007a) (ReplayFast.packedGroup 6 0x8e09480230062009202bc05f0005002e048805f083600dc41f800b10a20de45298003000e21341958824801700dc02f83e7036608740d8826f01e6007c02e81fb06920834010802f0016215419a80c8806300c40a9400b812220fc02b8267109e0dbc1bc800b10a101ce00a882f02d214e441b405786f6099a01bc05703da00dc0938073006b017c1f3822b006900de02b803700be0f9c0d981e903da05b4115802a806f015c0f481ed034a00dc0aa4169906a0b3441b404987aa0d9c1b180490fc1008615982a7060e00940108129000e2af20b2c05f003d050e00a88348283017c54c40f380be0592064c05f07ce0c8c1f581b3019203ca077c0db028103161b680c4811300ac0bb8173024e02240b440c587920aaa041c0ef00d6027c03b80c50106050a0b2c34b003d053e100810c829b0ddc530409180be0f9c188809081e701b4233832101e6121c1088499030102862c480a0818303040d8414b84260212039c073024d04a602f83e7041e08540d8403582a200d40d940578252017c1f38057074e06c20a0c14f16f207a4015413f81ba22a209ec015031904b6008895e8217255c28d85108167078c059405f80be04b402280a3167e042a096c0a30026042a095c0151261046600a89668217017c02288ab00be032a083c015076d041600888aa820710745964101802a25aa060c0c1036903e620e8784814f0cb405340f7883e1f02068c32d01a103d6118810a80f301a403c40e7845603e2072c0090231032612980c88003117c00040dd8022253202dc05b0ae5024611b8acf0122055206dc1c5039600aa06ac45f0649034656380dc806700cc00140cb802a21ea064c4cd02c9030e0d8809f0183093c0c98129074e00aa033c41f00cd02061788080817f060c56d8279025502e60088966813b119404e4001800202de1a5804d864a0c84155830307820e8402640b188be0d2c1aa40ab86d602ea053c1bf01aa2cda052c03d0005027611c81b3036a082c0ab8155174200da04dc0c101ea0312043c445010e1102019cb49070e16cc11e8033018902661678ac0812f106c126409582f2029c5c0401f87ce007c192408f87ce0694157400b811e002c077409180d206cc5e58036811b119411d8051048902260cd820d0055021e13d84fa810b093c138802a81030b9c0174079846e06d2039c13f028200aa038c45d084d01be19082630649019e1ba8a2c80af06d40d88193049e00aa005c00b01b50146005808c809b002c5e9404580160d12006c00b0019010e00580e6807f002c068403b801605ba01bc00b0a0900d600583e2805f002c14c402b80160762013c329044d007e00582ab07820c0c190805d04bd007620f83750101002e005802f07c20f7400f82de801f0dd45db400b805e00740138389001e0b1c0268383006a1e643c3801700161e3a013c04d001e00443ca800f002200543c58b870f120a4c14b8105032e1ddc167816702ba197c048802a803b00bc013801f001e041c080801c804f062c01d802f001e041c08080370096009c00a87d6804f062c01d8027005e00dc083810100960f5c1ee8391007e010c02283d707ba0e440078105002a1ff43fc8047083e039404b866a808b041c080804b001e0a54146806d08ce0c9400a80510ffa0d2c1bd81fb0e95010e017818b007600dc08381010096010c007403f801e0b3c0214037801e00dc167818e806f003c0c783d707ba0e440078101020a00dc01a878706f61c44048866a806f00dc007403b9712009a015c1070202040c36786710056188a014c50d0b1d009e0808103004e00bc014821d007a02fa014c027005200ec037803e808700543fb403f801e041c08080150fee012c0c7403b807e009c017803b06de003c08381010086011400a80110fe6012c3c74045950a003c00a83df052a041c080829307ba0a5c146833d008a1eac025809c808b003c080810515ee0cac2d285690346025404d86548087003c0838101002a1fe4025813c807f00f4017403b8202040c01e80c08053009c014802f059a00ea00ec0150efa012c00e403b80a2003c00881070202015c02581030eee00ec0ac80668053009c15c803f005e041c0808103020a0b3c02b804503ba01c432486510c2a00a432f814d00ce010c3304071801e02440838101059e015c00781030c5619f4014801100cf041c080804b02061e3c3d0841f0346159c2ca82c106de2e1c0a580c0808b00bc167804480a3003c080810500a1015e14a828d03e601160078101020a0114028c09501361942022c00f0202041437980910ccd00be007802f039900fe1eb810102060f7402285f9017d00e620f8ad2805f003c0838101009600e2013c00f07ae0a4c1ee828d047e01141c8802700222ecc3c84027851a0a4c11f83d707ba01141c8800f004e00445d9878e804f0a34149823f07ae0f74022839102aa014401f8459005e009c1f48293052e2ad201fc28d052608fc1eb83dd008a0e4401f802f9766007c017403f801e041c080803f00221e7400a804b0ff500fe007828d052608fc1eb83dd008a0e44028803f176600443c3403f801e004401f8ab9001e041c0808781009600543d4403f87be0a54081829307ba01c406481bf0662075419f869c807300443c8403780221e8201ac011001d00be007801d80221dda007c0350ef2))) (q (q (ReplayFast.packedGroup 6 0x54005c02f003e01341a3806d0016008c01580a501160542015c06d011e119c060804d068e0a0c0f481ed018a00ac14881cb060a01dc1298487066a014a015c08f0111008e00f802f08ce01b406081e903da002c01a8a7107e204dc015401f805e007c011802f00da0ae407e8a23083e00dc0248b3f102e0b4429c4037805e01b45118467007d008e011809f005d008e017806d144600dc0178467046e091401181150106071c06f80f4806f00bc036808f155600da01fc03f00220494418403f824a205a01bc03f0047119c11b807900460452018c2cf161500be01a80f10062002c01780bf170204e4049402f806a00dc53f805f02ca00bc0458084806f002c0938035806a117c07983e8806b00c400580368063149c4558527167d002e071814107e6002c018801f027d00c604e83f30016118c5808a6500be00d4018834b09ee02ac05d8321066e0ccc1ff80538102110201ac05f12ae253c0de80610aae043c511815d106100c60fa83f30016299458081e5002222cc45580591462057440b402f80be0172012c0650049002e0a0802f1156095400581411152226c0a588b310ee22d457f824b0acd00be12a8141057200d40178049002224fc4a7814b016d00be59f805b15ea0d240178349029601ac018809b018e00444ab88df037a0cc403d852b144616142418830806b002c0a080dc805f0e041a3802e806301ac1a3834901360364017c081005e1144043400b8016014c233806d011e028401a83e880170504233806d0572028c04e809100160d2c06a806f054a0dbc15680f88017028c23381410572024402480ef116e080c166814b07d2061445980590b1e136c00585cb02ba00c2077c14b002202de3df895b0f7625644ab841f06f60b3426d80f9058228ac1ab858f0b260cbc2e585fb006210cc263815b05f6113c27685b68123119c04883e881470504082894e813b226c02dc011127d014e2e48954809f00544a0401982760bd4552817f0032013a019c0151289001e56b80018002028c0978015000e02b4257803312f5001e00080a3025e2d1c0b68003000e04bc0518053000200540218049168e05b423188e9002a02dc51189831076078c08f400180b600040b0818080b700040b08015150a288c410816711c500060b080150002016c02980730086023c4bb405b802a0274000c05300e6058400a81330086016c00080330091000608685550a3e000c0008a23144a20f202dc05302c20054051805b008605e4099810d0aaa147c51184ea813b028c021897080a70054051805302da03bc4b0405380b6027456a82f5069200cc0bf8b8d081e014a04ec0a3013a25820bcc049047a2e32051c05b0146061c0c18179150a005426b88e2830f2a140bc8183002a048451188210306059c542817903060484097801511d1048619580b1076a161c52a81208307010c08c817904ca06065428015008623920bcc015013a05e404e812f0086257c4ae8963059e04cc54288e10656298415083770b1201242ab8b590b6505f611e804882f3288c4194167883a09320b0c0a300b5051600a84d8826b00f408c4131802a25a2097c35d00b5047e0dd8aa1033e05642b381550a5a14fc10e8a471686296a065c01512bd016e0b0805a816306ec265811f1479016e009805b0196010c0588049025e00cc09a412f9446059c02180b100922a142d98159002a217c0b182cf1025016e0098167008602c402484bd0f261e5c46180331192016c542886880b706ec19581450aaa159c086810f026204bc02d41458b0e2954150829f0626051418a405b833e06840ef805a828b0eb41ca835305f205120b3c167008602c4046804882e7017c53b417180be0fa2058c1610026032c009817108c604f4511841d024a05ca00fc0f1003d02ae231834b016202ac1904085869202120bbca23105905c60b880c882e700544094171827a096c1a6413d808604f20b7c32b0652248a0b6c05f14c905a600a895c82cf004c1304163865606ec5484161807a032600980ca80b7090c02d409580be288a024c0c901b60ea40244037812a024c5c08179055200dc06284428097012c5668528806b07b40f48179012600d40444151810205da0a5c4590d8d05060bc8ad081e303cc53b405188ca0fa4078805f00a1019e03382e116562d3a094c2cf1611049e1f88a64824b0b3c5178b431535032606d80c880a308e402881b2803f299411c801f022903c60d480ef80be29c206dc52701850326095898c818711e449940a594f603ba002c005014902ce0b1803a80572ba401540a188ce030a04fc34b0099023e22f80b681170dfc0784085805e02041244075929e004c43d404d88ce01b40264073826602ca030c597014101264988011111d00de206808a804709d4137828b050e008a018c2cd086d00960e78124804308bc015401f88ca08cc04f807704f2023c12c400b801612f401b801f02820084143828b045e008e0b3815080430084018830515ea2bec15b840305ea01d40118025051e072455e40318332054a011c3050056100c011402188860584222401f82fa05c40bf80db00be0f9c00f802103f602140da40218386084c1f88af515f60f0c024834e803f036c02f8115003e02140a58129038600841f88061056e0092005c00b00620054009851b102500c6005809100e5) (ReplayFast.packedGroup 6 0x243a027c00b021600c44f2805310aa0b3c2d1804e80a700144f2404f93ca27dc089814c8063013c4ef802b0062046c484404f801627aa026c011002a00e2010c32d004100e601c88aa809700ac2de4041848200fa01cc0e1007100fe01583e4807300ac43283e500160d7c45740298056231c00588d5007a0f942c38a550052233405e80ce805300ac0058045116600e41f2859511b2231c46a803d06ea05d4076802910dd00e60048001005d00ae20d8039008600ac20e803313e500ae02180390752080c008802a8077017c50f8b8c8073010c0288006806700640194037883a13c200ec9ef13fa007442a403594462142010c1c100a900260218007016a002402b80350042039c01d80c88043039c0a9815702be008201ac1c3028d00ce00980348063168c003400d85720032017c02f10ea0114075402f8026011402d402d86de0ddc0be8070805710740a4402995262072011c2b9000d007e0218006802f040c0244003857206740014007800e005c022804c802f0034003801700462a640068007002e007c011c03d020d007e003800d0046007c0b482cf01ee00a4000804e8053004c00c88c08047007c51188571086000442d8a85083e0dd407d8826803f002c5018a23001626e40008a0d083e00c442c400d8032001c022813e800f000c00681351532001a006c003000e042454c805f007a01e2003c007001a000c019400d8006005c061800700ee003401e8a23155e007c011802904ca248457a834111ca07843b3816f153e248a014c2651249008e0008133029e20ac04b8926803f2abc0f1801f004603341ae801310d1008e0f180cd1241007e0398013003221a2006c0030232001e00380170006030c557804513be26b41328908800f000c005804513d5000e001803d1532008c001800d000e007c5578029083e00ac20f801902d500ae09081a680532abc01e8a2307ca161c52a802900560b3c07b8063054100ae41180ff109100a61f280b1002a04a44104023800600f454c800b000600f40068a23000e007c0118aaf0052107c50e835d01d100a61f2803d023a04a403040238016000c01e800d1446001c00f8aaf0046107c00c80e88047002c1f285c70b0e155c04c8847024620b2006c003002e036a003c003007a2a6400f8001002a004c00c88748007000c015801f000e0034011802f0052050a011c1090059003604a800c800f000c00f800700d6040457a8afb06820b8401c802e800f000c015801f000e008c01b8aaf0b8e155c01f89c50052211201fc13301622f0c4144037955600544a18133002a132c4714023801626f45078133083e2abc2e383cd1239001e20f802e800700ac00f80370006001c0718100800f000408e800b00a626fc57a8b01155e29dc1a089c1077223f2001c0070012000c0b9841d148600542b2896d00de004c011402d828a00b2003c0010016001c55788fd14ee00044e180a714fe270201bc01f00be2a6401f402d80162a644de402b803e005c095402985a203da00fc02b007a0114016801f0052288c01b8a77155e010201bc00b007a288c4288a77059e2abc00189f91216002420f804b135d00a6005803d002e264453b8a23132e016441f401f805600f4022802d006e288c00f802901c201ec02e8af515f60d04170807d059e00e4520891280fb20945988a4080bb24344fd885306560dd402e407b807a000c0048a230b662d340ac807b15ea0adc57d8b01087a104203dc90d10a626c416781628053002c01e8a2310a227d416780e315f60b840148a2113f100a60058a7f0051007e01e8a2300f62a1400f8041800600240208059122609944db40418082210200fc07b007a16cc00181590012002c53f8111003e01fc12085570bc2043c4da817b136501ee005803d14462144001800902ce26ba01bc045002e00da015c045005a005c4c6802b155e241c53b89e90016278435a89e5022606fc134402b808a005c4c6802d13ce002c4f08aaf00f626ac20e894f14860d0c0f285a100562d3c2e989e880f72abc48389e70016278403d89e315ea2bec1a082e100fa00e44f4407d94fe27941428b0280f7241c03d89e9083e0eea03dc9070376002c53f89e5022601ea031c32b1205016620f801d86ea0b3c5418b1f003900b600c802c80830994412402d80be0114293802d153226aa016ca2316622134455815d150a241c1da851f0b2a00b402081ae809706ec584855501a5006e02289ae802f005c025804d0096005c500803d015a016400d88b880b3012c096801780fa018c02c8017009600640c6407d80c6012c08c406380b2012c0318017015d018e02589df00fa018a03dc281072d01e64ef80e51375018e05c88c280b3012c005805900c501de005831e80b3002c1d488c9002225c2014c9af13ee21440de815d005206ba025c01900b1006e00185291596012c00d80a9055101be5228b37043a06dc0ab8155028e02ca035c00b02610186005884710a202c40bb405d859e298202cc5270206002c1df88c480a7278400089bc809b032c4eb403f80022c52015c9e51466241a005c0190015007e00f81bb005500de293898c8017002c0218037008a22b4005813c806f0044021800b008a0ba201ac015110d00be00a896e805706fc4d9401f91f606f4487400b8016007c011c52710f5002e009800a803f)) (q (ReplayFast.packedGroup 4 0x34018800106ea003c0138023004a0012000c00d00620084001800b003600444c88051008e00040148037121500460058953046e00445c68038801b002c006804503290006000803480530004542402180022a62006c045001200fc0258a2714aa02f400680390022000454288de803b27a400589f90082000400589f906562a14489400d85da2acc06b82ee8013253c00c804c800300740228001006207bc00440018002003400ec01500130004003803d0a36011403a4001805a0074036803b0002008408b4001801200b4000801d00760882010c03d003a067427e817108b6002400e80690052008449c4029801205c40d5815502b2116c016803b06f20344014400980560024016c01d008a00f44a7402b807600ba00ec015003a0114015401d803a116c0b8401d802a011400e803d00ca241c034898d00da044c029804f06f20d0c4f4817313cd00a60098028805701b401e89e08007002c00189d8800b002c48588df000a2444001890500560152002c2b90016242c00288250c12016401689128057002c48582b906ee0dd4024808d1225009e015802680ab00ac564405380562962027c02b0bcd008e085803100460076015800b13ee013c4c9808d0216014c00e89e480a7013c4c9808d13fa002c4fb8069021600c454989e502ea) (q (ReplayFast.packedGroup 1 0x19c46140058016000400c834c8007149c0008013002a010c00c887c8003011400680310002005c001800d000d000e0068031001208dc046801d059a) (ReplayFast.packedGroup 0 0xf803f14aa001402180190002014400180130066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18759 : (runProg 6 (evenMask 217) (s18759,get4 s18759 0) p18759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h98 h99 h115 h117 h118 h119
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s18759 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z6506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1425 32),(R Z7689 u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2666,Z3877⟩,⟨⟨Z503,(R Z7062 u75 75),Z503,Z503⟩,(R u32 Z1631 32),Z2989,Z5066⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7208,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2058 112),(R u48 (R u32 Z3283 32) 48),Z5261⟩,⟨⟨Z1191,(R Z7385 u75 75),Z1191,Z1191⟩,Z2328,Z3632,Z6102⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),(R Z6901 u75 75),(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,Z1479,(R u54 Z2736 54),Z4763⟩,⟨⟨(R Z535 u9 9),Z7088,(R Z535 u9 9),(R Z535 u9 9)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3044,Z5125⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7266,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R Z2133 u97 97),Z3380,Z5304⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7462,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2375 112),Z3703,Z6166⟩⟩,⟨⟨⟨(R u3 Z307 3),Z6946,(R u3 Z307 3),(R u3 Z307 3)⟩,(R u32 Z1520 32),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4873⟩,⟨⟨(R Z666 u69 69),Z7127,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1896 u5 5) u33 33),Z3109,Z5183⟩,⟨⟨(R u68 Z1023 68),(R Z7309 u75 75),(R u68 Z1023 68),(R u68 Z1023 68)⟩,Z2189,Z3449,Z5630⟩,⟨⟨Z1327,(R Z7528 u98 98),Z1327,Z1327⟩,(R u112 Z2429 112),Z3769,(R Z6244 u75 75)⟩⟩,⟨⟨⟨Z403,Z7038,Z403,Z403⟩,(R u32 Z1575 32),(R u113 Z2934 113),Z4970⟩,⟨⟨Z735,(R Z7177 u75 75),Z735,Z735⟩,Z1977,(R u54 Z3175 54),Z5236⟩,⟨⟨(R u85 Z1124 85),(R Z7346 u75 75),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2269 112),Z3536,Z5743⟩,⟨⟨Z1374,(R Z7590 u98 98),Z1374,Z1374⟩,(R u112 Z2485 112),Z3848,Z6324⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6626,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1432 32),Z7709,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2671,Z3881⟩,⟨⟨Z508,Z7068,Z508,Z508⟩,(R u96 Z1644 96),Z2998,Z5070⟩,⟨⟨Z883,Z7219,Z883,Z883⟩,(R u112 Z2067 112),(R u112 (R u96 Z3309 96) 112),Z5265⟩,⟨⟨(R u32 Z1218 32),Z7404,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2341,Z3641,Z6114⟩⟩,⟨⟨⟨Z261,(R Z6907 u98 98),Z261,Z261⟩,(R Z1490 u21 21),(R u54 Z2744 54),Z4773⟩,⟨⟨(R Z591 u4 4),Z7096,(R Z591 u4 4),(R Z591 u4 4)⟩,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z3054,Z5141⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7291,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2144,Z3399,Z5308⟩,⟨⟨Z1296,Z7487,Z1296,Z1296⟩,(R u112 Z2385 112),Z3724,Z6182⟩⟩,⟨⟨⟨Z336,Z6958,Z336,Z336⟩,(R u32 Z1531 32),Z2840,Z4912⟩,⟨⟨Z676,Z7145,Z676,Z676⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z3130 u57 57),Z5197⟩,⟨⟨(R u68 Z1031 68),(R Z7314 u75 75),(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R u99 Z2226 99),Z3455,Z5658⟩,⟨⟨Z1339,Z7540,Z1339,Z1339⟩,(R u112 Z2435 112),Z3794,(R Z6266 u75 75)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z7045,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1580 32),Z2946,Z5007⟩,⟨⟨Z739,(R Z7182 u75 75),Z739,Z739⟩,(R u99 Z2014 99),(R Z3210 u118 118),Z5242⟩,⟨⟨Z1148,(R (R Z7355 u75 75) u98 98),Z1148,Z1148⟩,(R u112 Z2279 112),Z3561,Z5809⟩,⟨⟨Z1388,(R Z7596 u98 98),Z1388,Z1388⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z3858,Z6346⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z6884,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1446 96),Z7801,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2675 u115 115),Z3885⟩,⟨⟨(R u3 Z517 3),Z7074,(R u3 Z517 3),(R u3 Z517 3)⟩,(R u96 Z1649 96),(R (R Z3023 u51 51) u57 57),Z5097⟩,⟨⟨Z920,Z7225,Z920,Z920⟩,(R (R Z2105 u9 9) u33 33),Z3326,Z5280⟩,⟨⟨(R u96 Z1235 96),Z7416,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2345,Z3665,(R Z6130 u98 98)⟩⟩,⟨⟨⟨Z285,(R Z6919 u75 75),Z285,Z285⟩,Z1504,(R u54 Z2754 54),Z4780⟩,⟨⟨Z622,Z7101,Z622,Z622⟩,(R u99 Z1850 99),Z3077,Z5145⟩,⟨⟨Z991,(R (R Z7297 u75 75) u98 98),Z991,Z991⟩,Z2156,Z3424,Z5459⟩,⟨⟨(R Z1304 u81 81),Z7495,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u48 Z2404 48),Z3759,Z6210⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6964,(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1547 96),(R u119 Z2872 119),Z4928⟩,⟨⟨Z680,Z7151,Z680,Z680⟩,(R u54 Z1934 54),(R Z3153 u117 117),Z5217⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z7324 u75 75),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R u48 Z2243 48),Z3488,Z5712⟩,⟨⟨Z1354,Z7549,Z1354,Z1354⟩,(R u48 Z2466 48),Z3817,(R Z6286 u75 75)⟩⟩,⟨⟨⟨Z459,Z7051,Z459,Z459⟩,(R u96 Z1600 96),(R (R Z2971 u50 50) u57 57),Z5058⟩,⟨⟨(R Z771 u75 75),Z7189,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u119 (R u99 Z2020 99) 119),Z3234,Z5247⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R Z7370 u75 75),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2305,Z3613,Z5887⟩,⟨⟨Z1404,Z7610,Z1404,Z1404⟩,(R (R Z2574 u98 98) u118 118),Z3863,Z6390⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z6890,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u96 Z1457 96),Z7816,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2679 u115 115),Z4751⟩,⟨⟨Z522,Z7080,Z522,Z522⟩,(R u96 Z1658 96),Z3035,Z5116⟩,⟨⟨(R Z933 u81 81),Z7245,(R Z933 u81 81),(R Z933 u81 81)⟩,Z2110,Z3337,Z5290⟩,⟨⟨(R u96 Z1242 96),Z7436,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2352 48),Z3688,Z6142⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6925 u75 75),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1510 85),(R u119 Z2821 119),Z4831⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7120,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1871,Z3103,Z5163⟩,⟨⟨Z1017,(R Z7304 u75 75),Z1017,Z1017⟩,Z2172,Z3439,Z5591⟩,⟨⟨Z1311,Z7515,Z1311,Z1311⟩,(R u48 Z2409 48),Z3763,(R Z6238 u75 75)⟩⟩,⟨⟨⟨Z377,Z6985,Z377,Z377⟩,(R u96 Z1558 96),(R u113 Z2927 113),Z4933⟩,⟨⟨Z704,Z7171,Z704,Z704⟩,(R (R Z1973 u98 98) u118 118),Z3158,Z5230⟩,⟨⟨Z1095,(R Z7330 u75 75),Z1095,Z1095⟩,(R u48 Z2254 48),Z3506,Z5724⟩,⟨⟨Z1358,Z7581,Z1358,Z1358⟩,(R u112 Z2477 112),Z3831,Z6306⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z7057 u75 75),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u96 Z1605 96),Z2984,Z5062⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7199,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2041 48),(R u119 Z3252 119),Z5256⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R Z7376 u75 75),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,Z2314,Z3617,(R Z6038 u75 75)⟩,⟨⟨(R Z1410 u75 75),Z7617,(R Z1410 u75 75),(R Z1410 u75 75)⟩,Z2647,Z3869,Z6422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z6510,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1426 32),(R Z7690 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2667,Z3878⟩,⟨⟨Z504,(R Z7065 u75 75),Z504,Z504⟩,(R u32 Z1636 32),Z2990,Z5067⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7214,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2061 112),(R u48 (R u32 Z3284 32) 48),Z5262⟩,⟨⟨(R u119 Z1192 119),(R Z7386 u75 75),(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2338,Z3635,(R Z6106 u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z6903,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,Z1482,(R u54 Z2738 54),Z4769⟩,⟨⟨Z565,Z7092,Z565,Z565⟩,(R u99 Z1796 99),(R Z3046 u115 115),Z5127⟩,⟨⟨Z967,Z7269,Z967,Z967⟩,(R Z2134 u97 97),Z3394,Z5305⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7465,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2376 112),Z3704,(R Z6170 u75 75)⟩⟩,⟨⟨⟨Z308,Z6948,Z308,Z308⟩,(R u32 Z1521 32),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4874⟩,⟨⟨(R Z668 u69 69),(R Z7129 u98 98),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1897 u5 5) u33 33),Z3115,Z5184⟩,⟨⟨Z1024,(R (R Z7310 u75 75) u98 98),Z1024,Z1024⟩,Z2205,Z3451,Z5632⟩,⟨⟨Z1335,(R Z7529 u98 98),Z1335,Z1335⟩,(R u112 Z2432 112),Z3771,(R Z6250 u75 75)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7039,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1576 32),(R u113 Z2936 113),Z4984⟩,⟨⟨Z736,(R (R Z7178 u75 75) u98 98),Z736,Z736⟩,(R (R Z2002 u35 35) u55 55),(R u54 Z3176 54),Z5238⟩,⟨⟨(R u85 Z1126 85),(R Z7347 u75 75),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2273 112),Z3553,Z5744⟩,⟨⟨Z1375,(R Z7591 u98 98),Z1375,Z1375⟩,(R u112 Z2487 112),Z3849,Z6326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6630,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1440 96),Z7711,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2672,Z3882⟩,⟨⟨Z509,Z7069,Z509,Z509⟩,(R u96 Z1645 96),Z2999,Z5071⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7220,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2070 112),(R u112 (R u96 Z3310 96) 112),Z5266⟩,⟨⟨(R u32 Z1221 32),Z7412,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2342,Z3654,Z6118⟩⟩,⟨⟨⟨Z262,Z6909,Z262,Z262⟩,(R u85 Z1497 85),(R u54 Z2748 54),Z4775⟩,⟨⟨(R Z614 u75 75),(R Z7097 u98 98),(R Z614 u75 75),(R Z614 u75 75)⟩,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z3055,Z5142⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7293 u75 75),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2145,Z3417,Z5310⟩,⟨⟨Z1299,(R Z7491 u98 98),Z1299,Z1299⟩,(R u112 Z2387 112),Z3735,Z6184⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6960,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1532 32),(R u54 Z2852 54),Z4916⟩,⟨⟨Z677,Z7146,Z677,Z677⟩,Z1924,Z3132,Z5203⟩,⟨⟨Z1037,(R Z7317 u75 75),Z1037,Z1037⟩,(R u99 Z2229 99),Z3456,Z5675⟩,⟨⟨Z1340,Z7543,Z1340,Z1340⟩,(R u48 Z2457 48),Z3810,(R Z6270 u75 75)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7046,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1581 32),Z2958,Z5024⟩,⟨⟨Z740,(R Z7185 u75 75),Z740,Z740⟩,(R u119 (R u99 Z2015 99) 119),Z3211,Z5243⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R (R Z7356 u75 75) u98 98),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u112 Z2280 112),Z3572,Z5810⟩,⟨⟨Z1395,Z7605,Z1395,Z1395⟩,(R u113 Z2550 113),Z3860,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6885 u75 75),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1450 96),Z7802,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2676 u115 115),Z3886⟩,⟨⟨Z518,Z7075,Z518,Z518⟩,(R u96 Z1650 96),Z3026,Z5103⟩,⟨⟨Z921,Z7226,Z921,Z921⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3328,Z5287⟩,⟨⟨(R u96 Z1236 96),Z7420,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2349 48),Z3666,Z6137⟩⟩,⟨⟨⟨Z290,(R Z6921 u75 75),Z290,Z290⟩,Z1505,(R u54 (R Z2755 u50 50) 54),Z4781⟩,⟨⟨Z628,Z7104,Z628,Z628⟩,(R u99 (R u68 Z1851 68) 99),Z3078,Z5146⟩,⟨⟨Z993,(R Z7299 u75 75),Z993,Z993⟩,Z2166,Z3434,Z5537⟩,⟨⟨(R Z1305 u81 81),Z7498,(R Z1305 u81 81),(R Z1305 u81 81)⟩,(R u48 Z2405 48),Z3760,Z6222⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6965,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1549 96),(R Z2892 u118 118),Z4929⟩,⟨⟨Z694,Z7152,Z694,Z694⟩,(R u54 Z1941 54),(R Z3155 u117 117),Z5222⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z7325 u75 75),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2247 48),Z3493,Z5720⟩,⟨⟨Z1355,Z7550,Z1355,Z1355⟩,(R u48 Z2471 48),Z3823,(R Z6290 u75 75)⟩⟩,⟨⟨⟨Z471,(R Z7053 u75 75),Z471,Z471⟩,(R u96 Z1601 96),Z2978,Z5059⟩,⟨⟨(R Z773 u75 75),Z7191,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u99 Z2021 99),(R Z3235 u55 55),Z5249⟩,⟨⟨(R u119 Z1181 119),(R Z7371 u75 75),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2311,Z3614,Z5895⟩,⟨⟨(R Z1407 u75 75),Z7611,(R Z1407 u75 75),(R Z1407 u75 75)⟩,Z2628,Z3864,Z6406⟩⟩⟩,⟨⟨⟨⟨(R u68 Z183 68),Z6893,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u96 Z1458 96),Z7817,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u54 (R u49 Z2686 49) 54),Z4757⟩,⟨⟨(R u3 Z529 3),Z7082,(R u3 Z529 3),(R u3 Z529 3)⟩,(R (R Z1733 u33 33) u50 50),Z3037,Z5118⟩,⟨⟨(R Z934 u81 81),Z7247,(R Z934 u81 81),(R Z934 u81 81)⟩,Z2125,Z3339,Z5293⟩,⟨⟨(R u96 Z1245 96),Z7438,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2360 48),Z3697,Z6146⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6926 u75 75),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1511,(R u119 Z2822 119),Z4836⟩,⟨⟨Z651,Z7121,Z651,Z651⟩,Z1879,Z3104,Z5167⟩,⟨⟨(R u68 Z1018 68),(R Z7305 u75 75),(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R Z2183 u98 98),Z3441,Z5594⟩,⟨⟨Z1315,(R Z7523 u98 98),Z1315,Z1315⟩,(R u48 Z2410 48),Z3764,(R Z6241 u75 75)⟩⟩,⟨⟨⟨(R Z378 u4 4),Z6991,(R Z378 u4 4),(R Z378 u4 4)⟩,(R u96 Z1559 96),(R u113 Z2928 113),Z4934⟩,⟨⟨Z715,(R Z7173 u75 75),Z715,Z715⟩,(R Z1974 u118 118),(R u54 Z3163 54),Z5231⟩,⟨⟨(R u54 Z1108 54),(R Z7331 u75 75),(R u54 Z1108 54),(R u54 Z1108 54)⟩,(R u48 Z2255 48),Z3510,Z5727⟩,⟨⟨Z1359,Z7582,Z1359,Z1359⟩,(R u112 Z2478 112),Z3832,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7058 u75 75) u98 98),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1607 96),Z2985,Z5063⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7202,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2047 48),Z3260,Z5258⟩,⟨⟨(R u85 Z1188 85),(R Z7377 u75 75),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2315,Z3618,Z6042⟩,⟨⟨(R Z1411 u75 75),Z7622,(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2648,Z3870,Z6438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6522,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1430 32),Z7705,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2668,Z3879⟩,⟨⟨Z506,(R Z7066 u75 75),Z506,Z506⟩,(R u32 Z1642 32),Z2991,Z5068⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7216,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2064 112),(R u112 (R u96 Z3300 96) 112),Z5263⟩,⟨⟨(R u119 Z1193 119),Z7398,(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2339,Z3637,(R Z6108 u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z6904,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,Z1485,(R u54 Z2742 54),Z4770⟩,⟨⟨Z588,Z7093,Z588,Z588⟩,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z3047 u115 115),Z5133⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7270,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R Z2135 u97 97),Z3395,Z5306⟩,⟨⟨Z1281,Z7466,Z1281,Z1281⟩,(R u112 Z2377 112),Z3706,Z6174⟩⟩,⟨⟨⟨Z309,(R Z6949 u98 98),Z309,Z309⟩,(R u32 Z1522 32),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4904⟩,⟨⟨(R Z669 u69 69),(R Z7130 u98 98),(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3121,Z5185⟩,⟨⟨(R u68 Z1025 68),(R Z7312 u75 75),(R u68 Z1025 68),(R u68 Z1025 68)⟩,Z2212,Z3452,Z5636⟩,⟨⟨Z1337,(R Z7530 u98 98),Z1337,Z1337⟩,(R u112 Z2433 112),Z3773,(R (R Z6254 u75 75) u98 98)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z7040,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1578 32),(R u113 Z2937 113),Z4989⟩,⟨⟨Z737,(R Z7180 u75 75),Z737,Z737⟩,(R u99 Z2004 99),Z3181,Z5239⟩,⟨⟨(R u85 Z1127 85),(R Z7350 u75 75),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2274 112),Z3559,Z5745⟩,⟨⟨Z1376,(R Z7594 u98 98),Z1376,Z1376⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3852,Z6338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1444 96),Z7717,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2673,Z3883⟩,⟨⟨Z510,Z7071,Z510,Z510⟩,(R u96 Z1646 96),(R (R Z3020 u51 51) u57 57),Z5072⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7221,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 Z2073 112),Z3318,Z5267⟩,⟨⟨(R u96 Z1229 96),(R Z7413 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2343,Z3660,Z6120⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6910,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1499,(R u54 Z2749 54),Z4776⟩,⟨⟨Z618,Z7099,Z618,Z618⟩,Z1818,Z3056,Z5143⟩,⟨⟨Z989,(R Z7294 u75 75),Z989,Z989⟩,Z2146,Z3418,Z5312⟩,⟨⟨(R Z1301 u81 81),Z7493,(R Z1301 u81 81),(R Z1301 u81 81)⟩,(R u48 Z2402 48),Z3756,Z6190⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6961 u98 98),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u32 Z1535 32),(R u54 Z2853 54),Z4923⟩,⟨⟨Z678,Z7149,Z678,Z678⟩,(R u54 Z1930 54),Z3141,Z5211⟩,⟨⟨(R u85 Z1070 85),(R Z7321 u75 75),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u99 Z2232 99),Z3460,Z5688⟩,⟨⟨Z1341,Z7545,Z1341,Z1341⟩,(R u48 Z2458 48),Z3813,(R Z6272 u75 75)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z7047,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1582 32),Z2959,Z5027⟩,⟨⟨Z748,(R Z7186 u75 75),Z748,Z748⟩,(R u99 Z2016 99),Z3223,Z5244⟩,⟨⟨(R u85 Z1175 85),(R (R Z7360 u75 75) u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2287 112),Z3589,Z5814⟩,⟨⟨Z1397,Z7606,Z1397,Z1397⟩,(R u113 Z2552 113),Z3861,Z6370⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z6887,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1451 96),Z7805,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2677 u115 115),Z4742⟩,⟨⟨(R u3 Z520 3),Z7076,(R u3 Z520 3),(R u3 Z520 3)⟩,(R u96 Z1653 96),Z3031,Z5104⟩,⟨⟨Z922,Z7240,Z922,Z922⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3333,Z5288⟩,⟨⟨(R u96 Z1238 96),Z7421,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2350 48),Z3668,Z6138⟩⟩,⟨⟨⟨Z292,(R (R Z6922 u75 75) u98 98),Z292,Z292⟩,(R u85 Z1507 85),(R u54 (R Z2757 u50 50) 54),Z4782⟩,⟨⟨Z634,Z7105,Z634,Z634⟩,(R u99 Z1852 99),Z3080,Z5147⟩,⟨⟨(R Z1015 u4 4),(R Z7300 u75 75),(R Z1015 u4 4),(R Z1015 u4 4)⟩,Z2168,Z3436,Z5540⟩,⟨⟨(R Z1306 u81 81),Z7499,(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R u48 Z2407 48),Z3761,Z6230⟩⟩,⟨⟨⟨Z357,Z6968,Z357,Z357⟩,(R u96 Z1556 96),(R u113 Z2921 113),Z4930⟩,⟨⟨Z695,Z7155,Z695,Z695⟩,(R u54 Z1943 54),(R Z3156 u117 117),Z5224⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z7326 u75 75),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2249 48),Z3495,Z5722⟩,⟨⟨Z1356,Z7551,Z1356,Z1356⟩,(R u112 Z2473 112),Z3829,Z6294⟩⟩,⟨⟨⟨Z472,(R Z7054 u75 75),Z472,Z472⟩,(R u96 Z1603 96),Z2979,Z5060⟩,⟨⟨(R Z775 u75 75),Z7194,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u119 (R u99 Z2022 99) 119),(R Z3236 u55 55),Z5253⟩,⟨⟨(R u85 Z1185 85),(R Z7374 u75 75),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2312,Z3615,Z5951⟩,⟨⟨Z1408,Z7612,Z1408,Z1408⟩,Z2645,Z3866,(R Z6410 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z6898,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1466,Z7822,Z1466,Z1466⟩,(R u54 (R u49 Z2687 49) 54),Z4759⟩,⟨⟨(R u3 Z530 3),Z7084,(R u3 Z530 3),(R u3 Z530 3)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3038,Z5120⟩,⟨⟨Z936,(R Z7250 u98 98),Z936,Z936⟩,Z2128,Z3372,Z5298⟩,⟨⟨Z1254,Z7441,Z1254,Z1254⟩,(R u48 Z2361 48),Z3699,Z6158⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6930 u75 75),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1512 85),(R u119 Z2823 119),Z4850⟩,⟨⟨Z656,Z7122,Z656,Z656⟩,(R Z1892 u33 33),Z3105,Z5173⟩,⟨⟨Z1019,(R Z7306 u75 75),Z1019,Z1019⟩,(R Z2184 u98 98),Z3445,Z5603⟩,⟨⟨Z1316,(R Z7524 u98 98),Z1316,Z1316⟩,(R u48 Z2411 48),Z3765,(R Z6242 u75 75)⟩⟩,⟨⟨⟨(R Z379 u4 4),Z7015,(R Z379 u4 4),(R Z379 u4 4)⟩,(R u32 Z1573 32),(R u113 Z2930 113),Z4935⟩,⟨⟨Z720,(R Z7174 u75 75),Z720,Z720⟩,(R (R Z1975 u98 98) u118 118),Z3165,Z5232⟩,⟨⟨(R u54 Z1114 54),(R (R Z7343 u75 75) u98 98),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u48 Z2260 48),Z3512,Z5733⟩,⟨⟨Z1360,Z7585,Z1360,Z1360⟩,(R u112 Z2480 112),Z3842,Z6318⟩⟩,⟨⟨⟨Z488,(R Z7060 u75 75),Z488,Z488⟩,(R u32 Z1628 32),Z2987,Z5064⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7205 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2048 48),(R u48 (R u32 Z3274 32) 48),Z5259⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R Z7380 u75 75),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,Z2319,Z3619,Z6050⟩,⟨⟨(R Z1412 u75 75),Z7631,(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R (R Z2652 u50 50) u51 51),Z3874,Z6446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z6542 u98 98),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1431 32),Z7706,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2670,Z3880⟩,⟨⟨Z507,(R Z7067 u75 75),Z507,Z507⟩,(R u96 Z1643 96),Z2995,Z5069⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7217 u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2065 112),(R u112 (R u96 Z3306 96) 112),Z5264⟩,⟨⟨(R u32 Z1209 32),Z7403,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2340,Z3639,Z6110⟩⟩,⟨⟨⟨Z247,Z6906,Z247,Z247⟩,(R Z1488 u21 21),(R u54 Z2743 54),Z4771⟩,⟨⟨(R Z590 u4 4),Z7094,(R Z590 u4 4),(R Z590 u4 4)⟩,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z3052,Z5140⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7271,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2136,Z3397,Z5307⟩,⟨⟨Z1290,Z7467,Z1290,Z1290⟩,(R u112 Z2378 112),Z3719,Z6178⟩⟩,⟨⟨⟨Z310,Z6952,Z310,Z310⟩,(R u32 Z1523 32),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4910⟩,⟨⟨Z671,(R Z7134 u98 98),Z671,Z671⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z3126 u57 57),Z5186⟩,⟨⟨(R u68 Z1029 68),(R Z7313 u75 75),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u99 Z2217 99),Z3454,Z5645⟩,⟨⟨Z1338,Z7539,Z1338,Z1338⟩,(R u112 Z2434 112),Z3774,(R Z6262 u75 75)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z7042,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1579 32),(R u113 Z2939 113),Z4993⟩,⟨⟨Z738,(R Z7181 u75 75),Z738,Z738⟩,(R u119 (R u99 Z2009 99) 119),(R Z3208 u118 118),Z5240⟩,⟨⟨(R Z1147 u118 118),(R (R Z7354 u75 75) u98 98),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2275 112),Z3560,Z5746⟩,⟨⟨Z1383,(R Z7595 u98 98),Z1383,Z1383⟩,(R u113 Z2508 113),Z3854,Z6342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1445 96),(R Z7753 u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2674,Z3884⟩,⟨⟨Z511,(R Z7072 u98 98),Z511,Z511⟩,(R u96 Z1648 96),(R (R Z3021 u51 51) u57 57),Z5083⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7224,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2083,Z3322,Z5272⟩,⟨⟨(R u96 Z1232 96),Z7415,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2344,Z3661,Z6126⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6917 u75 75),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u85 Z1503 85),(R u54 Z2750 54),Z4779⟩,⟨⟨Z621,Z7100,Z621,Z621⟩,(R (R Z1843 u4 4) u35 35),Z3075,Z5144⟩,⟨⟨Z990,(R Z7296 u75 75),Z990,Z990⟩,Z2153,Z3420,Z5368⟩,⟨⟨(R Z1302 u81 81),Z7494,(R Z1302 u81 81),(R Z1302 u81 81)⟩,(R u48 Z2403 48),Z3758,Z6206⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6963,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1546 96),(R Z2865 u55 55),Z4926⟩,⟨⟨Z679,Z7150,Z679,Z679⟩,Z1931,(R Z3152 u117 117),Z5213⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7322 u75 75) u98 98),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R Z2238 u75 75),Z3465,Z5701⟩,⟨⟨Z1343,Z7546,Z1343,Z1343⟩,(R u48 Z2461 48),Z3816,(R Z6282 u75 75)⟩⟩,⟨⟨⟨(R Z455 u75 75),Z7050,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u96 Z1599 96),(R (R Z2970 u50 50) u57 57),Z5057⟩,⟨⟨Z749,(R Z7187 u75 75),Z749,Z749⟩,(R u119 Z2019 119),(R Z3233 u55 55),Z5245⟩,⟨⟨(R u85 Z1177 85),(R (R Z7361 u75 75) u98 98),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2295,Z3595,Z5883⟩,⟨⟨Z1401,Z7609,Z1401,Z1401⟩,(R u113 Z2557 113),Z3862,Z6374⟩⟩⟩,⟨⟨⟨⟨(R u68 Z179 68),Z6888,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u96 Z1452 96),Z7815,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2678 u115 115),Z4744⟩,⟨⟨(R u3 Z521 3),Z7079,(R u3 Z521 3),(R u3 Z521 3)⟩,(R u96 Z1655 96),Z3032,Z5110⟩,⟨⟨(R Z932 u81 81),Z7242,(R Z932 u81 81),(R Z932 u81 81)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3335,Z5289⟩,⟨⟨(R u96 Z1241 96),Z7422,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2351 48),Z3670,Z6139⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6924 u75 75),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1509 85),(R u54 (R Z2759 u50 50) 54),Z4829⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7106,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u99 (R u68 Z1854 68) 99),Z3101,Z5160⟩,⟨⟨Z1016,(R Z7301 u75 75),Z1016,Z1016⟩,Z2169,Z3437,Z5541⟩,⟨⟨Z1307,Z7500,Z1307,Z1307⟩,(R u48 Z2408 48),Z3762,(R Z6234 u75 75)⟩⟩,⟨⟨⟨(R Z375 u4 4),(R Z6982 u98 98),(R Z375 u4 4),(R Z375 u4 4)⟩,(R u96 Z1557 96),(R u113 Z2924 113),Z4932⟩,⟨⟨Z697,Z7157,Z697,Z697⟩,(R (R Z1971 u98 98) u118 118),(R Z3157 u117 117),Z5227⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z7329 u75 75),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2253 48),Z3496,Z5723⟩,⟨⟨Z1357,Z7580,Z1357,Z1357⟩,(R u112 Z2476 112),Z3830,Z6298⟩⟩,⟨⟨⟨Z475,(R Z7055 u75 75),Z475,Z475⟩,(R u96 Z1604 96),Z2983,Z5061⟩,⟨⟨Z777,Z7196,Z777,Z777⟩,(R u48 Z2039 48),(R u119 Z3248 119),Z5254⟩,⟨⟨(R u85 Z1186 85),(R Z7375 u75 75),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2313,Z3616,Z6030⟩,⟨⟨(R Z1409 u75 75),Z7615,(R Z1409 u75 75),(R Z1409 u75 75)⟩,Z2646,Z3868,Z6418⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z6900,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,Z1476,(R u49 Z2698 49),Z4761⟩,⟨⟨Z531,Z7087,Z531,Z531⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3041,Z5122⟩,⟨⟨(R u3 Z944 3),Z7265,(R u3 Z944 3),(R u3 Z944 3)⟩,(R Z2130 u97 97),Z3378,Z5303⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7461,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2364 48),Z3701,Z6162⟩⟩,⟨⟨⟨(R u3 Z305 3),Z6933,(R u3 Z305 3),(R u3 Z305 3)⟩,Z1515,(R u119 Z2833 119),Z4854⟩,⟨⟨(R Z665 u69 69),Z7125,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1894 u5 5) u33 33),Z3108,Z5178⟩,⟨⟨(R u68 Z1021 68),(R Z7307 u75 75),(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R Z2188 u98 98),Z3447,Z5618⟩,⟨⟨Z1317,(R Z7525 u98 98),Z1317,Z1317⟩,(R u112 Z2428 112),Z3767,(R Z6243 u75 75)⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7037 u75 75),(R u68 Z380 68),(R u68 Z380 68)⟩,(R u32 Z1574 32),(R u113 Z2933 113),Z4957⟩,⟨⟨Z723,(R Z7175 u75 75),Z723,Z723⟩,(R (R Z1976 u98 98) u118 118),(R u54 Z3166 54),Z5233⟩,⟨⟨(R u85 Z1122 85),(R Z7345 u75 75),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2261 48),Z3514,Z5738⟩,⟨⟨Z1371,(R Z7589 u98 98),Z1371,Z1371⟩,(R u112 Z2483 112),Z3847,Z6322⟩⟩,⟨⟨⟨Z491,(R Z7061 u75 75),Z491,Z491⟩,(R u32 Z1629 32),Z2988,Z5065⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7207,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2050 48),(R u48 (R u32 Z3280 32) 48),Z5260⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z7381 u75 75),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,Z2327,Z3620,Z6074⟩,⟨⟨(R u32 Z1419 32),Z7632,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2665,Z3875,Z6502⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18759 ok18759)
