import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26860 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7526983229984559317008) (lf 2113540) (lf 2113540)) (node (lf 828755251310133384) (lf 16778535034) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100948774286038799349235726) (lf 6272631653468280750094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279994892218925104) (lf 1062960569982206020) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1171471) (lf 8043564126041450856472) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136852) (lf 90169080578056) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 47834326425623) (lf 7748542319452104507412) (lf 47834326425623) (lf 47834326425623)) (lf 3482023)) (node (node (lf 100615985488007) (lf 9297996768450533867548) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107771) (lf 9224281838754483224584) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 747682208323780634) (lf 6241869853) (lf 6241869853)) (lf 3506485)) (node (node (lf 34636696838159) (lf 7822320299542938452008) (lf 34636696838159) (lf 34636696838159)) (node (lf 179225630408775) (lf 11140628518) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638257863) (lf 8560199067492894195748) (lf 15638257863) (lf 15638257863)) (lf 3506545))) (node (node (node (lf 11074084997) (lf 6198808653873847435288) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 945837291111456788) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436448841) (lf 7453250295785603809294) (lf 5436448841) (lf 5436448841)) (node (lf 2040023) (lf 9224281872839343685702) (lf 2040023) (lf 2040023))) (node (node (lf 113810124955783) (lf 8043618169236979400728) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819292327) (lf 7748272096877392019464) (lf 12819292327) (lf 12819292327)) (node (lf 5973401625) (lf 8560027923010472411158) (lf 5973401625) (lf 5973401625)) (lf 3277077)) (node (node (lf 101715094446217) (lf 7822176178857304195102) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 115458251046926) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 1125984577425801242) (lf 6376087639) (lf 6376087639)) (lf 3342661)) (node (node (lf 1319057) (lf 8043618185729653817398) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 11409457194) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 91266847637542) (lf 128108474212521) (lf 128108474212521)) (lf 3506557))) (node (node (node (lf 22541129293829) (lf 6715326495137909162008) (lf 22541129293829) (lf 22541129293829)) (node (lf 129754989961386) (lf 1044925284308811812) (lf 129754989961386) (lf 129754989961386)) (node (lf 50033618231379) (lf 8560181040999756775438) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727731871803) (lf 1062964968163213394) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114359947894920) (lf 7379409283991684235292) (lf 114359947894920) (lf 114359947894920)) (node (lf 12416639145) (lf 7748326140072920563720) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 765694407810039830) (lf 1794139) (lf 1794139)) (lf 3473693)) (node (node (lf 102814874558603) (lf 7527082316872943042590) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564831) (lf 9933062164) (lf 1564831) (lf 1564831)) (node (lf 761945) (lf 9224416956638909235226) (lf 761945) (lf 761945)) (lf 3457357)) (node (node (lf 1026919682362613892) (lf 88519813398536) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 120410416455883) (lf 137452242026566) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 7453376411968333201450) (lf 68727060930605) (lf 68727060930605)) (lf 878296495940796446))) (node (node (node (lf 92919001391241) (lf 7379454317788934766616) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719377) (lf 108862456627270) (lf 3288719377) (lf 3288719377)) (node (lf 64327135043605) (lf 78073111101454) (lf 64327135043605) (lf 64327135043605)) (lf 1056893)) (node (node (lf 810733705035423876) (lf 6862972507520915324956) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12685107371) (lf 891787497708224520) (lf 12685107371) (lf 12685107371)) (node (lf 138003676356819) (lf 1044917584304865302) (lf 138003676356819) (lf 138003676356819)) (lf 3506473)) (node (node (lf 103914386186389) (lf 7822320294045380313118) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548449) (lf 129752707727386) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 7305676355290286866468) (lf 1777873) (lf 1777873)) (lf 3514795)) (node (node (lf 1384489) (lf 11409825834) (lf 1384489) (lf 1384489)) (node (lf 12249124504285802504260) (lf 15838593132) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 130307497500845) (lf 9224317886243199926314) (lf 130307497500845) (lf 130307497500845)) (lf 7600743184681767469072)))) (node (node (node (node (lf 1138823) (lf 9297870661063897497616) (lf 1138823) (lf 1138823)) (node (lf 1044936279962452104) (lf 88520216051726) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122609439695047) (lf 7748371179367729233934) (lf 122609439695047) (lf 122609439695047)) (node (lf 132506990739664) (lf 1062964968028782660) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 43433863667727) (lf 7600869289869380583448) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058213) (lf 108860778528776) (lf 12685058213) (lf 12685058213)) (node (lf 14967038163) (lf 945837292990906388) (lf 14967038163) (lf 14967038163)) (lf 3211529)) (node (node (lf 963857191877664902) (lf 8043735265026314502172) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107757) (lf 1044909887723470856) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 8560054946807259938842) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 8043564137036567134252) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127007486189767) (lf 127554489745446) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 945846089083928612) (lf 15503777959) (lf 15503777959)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 6862891440528599253016) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 1062938032812687382) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965201) (lf 765690009360875534) (lf 7583965201) (lf 7583965201)) (node (lf 1892535) (lf 1044943972986585158) (lf 1892535) (lf 1892535))) (node (node (lf 7600842263877932630150) (lf 9150485864056349065240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499303) (lf 6272559592575707807752) (lf 1499303) (lf 1499303)) (node (lf 5973286937) (lf 9224110709665224228886) (lf 5973286937) (lf 5973286937)) (lf 3293463)) (node (node (lf 7969822190145161576584) (lf 6862963501421172195358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 137448483930126) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 8707755000186771390490) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 29140078338053) (lf 8043708259921224646714) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147913) (lf 14093533252) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 9224281855247157641254) (lf 136904835670185) (lf 136904835670185)) (lf 878287698908119056))) (node (node (node (lf 40134926082057) (lf 7600770210677578252312) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810471) (lf 1044926383820439590) (lf 61026049810471) (lf 61026049810471)) (node (lf 1522266157846528083) (lf 8560199055398266290190) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846250171) (lf 129750157607020) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 7895918118056491204636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 7453223270889304653832) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195803) (lf 1062931982679834646) (lf 67626341195803) (lf 67626341195803)) (lf 3195173)) (node (node (lf 120409073901723) (lf 7379517371482252951582) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 10066886678) (lf 516129) (lf 516129)) (node (lf 1056857) (lf 84670180868122) (lf 1056857) (lf 1056857)) (lf 3277139)) (node (node (lf 1324087980348211239) (lf 88519813791752) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8634058124478226456770) (lf 13556891722) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057873101) (lf 891806192090267690) (lf 132507057873101) (lf 132507057873101)) (lf 954870333990141982))) (node (node (node (lf 7379382255801213173892) (lf 7895963151853741735960) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703081) (lf 1044950573076250706) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530389) (lf 738671707312914452) (lf 119311307530389) (lf 119311307530389)) (lf 3195139)) (node (node (lf 954862087519248516) (lf 7379508363183486566428) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325099) (lf 74774575874056) (lf 12819325099) (lf 12819325099)) (node (lf 138003407855771) (lf 6272631660065350516762) (lf 138003407855771) (lf 138003407855771)) (lf 3244331)) (node (node (lf 846764701413228692) (lf 9298059819944828796958) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1663171) (lf 91270471270436) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 9224137738959569895460) (lf 1892581) (lf 1892581)) (lf 3309929)) (node (node (lf 57727112241189) (lf 13288128545) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756332400842) (lf 16778215534) (lf 129756332400842) (lf 129756332400842)) (node (lf 8855504637150434525356) (lf 9224416965435002257450) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 9297843639466133225488)))) (node (node (node (node (lf 1089541) (lf 7379508356586416799760) (lf 1089541) (lf 1089541)) (node (lf 163831125213227) (lf 88520216444942) (lf 163831125213227) (lf 163831125213227)) (node (lf 8191291231262545068174) (lf 9224110705267177717774) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389599349) (lf 1126027458379579460) (lf 8389599349) (lf 8389599349))) (node (node (lf 1216014783430770703) (lf 7600878297068635340824) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1499191) (lf 129751499767816) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 6272586621870053474326) (lf 14430134423) (lf 14430134423)) (lf 3244303)) (node (node (lf 1253401) (lf 9298140883638609985564) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 74774576218120) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 9224137733462011756570) (lf 14832853197) (lf 14832853197)) (lf 3473729)) (node (node (lf 1318945) (lf 7527172397661583638574) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 137450094542886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129453998121) (lf 1125990074984284196) (lf 62129453998121) (lf 62129453998121)) (lf 3539321))) (node (node (node (lf 11208351879) (lf 7895909108658213191704) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865974057410602) (lf 891801247240732698) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027448465) (lf 909805195021025294) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 1126008766681956422) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 7896161310237346398232) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655861) (lf 6051207670890045292552) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 8707610882799672016918) (lf 16711885015) (lf 16711885015)) (lf 3490073)) (node (node (lf 50029859676187) (lf 7822194193255813709854) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 93468420816916) (lf 12819325103) (lf 12819325103)) (node (lf 1827031) (lf 8560235090792355086362) (lf 1827031) (lf 1827031)) (lf 3457353)) (node (node (lf 1315079681447600132) (lf 9298140900131284402234) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1044953874296258696) (lf 950340) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846266603) (lf 1062940778907402278) (lf 16846266603) (lf 16846266603)) (lf 878294296514854936))) (node (node (node (lf 92918464454791) (lf 8855148807692109463576) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 115454224400417) (lf 96218744414351) (lf 96218744414351)) (node (lf 119860996235458) (lf 9224281842053018107918) (lf 119860996235458) (lf 119860996235458)) (lf 114852675792889672658288700)) (node (node (lf 10182981059645553156100) (lf 9297870667660967264284) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622809) (lf 9224110701968642834440) (lf 16711622809) (lf 16711622809)) (node (lf 67626072629275) (lf 8560181045397803286550) (lf 67626072629275) (lf 67626072629275)) (lf 3162407)) (node (node (lf 981886983818403978) (lf 7600896314765679738910) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 466993) (lf 10067279894) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 747687702660694052) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490133)) (node (node (lf 100617059377319) (lf 10066599958) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 129756465823826) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900154029) (lf 8560199070791429079082) (lf 130307900154029) (lf 130307900154029)) (lf 5756068777307456864272))) (node (node (node (lf 7379454317793767399556) (lf 6641611576436974796824) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1491124) (lf 1126027460996972648) (lf 1491124) (lf 1491124)) (node (lf 990910679573217428) (lf 747678906567671828) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260675)) (node (node (lf 47832447000599) (lf 7379535384781250838556) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856939) (lf 891787500392595464) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956933029675162) (lf 7748371185964799000602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391789)) (node (node (lf 990895282853224596) (lf 8855419026968287068190) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459212463857270853) (lf 111061680865316) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1892547) (lf 90167336009764) (lf 1892547) (lf 1892547)) (lf 3244399)) (node (node (lf 89464347826477860678565896) (lf 14094180434) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695823) (lf 675618013994729486) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 93466273890346) (lf 62129856700463) (lf 62129856700463)) (lf 7822122127965194256400)))) (node (node (node (node (lf 2483200005) (lf 7600959357463881646096) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 81368424128532) (lf 102815948431499) (lf 102815948431499)) (node (lf 999912930287337614) (lf 8560036925811680657422) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867061) (lf 137447141703748) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938927759) (lf 9150404799263056248856) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639143) (lf 6051171642093026263048) (lf 12416639143) (lf 12416639143)) (node (lf 8191327264458147414166) (lf 6125057705276382412822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457297)) (node (node (lf 84628054252200188107210760) (lf 6715371534432717832222) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 91268994875406) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 1044919782925172762) (lf 16980353237) (lf 16980353237)) (lf 3178821)) (node (node (lf 270353) (lf 8043681231726390607918) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 115460130095146) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 7453250308979743342630) (lf 132506789404841) (lf 132506789404841)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 6198817661073102192664) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 90170758561828) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 78073110757390) (lf 16174948553) (lf 16174948553)) (node (lf 16712016057) (lf 1062960570116702282) (lf 16712016057) (lf 16712016057))) (node (node (lf 82209907429036952849072136) (lf 6420178592157042720796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 675614718278418440) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 7748398205363540017174) (lf 14564368537) (lf 14564368537)) (lf 3277083)) (node (node (lf 1270064574955225115) (lf 7600842271570151194654) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819292319) (lf 115458653700116) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 9224317877447106904090) (lf 1826975) (lf 1826975)) (lf 3244363)) (node (node (lf 125906229502117) (lf 10805641224) (lf 125906229502117) (lf 125906229502117)) (node (lf 50033081294923) (lf 127556637229126) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 1044928579018194986) (lf 16846250155) (lf 16846250155)) (lf 900827138327379996))) (node (node (node (lf 92918464454789) (lf 6420223625954293252120) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218677297294) (lf 909835981346619425) (lf 96218677297294) (lf 96218677297294)) (node (lf 46734814781461) (lf 9224317870850037137422) (lf 46734814781461) (lf 46734814781461)) (lf 1139548160517701820)) (node (node (lf 117110136316053) (lf 6420241642551826022428) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924883483) (lf 8560054936911655288840) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139091) (lf 909809595483504662) (lf 138003542139091) (lf 138003542139091)) (lf 3309863)) (node (node (lf 51129237069845) (lf 8855274911780210950174) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 108861986488346) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 8707610890496253411364) (lf 1826977) (lf 1826977)) (lf 3408225)) (node (node (lf 1035927981531660455) (lf 11006148641) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551710789) (lf 129757942218856) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 8560235099588448108586) (lf 139104396091565) (lf 139104396091565)) (lf 6641512492847125954576))) (node (node (node (lf 11476885643) (lf 7527055291976643887128) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 78074452492296) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 909808493555908628) (lf 1761367) (lf 1761367)) (lf 3326211)) (node (node (lf 1252047979033067543) (lf 7896044218846057807900) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548349) (lf 8560199052099731406856) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 738675009069023258) (lf 1810525) (lf 1810525)) (lf 3522861)) (node (node (lf 52228882915351) (lf 7379508369780556333096) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857246212) (lf 11006754852) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15638241445) (lf 891802893555384356) (lf 15638241445) (lf 15638241445)) (lf 3408241)) (node (node (lf 128104447402121) (lf 15839010924) (lf 128104447402121) (lf 128104447402121)) (node (lf 52232104534031) (lf 7748326143371455447054) (lf 52232104534031) (lf 52232104534031)) (node (lf 1974385) (lf 108859033698372) (lf 1974385) (lf 1974385)) (lf 6420178585559972954128))))) (node (node (node (node (node (lf 1106053) (lf 7822131135164449013776) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 725160913396727822) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912858300615) (lf 738668408778031118) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 111058056986692) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 25840603766799) (lf 9150368770466037219352) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 91268592222216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 909808496374530068) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 118208171532423) (lf 8043681221830785957916) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 8707809033486695284744) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 765696603612069914) (lf 6241820749) (lf 6241820749)) (lf 3359031)) (node (node (lf 86441664369572614550765582) (lf 7896107275837910876200) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167279687) (lf 108862791794726) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638257831) (lf 909817292064899108) (lf 15638257831) (lf 15638257831)) (lf 3539313))) (node (node (node (lf 11074183301) (lf 6346382606463792283672) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204810) (lf 1044923634168954900) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5436448785) (lf 7748398200965493506062) (lf 5436448785) (lf 5436448785)) (node (lf 2039991) (lf 945864780781600838) (lf 2039991) (lf 2039991))) (node (node (lf 113811198828687) (lf 7822320290746845429784) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292311) (lf 8559928836122088685576) (lf 12819292311) (lf 12819292311)) (node (lf 5973385289) (lf 8707601875600417259542) (lf 5973385289) (lf 5973385289)) (lf 3211543)) (node (node (lf 6789122479188201341064) (lf 8043537107742221467678) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341815) (lf 127552879132686) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 7453376403172240179226) (lf 6376087631) (lf 6376087631)) (lf 3162439)) (node (node (lf 1351717) (lf 7896107283534492270646) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 137450362978346) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 91267250290726) (lf 136905372803273) (lf 136905372803273)) (lf 3539325))) (node (node (node (lf 40133315338245) (lf 6862900447727854010392) (lf 40133315338245) (lf 40133315338245)) (node (lf 129754989961380) (lf 1062939679260966945) (lf 129754989961380) (lf 129754989961380)) (node (lf 5839167571) (lf 8707754993589701623822) (lf 5839167571) (lf 5839167571)) (node (lf 8255135803) (lf 115456506445906) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 7526983236581629083676) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 8559982879317617229832) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 891795194289618966) (lf 51133398212635) (lf 51133398212635)) (lf 3490077)) (node (node (lf 120407060603019) (lf 7822230222052832739358) (lf 120407060603019) (lf 120407060603019)) (node (lf 516157) (lf 137448886583316) (lf 516157) (lf 516157)) (node (lf 761937) (lf 1062934181837635610) (lf 761937) (lf 761937)) (lf 3490125)) (node (node (lf 1026919682631049348) (lf 891801246032773128) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410282221707) (lf 115462277578826) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 7748524317148222898218) (lf 62129722466349) (lf 62129722466349)) (lf 878304192522305566))) (node (node (node (lf 110511187435657) (lf 7527028270378879615000) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703087) (lf 945866983227408458) (lf 7583703087) (lf 7583703087)) (node (lf 102762089264516544363790356) (lf 1125977980356378638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1056889)) (node (node (lf 954848893111279748) (lf 7379481341585722294300) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12685107355) (lf 909801896486141960) (lf 12685107355) (lf 12685107355)) (node (lf 122610245066907) (lf 1062931982814380054) (lf 122610245066907) (lf 122610245066907)) (lf 3522857)) (node (node (lf 121506572230805) (lf 7896107270340352737310) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515681) (lf 10335666202) (lf 1515681) (lf 1515681)) (node (lf 1777825) (lf 7748398213060121411620) (lf 1777825) (lf 1777825)) (lf 3539297)) (node (node (lf 26940786663461) (lf 557089) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 15838642284) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 8707908131370195288106) (lf 139104127393965) (lf 139104127393965)) (lf 7822104113566684741648)))) (node (node (node (node (lf 1597575) (lf 7379454313390888255504) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 945844441963970574) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 8560027918612425900046) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007733) (lf 115456103563332) (lf 1007733) (lf 1007733))) (node (node (lf 1215997190170869775) (lf 7896017195049270280216) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12685058197) (lf 111059801817096) (lf 12685058197) (lf 12685058197)) (node (lf 122609976631447) (lf 1062930883302752276) (lf 122609976631447) (lf 122609976631447)) (lf 3293449)) (node (node (lf 963870386419859607) (lf 8043744272225569259548) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 1044909888126124040) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 8707628899397204787226) (lf 6241755165) (lf 6241755165)) (lf 3375425)) (node (node (lf 8191210140627843104918) (lf 8043618180232095678508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113812943986823) (lf 129753513033766) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 945846089486581796) (lf 1908841) (lf 1908841)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 7379400274593406222360) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 88520753315862) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448525) (lf 765690009763528718) (lf 14027448525) (lf 14027448525)) (node (lf 1761463) (lf 9224416980828165046342) (lf 1761463) (lf 1761463))) (node (node (lf 7600842271574581174410) (lf 7896134288639582126104) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499287) (lf 666607516205088776) (lf 1499287) (lf 1499287)) (node (lf 8120901657) (lf 6272640665065582018582) (lf 8120901657) (lf 8120901657)) (lf 3326231)) (node (node (lf 7969822190145161560200) (lf 7379472335485979164702) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 84672327663636) (lf 4228309023) (lf 4228309023)) (node (lf 1827035) (lf 891797395997245466) (lf 1827035) (lf 1827035)) (lf 3293511)) (node (node (lf 1315079681447624741) (lf 8043735281518988918842) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1044953874766045382) (lf 15570108484) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8855486620552901755048) (lf 8707908129171172032550) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 878288798419763216))) (node (node (node (lf 9740205152083120300036) (lf 7822131139562495524888) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049810447) (lf 1044928582843695146) (lf 61026049810447) (lf 61026049810447)) (node (lf 120410953392339) (lf 8707773007988211138574) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846119099) (lf 137447141703790) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801155093) (lf 8043492070646436053020) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 7748371176069194350600) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 82470754615318) (lf 67626072694859) (lf 67626072694859)) (lf 3227941)) (node (node (lf 837756402579759242) (lf 8043600158137004769310) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 499769) (lf 127553416003606) (lf 499769) (lf 499769)) (node (lf 729121) (lf 1125984577426145306) (lf 729121) (lf 729121)) (lf 3342675)) (node (node (lf 161631296618535) (lf 9529729038) (lf 161631296618535) (lf 161631296618535)) (node (lf 8043708269824413548682) (lf 13556940874) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057873069) (lf 891806192492920874) (lf 132507057873069) (lf 132507057873069)) (lf 981891931754414110))) (node (node (node (lf 7379454313395251101828) (lf 8043537104443686584344) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703057) (lf 115457378861138) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785941) (lf 7748371182666264117268) (lf 121510330785941) (lf 121510330785941)) (lf 3219847)) (node (node (lf 1237015) (lf 6863008536317934354460) (lf 1237015) (lf 1237015)) (node (lf 12819325083) (lf 1125974681821151240) (lf 12819325083) (lf 12819325083)) (node (lf 138003407790235) (lf 738675005847797786) (lf 138003407790235) (lf 138003407790235)) (lf 3260715)) (node (node (lf 990879889489084564) (lf 8043699237328807100446) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 93469494558756) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 891802890871013412) (lf 1925349) (lf 1925349)) (lf 3342697)) (node (node (lf 57727112241161) (lf 13288874054) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815690) (lf 16778215540) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298240007368015970476) (lf 1062942977930657834) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 5829873768000938803216)))) (node (node (node (node (lf 1409359877) (lf 7379517363785671557136) (lf 1409359877) (lf 1409359877)) (node (lf 163831125229611) (lf 738671705165406228) (lf 163831125229611) (lf 163831125229611)) (node (lf 936862535504150670) (lf 747675608032788494) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131093) (lf 129749754937412) (lf 8121131093) (lf 8121131093))) (node (node (lf 87420906365067) (lf 7822239225953552613400) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772698647) (lf 9127706632) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038151) (lf 693636810550755350) (lf 14967038151) (lf 14967038151)) (lf 3293455)) (node (node (lf 13745439023113) (lf 6346436652957855711262) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 1125974681821544456) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 891797393312874522) (lf 16980353243) (lf 16980353243)) (lf 3506497)) (node (node (lf 270367) (lf 7600959373956556062766) (lf 270367) (lf 270367)) (node (lf 8486430125394151096454) (lf 11409063978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 1125990074984333348) (lf 66527500509225) (lf 66527500509225)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 8043483061248158040088) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865974057410596) (lf 945840589646340122) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027432137) (lf 945833992576860174) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070710125068344) (lf 8560235117180634153034) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 44531361898505) (lf 9150548914451132366872) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655833) (lf 6272568599774962565128) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 765694404588814358) (lf 14564384921) (lf 14564384921)) (lf 3522841)) (node (node (lf 50031738724379) (lf 8043555122140730982430) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 9932668948) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 8707809043382299934746) (lf 14967038111) (lf 14967038111)) (lf 3490121)) (node (node (lf 99517413531813) (lf 88519813898248) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 16778215492) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 891806189405896746) (lf 15906726091) (lf 15906726091)) (lf 878297595049787416))) (node (node (node (lf 110510650499207) (lf 9150296712871999160344) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015105904783) (lf 127554154201156) (lf 105015105904783) (lf 105015105904783)) (node (lf 119861130453186) (lf 8707809036785230168078) (lf 119861130453186) (lf 119861130453186)) (lf 114852675792889672121417788)) (node (node (lf 86321931657349) (lf 6862945485923151052828) (lf 86321931657349) (lf 86321931657349)) (node (lf 1531963) (lf 765686708007419912) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 8707754997987748134934) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211559)) (node (node (lf 981886983952621706) (lf 7822257243650597011486) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 466977) (lf 90170288537626) (lf 466977) (lf 466977)) (node (lf 1827037) (lf 7305658340891777351716) (lf 1827037) (lf 1827037)) (lf 3359067)) (node (node (lf 100616656707719) (lf 10805755926) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 14093762642) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 909820590599782442) (lf 139104396091621) (lf 139104396091621)) (lf 5829855753602429288464))) (node (node (node (lf 10403045515) (lf 6715398552731947221016) (lf 10403045515) (lf 10403045515)) (node (lf 1523892) (lf 129749754937377) (lf 1523892) (lf 1523892)) (node (lf 118761551708308) (lf 765693305077186580) (lf 118761551708308) (lf 118761551708308)) (lf 3285391)) (node (node (lf 47832447049751) (lf 7527109337371195686940) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845856923) (lf 891787500795248648) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029609626) (lf 8560027925209495666714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440941)) (node (node (lf 1302559) (lf 9150566932148176764958) (lf 1302559) (lf 1302559)) (node (lf 11953868503918762827780) (lf 115459727441956) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1925315) (lf 90167738662948) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 101716168335525) (lf 14093918290) (lf 101716168335525) (lf 101716168335525)) (node (lf 52232104534087) (lf 8707538820807587446798) (lf 52232104534087) (lf 52232104534087)) (node (lf 201218144985166) (lf 1125993373519216682) (lf 201218144985166) (lf 201218144985166)) (lf 8043483056850111528976)))) (node (node (node (node (lf 4630683653) (lf 7822320286348798918672) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 891794094777704468) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465225) (lf 8707610878401625505806) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 7748542346939895201862) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 9297978751853001097240) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639127) (lf 6124958618387998687240) (lf 12416639127) (lf 12416639127)) (node (lf 1777753) (lf 6272631657866327261206) (lf 1777753) (lf 1777753)) (lf 3490065)) (node (node (lf 84628054252200188107194376) (lf 6862945487022662680606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 93468018163726) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1062934181703090202) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 1319071) (lf 9150485876150976970798) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 127554758180906) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 7748398214159633039398) (lf 128108608430249) (lf 128108608430249)) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 6346391613663047041048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103365704237220) (lf 891802890870751265) (lf 103365704237220) (lf 103365704237220)) (node (lf 14027399313) (lf 1125977980356034574) (lf 14027399313) (lf 14027399313)) (node (lf 136904768684216) (lf 111058459934794) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10035389090458612408328) (lf 6641539521041959993372) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8120639529) (lf 6051225685288554807304) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 8560054944608236683286) (lf 16711885001) (lf 16711885001)) (lf 3293467)) (node (node (lf 1270064576834289691) (lf 7822203200455068467230) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564855) (lf 127553281785876) (lf 1564855) (lf 1564855)) (node (lf 778333) (lf 8707908122574102265882) (lf 778333) (lf 778333)) (lf 3260747)) (node (node (lf 125905692565637) (lf 725162012505718792) (lf 125905692565637) (lf 125905692565637)) (node (lf 181424653697099) (lf 129755660517446) (lf 181424653697099) (lf 181424653697099)) (node (lf 15772246187) (lf 93465870893098) (lf 15772246187) (lf 15772246187)) (lf 927848736091652124))) (node (node (node (lf 110510650499205) (lf 6641584554839210524696) (lf 110510650499205) (lf 110510650499205)) (node (lf 104465350082702) (lf 945864784204152902) (lf 104465350082702) (lf 104465350082702)) (node (lf 64327135158293) (lf 1044913186258354190) (lf 64327135158293) (lf 64327135158293)) (lf 139104060407996)) (node (node (lf 99516339626117) (lf 6862963500321660567580) (lf 99516339626117) (lf 99516339626117)) (node (lf 11585104751533025091626) (lf 8707628889501600137224) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 121510733439131) (lf 945838392502534166) (lf 121510733439131) (lf 121510733439131)) (lf 3326247)) (node (node (lf 10478020867438799962132) (lf 9150422816960100646942) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564857) (lf 111061009776666) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 747687705881919524) (lf 1810649) (lf 1810649)) (lf 3440993)) (node (node (lf 1035923583082487942) (lf 11007172644) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114947140) (lf 15570157672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 8707809052178392956970) (lf 132507057627309) (lf 132507057627309)) (lf 6862873421732043227152))) (node (node (node (lf 13624369291) (lf 7600842268271616311320) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299813) (lf 81372987424776) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 945837291111743508) (lf 48934106587159) (lf 48934106587159)) (lf 3350935)) (node (node (lf 1252047979033116695) (lf 8043618171436002656284) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124085) (lf 8707773004689676255240) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 9224110711864247484442) (lf 6241869909) (lf 6241869909)) (lf 3391797)) (node (node (lf 34636696870927) (lf 8043618178033072422952) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 11006804004) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 891802893958037540) (lf 15906676901) (lf 15906676901)) (lf 3441009)) (node (node (lf 101716168319113) (lf 1319022) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556239) (lf 8707556835206096961550) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 108859436351556) (lf 62129856946281) (lf 62129856946281)) (lf 6641539514444890226704))))) (node (node (node (node (node (lf 1138821) (lf 7895918111459421437968) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 738668406630522894) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858300559) (lf 7305649321597894688782) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175169744) (lf 111058459639876) (lf 16175169744) (lf 16175169744))) (node (node (lf 43432789811215) (lf 6715425574329711493144) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 93467615510536) (lf 12416622757) (lf 12416622757)) (node (lf 14564384979) (lf 8560235087493820203028) (lf 14564384979) (lf 14564384979)) (lf 3547567)) (node (node (lf 118209782210711) (lf 8043699236229295472668) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 945830695921139720) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 7305676349792728727578) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 87421577519247) (lf 8043681228427855724584) (lf 87421577519247) (lf 87421577519247)) (node (lf 179226167328839) (lf 111061815083046) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892551) (lf 909817292467552292) (lf 1892551) (lf 1892551)) (lf 3252619))) (node (node (node (lf 90169886703749) (lf 6420169582758764707864) (lf 90169886703749) (lf 90169886703749)) (node (lf 1053944579064422538) (lf 81371645354004) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7583965257) (lf 8560054940210190172174) (lf 7583965257) (lf 7583965257)) (node (lf 16711999671) (lf 945864781184254022) (lf 16711999671) (lf 16711999671))) (node (node (lf 6420178585566483398790) (lf 7896107267041817853976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564855) (lf 8707502788712033533960) (lf 1564855) (lf 1564855)) (node (lf 8120901717) (lf 738672809643114518) (lf 8120901717) (lf 8120901717)) (lf 3227927)) (node (node (lf 7969714099905612644488) (lf 9150341752166807830558) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341807) (lf 129751902421006) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 7748524308352129875994) (lf 6376087583) (lf 6376087583)) (lf 3211591)) (node (node (lf 29140078370853) (lf 8043681238323460374586) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 13288128580) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 1125991174495567910) (lf 136905372803241) (lf 136905372803241)) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 7379409281792660979736) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 91270270189606) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 891790799330131982) (lf 6107603027) (lf 6107603027)) (node (lf 139105067032763) (lf 1126015363751723090) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 15944596496389) (lf 7600770212876601507868) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622839) (lf 6125057697579801018376) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 909809593067536406) (lf 52232909905947) (lf 52232909905947)) (lf 3490079)) (node (node (lf 120409073885339) (lf 8043591150937750011934) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 90170020102166) (lf 516153) (lf 516153)) (node (lf 1056861) (lf 1062934182240288794) (lf 1056861) (lf 1056861)) (lf 3539277)) (node (node (lf 1368103) (lf 1044923633363648520) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 127556905664586) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 8560181056392919564330) (lf 68726792233005) (lf 68726792233005)) (lf 900827138461597726))) (node (node (node (lf 110512261243017) (lf 7600815246673852039192) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 1062960569982205985) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726246480931749908) (lf 1125977980356427790) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1056881)) (node (node (lf 954862087519273109) (lf 8043564128240474112028) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16845873339) (lf 945830694041976840) (lf 16845873339) (lf 16845873339)) (node (lf 138003407855819) (lf 1125982378402889750) (lf 138003407855819) (lf 138003407855819)) (lf 3162411)) (node (node (lf 121508719730843) (lf 8043681222930297585694) (lf 121508719730843) (lf 121508719730843)) (node (lf 104466222612640) (lf 10335715354) (lf 104466222612640) (lf 104466222612640)) (node (lf 1712289) (lf 765702103988781092) (lf 1712289) (lf 1712289)) (lf 3178857)) (node (node (lf 31338833174565) (lf 1318980) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629963) (lf 137454792163436) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368016167116) (lf 1044928579421143082) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 8043465042451602014224)))) (node (node (node (node (lf 1597579) (lf 7379472327789397770256) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 1044923633766301710) (lf 32438747504683) (lf 32438747504683)) (node (lf 122609439662223) (lf 738668411596603406) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 115456506216516) (lf 958547) (lf 958547))) (node (node (lf 1216014782356914191) (lf 7379517368183718068248) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12148056213) (lf 115457848393736) (lf 12148056213) (lf 12148056213)) (node (lf 14430134471) (lf 81371645984788) (lf 14430134471) (lf 14430134471)) (lf 3326217)) (node (node (lf 963870386017198214) (lf 8855419025868775440412) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107381) (lf 9224416946743304585224) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 765696606430642202) (lf 8389369885) (lf 8389369885)) (lf 3408193)) (node (node (lf 8191210140627843104910) (lf 7379508373079091216430) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486173319) (lf 11140972582) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642313) (lf 9224317882944665042980) (lf 66528037642313) (lf 66528037642313)) (lf 3473785))) (node (node (node (lf 13355786375) (lf 7526974227183351070744) (lf 13355786375) (lf 13355786375)) (node (lf 11068316686594672508964) (lf 738675003700289562) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027448521) (lf 9224137726864941989902) (lf 14027448521) (lf 14027448521)) (node (lf 15503909047) (lf 1062958371093446726) (lf 15503909047) (lf 15503909047))) (node (node (lf 7600842271574581174406) (lf 8043708241229526974488) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12282290327) (lf 7305577260705321746440) (lf 12282290327) (lf 12282290327)) (node (lf 14564384981) (lf 747680006079299606) (lf 14564384981) (lf 14564384981)) (lf 3408153)) (node (node (lf 1269787) (lf 7527046288075924013086) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 90169885884436) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 891797396399898650) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 1315075283132653572) (lf 8855419042361449857082) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 972891882211819656) (lf 15838576708) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9150666052579047833768) (lf 1044926380800540710) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 878287699444989976))) (node (node (node (lf 9740205152083657170948) (lf 7895918115857467949080) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026049777679) (lf 108862456250436) (lf 61026049777679) (lf 61026049777679)) (node (lf 981902380739748034) (lf 909805197436993550) (lf 981902380739748034) (lf 981902380739748034)) (lf 1135045110511911098)) (node (node (lf 46732801187861) (lf 8855148809891132719132) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 738665113061720072) (lf 12416524441) (lf 12416524441)) (node (lf 50033349713947) (lf 1125982378402545686) (lf 50033349713947) (lf 50033349713947)) (lf 3309861)) (node (node (lf 981871590655615114) (lf 7379535385880762466334) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 499761) (lf 129752439291926) (lf 499761) (lf 499761)) (node (lf 1056849) (lf 1125984577426194458) (lf 1056849) (lf 1056849)) (lf 3391829)) (node (node (lf 161631833489447) (lf 10805690382) (lf 161631833489447) (lf 161631833489447)) (node (lf 8634004080183119200394) (lf 137452510462026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639757) (lf 9224263843047671382058) (lf 139104127639757) (lf 139104127639757)) (lf 927848737299611694))) (node (node (node (lf 7379454317793297612932) (lf 8855193843688383250456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550856885) (lf 115456506216481) (lf 12550856885) (lf 12550856885)) (node (lf 120960776315090) (lf 738671710131486740) (lf 120960776315090) (lf 120960776315090)) (lf 3227907)) (node (node (lf 30238650343447) (lf 7379517370382741323804) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845889723) (lf 7453376393276635529224) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675210) (lf 7305649328194964455450) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 8043708244528061857822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 11006410788) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 909817289648930852) (lf 1876163) (lf 1876163)) (lf 3244397)) (node (node (lf 57727112224777) (lf 13557309514) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137707210) (lf 5682272792713718054926) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298226494919463764140) (lf 1062942978333311018) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 6862891436130552741904)))) (node (node (node (node (lf 2483101701) (lf 7379535378184181071888) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 747686058761961492) (lf 102816082665643) (lf 102816082665643)) (node (lf 999913480378728590) (lf 7305658328797149446158) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8121131061) (lf 7785529412) (lf 8121131061) (lf 8121131061))) (node (node (lf 96216999387275) (lf 7896026202248525037592) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638307581975) (lf 9127755784) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 7305604289999667413014) (lf 14967038103) (lf 14967038103)) (lf 3375377)) (node (node (lf 84626873552489231146975240) (lf 6420223629252828135454) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058221) (lf 81373390077966) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 909811792090791962) (lf 14832853149) (lf 14832853149)) (lf 3522881)) (node (node (lf 270365) (lf 7822320302841473335342) (lf 270365) (lf 270365)) (node (lf 8486466154191170060422) (lf 108863060230186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621357445551554600) (lf 765703200681836582) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 8855139800492854706200) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 945840592800858138) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948557) (lf 1062927584633323534) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070709319761976) (lf 945866979804856394) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10035244966473436872712) (lf 6198817663272125448220) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 3825639465) (lf 675614715459846152) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 7305676347593705472022) (lf 14564368585) (lf 14564368585)) (lf 3195163)) (node (node (lf 50031738740763) (lf 7379481342685233922078) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564859) (lf 108861583835156) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 945840591525789722) (lf 1827023) (lf 1827023)) (lf 3162443)) (node (node (lf 125905692598437) (lf 1319041) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044953874766045320) (lf 111063962566726) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906726059) (lf 909820588183814186) (lf 15906726059) (lf 15906726059)) (lf 878288799225069596))) (node (node (node (lf 110511187370119) (lf 9297870665461944008728) (lf 110511187370119) (lf 110511187370119)) (node (lf 855780147877691534) (lf 8657944644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 945833994456023054) (lf 1744981) (lf 1744981)) (lf 114852675792886373586534460)) (node (node (lf 99516339658901) (lf 7379454319987958022172) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 7453250292487068925960) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961242) (lf 891795196973989910) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227943)) (node (node (lf 1286173) (lf 7896044219945569435678) (lf 1286173) (lf 1286173)) (node (lf 401441) (lf 91269800181786) (lf 401441) (lf 401441)) (node (lf 1827033) (lf 7453232293481722200100) (lf 1827033) (lf 1827033)) (lf 3318163)) (node (node (lf 100617059360903) (lf 10335035418) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921925) (lf 14093811794) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 909820591002435626) (lf 132507057823917) (lf 132507057823917)) (lf 6198790635077291409424))) (node (node (node (lf 11476787339) (lf 6862972505321892069400) (lf 11476787339) (lf 11476787339)) (node (lf 1523894) (lf 1126029657402867745) (lf 1523894) (lf 1523894)) (node (lf 120960574963860) (lf 7748398204264028389396) (lf 120960574963860) (lf 120960574963860)) (lf 3293443)) (node (node (lf 1252030385236410391) (lf 7600896313666168111132) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001260044443) (lf 9224263824355973709832) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224362949183415074970) (lf 8707601877799440515098) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457325)) (node (node (lf 17044242358287) (lf 9298140884738121613342) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459208065542299652) (lf 127554355527716) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 128658297356482) (lf 1125990074983940132) (lf 128658297356482) (lf 128658297356482)) (lf 3309935)) (node (node (lf 92919941079177) (lf 15570108449) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 6051225688587089690638) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 909835981346619460) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6198817656675055681552)))) (node (node (node (node (lf 4630814725) (lf 7896107262643771342864) (lf 4630814725) (lf 4630814725)) (node (lf 837765199746654346) (lf 891801246838079508) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7583965263) (lf 765690006542303246) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 909835983762571334) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198713999) (lf 7600896311467144855576) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515703) (lf 6272532570977943535624) (lf 1515703) (lf 1515703)) (node (lf 5973401685) (lf 738672806824542230) (lf 5973401685) (lf 5973401685)) (lf 3522833)) (node (node (lf 84122774184073) (lf 7379454321087469649950) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 9530015758) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 84669777870874) (lf 14832738461) (lf 14832738461)) (lf 3227973)) (node (node (lf 1319069) (lf 8043618184630142189620) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 129753781469226) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 8707628905994274553894) (lf 136904835899593) (lf 136904835899593)) (lf 3441021))) (node (node (node (lf 1122313) (lf 6420178589958019465240) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 891802896977936420) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16174948497) (lf 7453376396575170412558) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 1126010965705211978) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059465) (lf 6715326497336932417564) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 693629113969360904) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 8707628897198181531670) (lf 14564270233) (lf 14564270233)) (lf 3391773)) (node (node (lf 102815008792731) (lf 8043564129339985739806) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 129752305074196) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 1044919783328120858) (lf 778321) (lf 778321)) (lf 3293515)) (node (node (lf 810742502202318980) (lf 738678858701897736) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 181425459003467) (lf 13288456262) (lf 181425459003467) (lf 181425459003467)) (node (lf 1941613) (lf 93466273546282) (lf 1941613) (lf 1941613)) (lf 963877533110681628))) (node (node (node (lf 92919001325701) (lf 6715371531134182948888) (lf 92919001325701) (lf 92919001325701)) (node (lf 104465350049934) (lf 1044943972181000225) (lf 104465350049934) (lf 104465350049934)) (node (lf 64327403610181) (lf 1044913186661007374) (lf 64327403610181) (lf 64327403610181)) (lf 2056383)) (node (node (lf 117108525670533) (lf 8043555121041219354652) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751533025091610) (lf 765686710825992200) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733373595) (lf 945838392905187350) (lf 121510733373595) (lf 121510733373595)) (lf 3424553)) (node (node (lf 10478164998020239958042) (lf 9297996769550045495326) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564833) (lf 115459056353306) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 9224119724561060380708) (lf 1810641) (lf 1810641)) (lf 3473761)) (node (node (lf 1035927981128999046) (lf 11141390374) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249052440094493458500) (lf 15570206824) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104127590605) (lf 945849387618811946) (lf 139104127590605) (lf 139104127590605)) (lf 7379382255796850196496))) (node (node (node (lf 13624500363) (lf 7822203197156533583896) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 82472499068936) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 81371645640724) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 100615985504407) (lf 8855274910680699322396) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124077) (lf 909801898902110216) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 747682205102555162) (lf 6241869901) (lf 6241869901)) (lf 3424565)) (node (node (lf 52228882915343) (lf 7527172394363048755240) (lf 52228882915343) (lf 52228882915343)) (node (lf 47834058006599) (lf 137449960325156) (lf 47834058006599) (lf 47834058006599)) (node (lf 129757943210148) (lf 9224263839749136498724) (lf 129757943210148) (lf 129757943210148)) (lf 3457393)) (node (node (lf 128105521160357) (lf 950305) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197523471) (lf 693632415322816526) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991998988336) (lf 1126008766681628740) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 1597573) (lf 8043492064049366286352) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468488) (lf 738678859104550926) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858267791) (lf 7453223274187839537166) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175136976) (lf 1126010965704917060) (lf 16175136976) (lf 16175136976))) (node (node (lf 43433863553039) (lf 7379508360984463310872) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622741) (lf 9127362568) (lf 12416622741) (lf 12416622741)) (node (lf 119311441649815) (lf 8707809040083765051412) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 819742003801809030) (lf 8043708243428550230044) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094009373) (lf 9224317867551502254088) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7748398207562563272730) (lf 6241820701) (lf 6241820701)) (lf 3473723)) (node (node (lf 7010483411371519295630) (lf 9150485872852442087464) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 118211393167559) (lf 115459861659686) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892519) (lf 9224281854147646013476) (lf 1892519) (lf 1892519)) (lf 3408249))) (node (node (node (lf 9597689991) (lf 6641530511643681980440) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 738672804677034006) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 8707628892800135020558) (lf 5436416017) (lf 5436416017)) (node (lf 1892567) (lf 9224317901636362715206) (lf 1892567) (lf 1892567))) (node (node (lf 7600770206283894702214) (lf 8043681219631762702360) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282290327) (lf 6051198663690790535176) (lf 12282290327) (lf 12282290327)) (node (lf 5973385241) (lf 738672810045767702) (lf 5973385241) (lf 5973385241)) (lf 3277079)) (node (node (lf 7969822190145161576596) (lf 6420241643651337650206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341791) (lf 9530408974) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 8560181047596826542106) (lf 14967070935) (lf 14967070935)) (lf 3227975)) (node (node (lf 24741763391493) (lf 8043699252721969889338) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107668906183) (lf 13556596804) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 909818391576526886) (lf 132506789159081) (lf 132506789159081)) (lf 878285499884830736))) (node (node (node (lf 40133852274697) (lf 7526983234382605828120) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 891803996489564198) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107619411) (lf 7748542316153569624078) (lf 6107619411) (lf 6107619411)) (node (lf 16846250203) (lf 127551134351464) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 7822131141761518780444) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 738665110243147784) (lf 12416622761) (lf 12416622761)) (node (lf 52232909840411) (lf 945838390623371286) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 120407194820747) (lf 6863008537417445982238) (lf 120407194820747) (lf 120407194820747)) (node (lf 516145) (lf 91269531746326) (lf 516145) (lf 516145)) (node (lf 761889) (lf 9224434971037418749978) (lf 761889) (lf 761889)) (lf 3457359)) (node (node (lf 1324087980348211239) (lf 88519813742600) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416439435) (lf 129755928952906) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639371844329504812) (lf 8707755008982864412714) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 918841536971112478))) (node (node (node (lf 6198790635083801870468) (lf 7822176175558769311768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670225) (lf 111058459639841) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400518164) (lf 6125057704176870785044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3162371)) (node (node (lf 954862087250813060) (lf 6862999529118679597084) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916399583387) (lf 74774173220872) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 6125057707475405668378) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 121508719730837) (lf 9150485867354883948574) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 137449289236506) (lf 1630403) (lf 1630403)) (node (lf 999920078052524192) (lf 765702104391434276) (lf 999920078052524192) (lf 999920078052524192)) (lf 3211625)) (node (node (lf 22542605918217) (lf 1056836) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960239378634) (lf 950382) (lf 120960239378634) (lf 120960239378634)) (node (lf 9298240007368016167084) (lf 1044928579823796266) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 9150269686876188377104)))) (node (node (node (node (lf 106661890015364) (lf 7379481334988652527632) (lf 106661890015364) (lf 106661890015364)) (node (lf 163830319906859) (lf 1062927584633036814) (lf 163830319906859) (lf 163830319906859)) (node (lf 999913480378728646) (lf 738668411999256590) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1007699) (lf 1126015363751493700) (lf 1007699) (lf 1007699))) (node (node (lf 1216014783430656015) (lf 7527091320773662916632) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 846777897163456660) (lf 127552476479496) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 118211661586583) (lf 6051225692985136201750) (lf 118211661586583) (lf 118211661586583)) (lf 3211535)) (node (node (lf 963870386419851398) (lf 9150566931048665137180) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107373) (lf 1062924286232985608) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 765696606833295386) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 8191210140627843072142) (lf 7379517380278345973806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486466157489772093634) (lf 11141021734) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642281) (lf 90167739007012) (lf 66528037642281) (lf 66528037642281)) (lf 3506553))) (node (node (node (lf 10134610055) (lf 7600761203478323494936) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 738678859909857306) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948559) (lf 891790796243107854) (lf 16174948559) (lf 16174948559)) (node (lf 136354878636214) (lf 108859436679238) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 7600842271574514024582) (lf 9150512885654113337368) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515577) (lf 7748299118475156291592) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 7453232285785140805654) (lf 14564384969) (lf 14564384969)) (lf 3424537)) (node (node (lf 32437673631771) (lf 7600833264370896437278) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 91269397528596) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 9224263834251578359834) (lf 14967038159) (lf 14967038159)) (lf 3424585)) (node (node (lf 1315079681179164676) (lf 9150566947541339553850) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1044949476249747592) (lf 901188) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150666052578913616040) (lf 9224416963235979001894) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 878288798956634136))) (node (node (node (lf 84122371432583) (lf 8043492068447412797464) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105904807) (lf 111055641018401) (lf 105015105904807) (lf 105015105904807)) (node (lf 117661972979906) (lf 909805197839646734) (lf 117661972979906) (lf 117661972979906)) (lf 68727329366077)) (node (node (lf 10182981059645284720644) (lf 9150296715071022415900) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622825) (lf 738665113464373256) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 7453376400973216923670) (lf 67626072694811) (lf 67626072694811)) (lf 3326245)) (node (node (lf 981886983952629915) (lf 7527109338470707314718) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499745) (lf 10067230742) (lf 499745) (lf 499745)) (node (lf 663585) (lf 6272640672762163413028) (lf 663585) (lf 663585)) (lf 3424597)) (node (node (lf 161631833538599) (lf 10805739540) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634058123378647646346) (lf 127557442535506) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127639725) (lf 7748542331546732412970) (lf 139104127639725) (lf 139104127639725)) (lf 981891933633462330))) (node (node (node (lf 7379454317793767399558) (lf 9150341748868272947224) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12483739828) (lf 127554154299496) (lf 12483739828) (lf 12483739828)) (node (lf 990910679573217428) (lf 9224110708565712601108) (lf 990910679573217428) (lf 990910679573217428)) (lf 3252619)) (node (node (lf 47830836387863) (lf 8043600157037493141532) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550758555) (lf 7748524298456525225992) (lf 12550758555) (lf 12550758555)) (node (lf 8191345281055680184474) (lf 7453223280784909303834) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326251)) (node (node (lf 990895282853224602) (lf 8043744273325080887326) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 42336097181701) (lf 108862657576996) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925351) (lf 945846087204765732) (lf 1925351) (lf 1925351)) (lf 3211631)) (node (node (lf 89464347826477860678582280) (lf 14093533217) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129757137731789) (lf 6051207674188580175886) (lf 129757137731789) (lf 129757137731789)) (node (lf 9298240007367613317292) (lf 9224434979833511772202) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 7379400270195359711248)))) (node (node (node (node (lf 4630585349) (lf 8043618164838932889616) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 765700457271476244) (lf 129204361732267) (lf 129204361732267)) (node (lf 999913480378695822) (lf 7453232281387094294542) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727597867093) (lf 137447141654596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113809185431691) (lf 8043600154838469885976) (lf 113809185431691) (lf 113809185431691)) (node (lf 1396149973103861782) (lf 137448081276936) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 14430036119) (lf 693636813369327638) (lf 14430036119) (lf 14430036119)) (lf 3440913)) (node (node (lf 84628054252200188107210772) (lf 6641584558137745408030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 90169483231246) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 945840589646626842) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 270361) (lf 7896107279136445759534) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 111062083518506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598065704) (lf 7305676356389798494246) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 9150287705672744402968) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884139) (lf 747687708901818404) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027432081) (lf 78072708104206) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 9224317903835385970762) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10035389090458612408334) (lf 6346391615862070296604) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639541) (lf 7305586267904576503816) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 7453250300183650320406) (lf 16711885013) (lf 16711885013)) (lf 3244315)) (node (node (lf 1270046982769180699) (lf 7527055295275178770462) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819292335) (lf 111060607123476) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 945840591928442906) (lf 14966972575) (lf 14966972575)) (lf 3195211)) (node (node (lf 99517145063557) (lf 137449759055994) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663051) (lf 115462009143366) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 945849385739649066) (lf 16846250187) (lf 16846250187)) (lf 878304192388087836))) (node (node (node (lf 84122371432581) (lf 6346436649659320827928) (lf 84122371432581) (lf 84122371432581)) (node (lf 104465350082726) (lf 7785185313) (lf 104465350082726) (lf 104465350082726)) (node (lf 64327135158341) (lf 945833994858676238) (lf 64327135158341) (lf 64327135158341)) (lf 139104999932092)) (node (node (lf 117108525703317) (lf 8043537106642709839900) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624193450011) (lf 7748398197666958622728) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439179) (lf 9224263832052555104278) (lf 121510733439179) (lf 121510733439179)) (lf 3260711)) (node (node (lf 33537051025429) (lf 8043618172535514284062) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 10335322138) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 7748380198661611896868) (lf 1827025) (lf 1827025)) (lf 3375457)) (node (node (lf 819750800968704134) (lf 10805788698) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51132458688581) (lf 137453047332946) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091597) (lf 9224281857446180896810) (lf 139104396091597) (lf 139104396091597)) (lf 6346364587667236257808))) (node (node (node (lf 13624270987) (lf 7379481339386699038744) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 137447141703713) (lf 1482805) (lf 1482805)) (node (lf 120960776315028) (lf 765693308298412052) (lf 120960776315028) (lf 120960776315028)) (lf 3318163)) (node (node (lf 1252047977422454807) (lf 7822257242551085383708) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9224227824150619963546) (lf 7748542312855034740744) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 738675008666370074) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506477)) (node (node (lf 34636696870935) (lf 6420241649148895789096) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463588810756) (lf 129753378816036) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15906709733) (lf 7748524313849688014884) (lf 15906709733) (lf 15906709733)) (lf 3342703)) (node (node (lf 128104447402149) (lf 15570575464) (lf 128104447402149) (lf 128104447402149)) (node (lf 43435743043599) (lf 693632412504244238) (lf 43435743043599) (lf 43435743043599)) (node (lf 201218077605934) (lf 945864778902454340) (lf 201218077605934) (lf 201218077605934)) (lf 6346391609265000529936)))) (node (node (node (node (lf 10000343173) (lf 5829873772398985314328) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064430763) (lf 909808493555621908) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465169) (lf 7305676343195658960910) (lf 5436465169) (lf 5436465169)) (node (lf 2040039) (lf 909835984165224518) (lf 2040039) (lf 2040039))) (node (node (lf 96217938911367) (lf 7896044216647034552344) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639127) (lf 639585918440816648) (lf 12416639127) (lf 12416639127)) (node (lf 8120901719) (lf 7453223278585886048278) (lf 8120901719) (lf 8120901719)) (lf 3178773)) (node (node (lf 119307280507029) (lf 7527028273677414498334) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091037) (lf 108861181181966) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 84670180524058) (lf 16980353181) (lf 16980353181)) (lf 3293509)) (node (node (lf 1319065) (lf 7822320306140008218676) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 11409408042) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 909818389160558630) (lf 136904835899561) (lf 136904835899561)) (lf 3473789))) (node (node (node (lf 13745036271621) (lf 6641539518842936737816) (lf 13745036271621) (lf 13745036271621)) (node (lf 129753983303844) (lf 945846087204503585) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728595) (lf 7748524301755060109326) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 1044950569653698642) (lf 8389615675) (lf 8389615675))) (node (node (lf 114359947894926) (lf 6862900449926877265948) (lf 114359947894926) (lf 114359947894926)) (node (lf 12416639157) (lf 7305604282303086018568) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 765694407407386646) (lf 16711884953) (lf 16711884953)) (lf 3440925)) (node (node (lf 120407194837147) (lf 7379508364282998194206) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564847) (lf 9933013012) (lf 1564847) (lf 1564847)) (node (lf 778273) (lf 1044919783730774042) (lf 778273) (lf 778273)) (lf 3342667)) (node (node (lf 1026915284316102788) (lf 747686057956655112) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 181425459019851) (lf 13288505414) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930637) (lf 1125993373518823466) (lf 68727060930637) (lf 68727060930637)) (lf 981891931620196380))) (node (node (node (lf 110511187370117) (lf 6862945483724127797272) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719401) (lf 1044943976006484038) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045637) (lf 1062927584767868942) (lf 64327672045637) (lf 64327672045637)) (lf 16779034814)) (node (node (lf 117110136348821) (lf 9297933718055750565916) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558541550600218) (lf 765686711228645384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066955) (lf 9224317875248083648534) (lf 122610245066955) (lf 122610245066955)) (lf 3457321)) (node (node (lf 10478164998020239958036) (lf 7600959365160463040542) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548473) (lf 127553684439066) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 765702101170208804) (lf 1810593) (lf 1810593)) (lf 3490145)) (node (node (lf 1035927981531652230) (lf 11408850977) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124504285802504266) (lf 137454523727976) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127590573) (lf 945849388021465130) (lf 139104127590573) (lf 139104127590573)) (lf 7526956208386795044880))) (node (node (node (lf 909820593553129611) (lf 7895990173451506008088) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11363464596172608667668) (lf 84671522357256) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 52232641470487) (lf 891794097462362132) (lf 52232641470487) (lf 52232641470487)) (lf 3449251)) (node (node (lf 118209782161559) (lf 9150422815860589019164) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124061) (lf 909801899304763400) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 7305658335394219212826) (lf 8389369947) (lf 8389369947)) (lf 3473717)) (node (node (lf 52231030431771) (lf 7600959370658021179432) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 93469628776486) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908967) (lf 7748542328248197529636) (lf 1908967) (lf 1908967)) (lf 3482023)) (node (node (lf 128104447385737) (lf 1319028) (lf 128104447385737) (lf 128104447385737)) (node (lf 61029271330831) (lf 6125057700878335901710) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991730552880) (lf 945866977925742660) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7379409277394614468624))))))
set_option maxRecDepth 524288 in
private def p26860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67c091868f0ab612e425e84bf115a03a44b0896706b20a3432b8d730c2e25a207bc0f702ea04b4075803f008202c40cc80810026005c00a801108f60d6c76781551df620e416380e1165a07cc5974efb86be0b2416682c31dc6246c77d81bd16d93bee77d8b7d05e208ea77dc1c10ad215ec1208b81042a076277cc24f04493bce2c4857488f7004401e8015002e004c0cc80b3008200fc02180f701d621d4779815502ea11ec7768efb051a3be277dcb7d0a0e2da277ccb43165e141e17682a104e911ee1ae815501d6048c347849b097212f425f84b301d224744b1896112ce141c3318ef712560c1c23d4ef783662db2779c1751de516a62d4863a9deb215430c88529de705544568eed1de22cb44e7828906c93bc61468b6c9ddf16c42f44eed81c22cca775c9db06c93ba61878272915b0554075868f115a126c25c84bd097e12cc495896312c2259c18385070cc611ee0af86bd0d7e19f433f87590e9e11ec2314ee186063b82773c19f06c93b963c586fc9dbb16e42ba48ad833e3b740914875825a02040cd8187025a21d409988ac9dc70bfc15782c9059a0b0c48b89191dc30c8c760827e9dbf15dc2ba4edd833e1a3c25c80e91da70c541b248ad86ba02040c4833d0aaa14b429b868f1102021c4564ecf8336061a43ac35d01020624199833d0aaa14dc347889d010e21d2766c91b059a210a765c6c306ae1a0c3894a15942a0d9275fc935025220f274ac60d18ed1bae35c87730dd51b4e25c868e8d6b09b442146a7851a0382094c19f097a04a2347c19f025119be0cd8333030d11fe34787950e6d0a56048821b8ce61c9a07bc041007e05d4369815501d6004c00a803d002203dc10d866f0d4e0a54126808700fa11fc5e4466b9caa1cda14ac011007a005400980eb02aa1b4c020803f02ea19bc10d80f7038a020400b86a7049a021c23f8295001e00ec00b8295048a00fc00a8585179216ec2ba822504420b4c09d86b50cd61a8c07a829104e206e45b646a7802a004c75f82910c163b14138429586d22e9a149c30b1d95086e020803f02ea1b4c0aa812d01d602c40cc80810026005401e80110cde0a4c10d824d17d2010401f82f104ea0a4414a429381d6004c00a803d00221a9c5a18b7d14020a4a353c041007e1a9a337cb3113c22dac149c28d04e23a54070829d097204a207bc04102ea1b4c0758017098203dc26784d117260a4c03e8ba685270714040803d00220a4c76c83f10cde093476646d781221b54339c7850d2119be7698bd285273b4c5e140f78982010401f81750da6071409680eb016206640408017007a004407b83b7099a19bc339800d043609345d982f104ea18ac2298bd2843703ac00980151d7e0a44149827505d20bc410d82191402061c4934673808200fc0e280eb007a004433986a785e23b4413a824505223afa339ced317ad19be03f8ed3173103de0ba8013002a03dc5cf8be905e219bc03e8273166e0a345b8466f82ea03dc5f48b9f0cde0914768466f82ea19bc0208ecc8cdf00fc0208013002e00541f880871d7e0a4476e8edf00fa2cc476d8b6a81ef010401f8013002e005412681cb1d7e1b5436b82910cde19cc34886a7012203dc1f883fd08f23b741b48edf001201f47678b949dbf3b645c94edd966e2dc476dc28d04e13b661b485bb07a111fe76383bf05a61cdc33586a31ce203d223dc47f08f6154276bc3810e4a19ac39b83ba9da70dac0078ed300753b462dc8ed09dab0d9c769c48d08a51c163d287049da30bc41124ecf8b0a0e5a766c0910d2219bc36a81ca871f0d9c1c74ec385223b0a765c6610a1a0d5c0af870d1d931e6c35e454586ae1df43bf871085270c1c11686f10dea19f4340870d0d8215141494ec782761ae4339873b077d1d5e2a887530f4a1d5a14ac0f50d4e19cc36b81cc85270a4c14a83569d8b2dec1468b408da71b4c02089e7848e3a0c373820e8da7010401f8175048e3afc14a8293016206640098017060e1b4c0af86bd0cfa1c344f383568da705d401f8041048e3afc148850103961b4c33586b502763b0e16982749d831bec37e867d0cfe1c3435f83570a8b15140af4ebf838e03d475ec6d71d771dcc3534ea59d4a0e02395c7550e553a3e74783be9d733ac4109466d8cda000275bc24704253ad601380a69d67072c0d786ef8d8e1b4233dc67b0ddd3ac63768677800219d633b86749d0f0efc74382129d5f19ec36d4ead8db60e14755c67b0e593aa63ca868e9d4f123c01b810e9d4b1cac3aa86d89d47008c00747398f0a1ce2750c01d03611ba637481ad0cde1b2a367c67b0d9d3a7e0d88e9d8d8e1b92733c0011cce06c234fc7930d3d3a6e014800e9d3309241074e97849a073a74ac02301d13a4e2c0840e8d8f1e4c3634e91877a3a3e00087391d1b1e143364e8b803a06b2744c73d077d3a1e376873d8eaa1cf2742c3d907793a0e33586d303953a0633586d3039139fe33586d31cdf39bc13a4e7d87ea39ee1df83851cf3398439b4e77877a0de473ac7350e331e4c38c4e7380360de2738c29104e939be14881ce9cdb00bc0074e6b835e39a60008e678d8e1e4c3334e65804e003a731c3d906f139863ca87249cbf1e143744e5d891e114a72dce511cb3073c72bc6e71cab1e543694e5387ea0e12728c2490425393e12481ce9c9b109413485910bfd) (q (ReplayFast.packedGroup 6 0x198c15b861b024a0ca44408503064221e2420c42d0106066404085a91106198c24e887f108206741ad48418a2a146c440812510f91276216852f070e105a0b6c011007a005400b8013016602c401f804307c2056c0aa8081107e05b419f86a3108212747668852893b056c0ce83e1007e02c40cc8013002a198c24e46a383a2097224ec23310861046188836482db20fc0ce80eb0332020443d86a3093a126c2ad84af097612d4760884d10a6212c42a8663056e186c092831f0652213c0b685030286104442346a38d46127624f849c90af067418884f9865e0d9224fc42d070e0eb224ec83f033a3b344298663056e10b4426849f093a212c30d8329024a13e44c9884e893b10b40ce851b06b714d42b34155833a03ac0cc81230d1e04a406a80d70936156c2b084bf09660554041835b04e60c441988ee686b7066433f8995132e26344cd861b056e198c19481250a0626644c8832187820f9a166c44f09dd0556075868f096612fc0ce812301ae0354094815512c62584489893f12ce186c0b082b70cc604947738965064205144a682fb10e9056e1f080f7008600fc02080b10332004c4af82af02b60b34430891d11aa0b24168818112f23c144c342cd855e0b1c16682cf110e21144158f071151056e4af835b055e0f8407b803f008202c40cc8081002622b478488391042020c0c0808510b22194436815b05fe0c1c42f849d10ad21b621686630cca21bc43685a30c0d3c2616482c304e122b60098017115a2cca783c1811e0b0c0c331815a915b257c16682c711593afe1988364932714a42b3487b9d7e21ea4afc95f0026005c599495f92be264a781c9e506c9168628b83e68b37166c2d085749e0314a42168eed8782105275fc087010a3afa4c9c0111326004c00b8eec882310cc1c585290782104243dc849010621ea77fc247038d3bf638683569df70cc477bc33704e93bc62fd85f49dc703cc4484ee1848e072a439c841010621ca4c9c03d01d61a3c25c819f02460044074895f802e0054778467f8cfe021c04289348cff257c041899287c303ac040819b0cfe0f8419c833304e93b3625d85a887170d9c1c5800e87c3066c07580811d9e0f8409e878904e53b2e06f81708f130c5c1b243e181d60f843c480811d9e066c0c785330a5a004c00b8151001a2ccc00980151d8a0a3422989258c1a2dca3c4c19b061a0d92378c6850ec50f86008801700263bb40cd80eb010200f41f0867f86b614e40c7449d842a096a23dc67f0f11118e2a886bd0f361d621f0c19b01d61a3c2aa8341031d049627d812482b73b2c0ad41878f361bc2092c52108c503de020803f008605d407b8187010203ac096835b1d9e049441c83dd858e0b041384233864611ea092c36306be0abc09680eb0026005c01e82c9059a0b4445a891d122e249425e812501ae248430d84a508ca247c2818328845b198c141822d0df5061e07b8175025a010c01f8041016202cc0098017002a00f44898187103e20e4422819d07c20d641ee849d02da146c28e851f1096211c42a828f036620ec1848232893b0f741f0835902ea00fc01e8015002e004c05980b10082010c09680f71226061c40f819d108a20e406f884b1dee20ec24e884704660c2442a851f02dd08ce2818ecd10a210e42d386090b7a08ca24ec175007e00f400b8013008604b407b8913030e207c1f0835908cb067477043dd807a005c009803f008604b40ba80f71226061c41f83e106b205d401f803d002e004c0598043025a03dc4898187103e0674771884b02de13e428a851d0a3e213c42388551dfa198430e8efb0c8219443ce879f0cfe1a043a7874108ca13341ee4463893a11042a884630e9b1d643cd874c8ebf1a0c3af85509dfb0f840c3803d002e004c01f8043025a05d407b891305f63bee19a88429d8f13447634ee387c20d640ba803f007a005c0098043025a03dc4898187103e24560ce851b02dd0f860ba803f007a005c0098043025a03dc4898187103e0f8418b89149dc314740b74ecd8a06170c1194969871600ea1f0c175007e00f400a8017002602cc0588041008604b407b8913030e20fc4228839103e00444b482f906360c7c41d885507c2211c2198ec116da0ed42d081c29d83126c25d84b510a6212c15b861b0a0a0ca21f0c5090b8a08ce11983e10dee1d0e3b0874292d300fc0ba80f7007a005c0098043025a244c0c3881f122b06741b246a3896a039a0c4c7950d45061e01e8017002600fc021812d02ea03dc48980eb0102066c0c38189067a0d642a9853702de245248ccd8d099a361a23dc2fb05620d5c23d827e922b2094043882e922703ac040819f02461a3c24d85550ab612e425e84bf031225844b388c101aa24fc30d82b7065214144b4831f02dd21d6141835708f71bec3cd870c8653198c233874d045b19f43c3863281ef05d409680eb007e010405881990102004c00a80f70c7a11ec157835b06be3b3c43a8839058e0b0441f884106063b8476682f7041609fc37e8ec10cfe0ca4379883d045a085441d487586be0d6c15782c9059a0b0c771891b1232245c17b8303041609fc37e8ec10cfe0ca43798915045a0854489447b81ee05d40758043007e02cc0cc8013002e005401e801110ea11ec5998017002a3bc40aa88ad8022038235bc7850d6d11ee31e815501d6) (ReplayFast.packedGroup 6 0xe421c9c367072511461b5845088a70dac22943c986d20f221e8c36907a104ae0cf812a824f067c09343cb86d20f2a1e7c369079d06360cd818c81ff067c07f470b80fa3b6236ec78b0db91bc61ab85510de21c5216ec35705ba1c1438549978e160d5a4cac3570e2e1c5220cc24d0496365a209c4190aae104a4c9c1751271264673086c8931b01e41778224930f39e41df46718ce200024bfc2510062077a4bec1e9035525e636d838092d300741bb485d86d221724b3c39f03010dc61cd837092c30a4423c888e8daf1b5c0e746938eaa1a4a4afc01f1d35244e1cd87230e320dc246fc1eb039922ce00e8378916300ac00748af870a22b673086e691571dc439348a99d4a073a3b8c7850ee1227e72a871a913b13441df489b839e19d600086750db1225e0178896913312044494897830a043a44ac47911270e14392c0010e4a1e54334476f8f2a1dba448c3f1077d223e75681ce91170e6c1ba48898b0e0972442c585082d206633f88188d2305d4038c09100023a34348406f80e2000c0374883832a032415c811a9103011c132879881bb037418d887684d3199413485910c0105c62b1855b062e05c243fc73d0ee90ec615182750666041a1d7c3af0ac20ec232cc31f0cb121f600f816a90f710cc28885668bff19942ff4879887602fa43bc19d02e121d610a824090e7043c0858029059204aa435c30b0ca503fe07f82c310d521c601780a490df0664285815e90db0654183815e8cab1984282861d0ca921ae259812690d3007c007418183020732433c2a704e11af635e837685770aec0f848658f021a6e3b0869a90c709ac21480b690bf112c0a646c38ec21b0a42ec5bb0ae9216e1b38e5c8a8b1514300485985b20842420c30b0a1a19442ee86328f67112c23747b18af21e6e2bf85748dbf1dfc36f4749832e1d22357c78b0d5d1c3e38783568f33065c08d80bb0ea31abc3c586968d071a0c3a847038f4a1c0a358c7610d611cc603b87308cfb186433e46998aa21abc3c5875a8d031a0434c477d812e003a3a6c07d001d1d2608d85ef02bd0f861f082808937126c0d7469d80ea3992342c6850d391cc6018800e8e3f0dd435ec49b035917be35e879b0d5917ae340877c8b5f17bc2b585ea8b5b16bc2b485ac8e1b1dfc39846e38d0a1b8a37ec1ff037d1bee03d800e8ddf0e0c36dc3770d671c6439146a3818611da343c26b0852180233ec3050ca917763c384bb8f361e6224fc01d06f21c8436781b0893b1bbc0e6449b8d9a118e3aa871e87c31bf43c5879c872f1a14359438b85de09d21adc2f304e90ca60398152864300043a487730ce10be6179814a859b06140a642af8da207563c9868683031b6c755838282df123c091415b80e6003a0aac515028605ba094c5a50c750496092830105fa237a092c8db06122402091c367072d02ce21983ac8163118c0af40419726091c5c0403f808600fc02080b30332004c00b803d07c2056c05882af1e120f7441c8861010a2194436842d0246219c0aa849b0ab612bc25d886910de03cc092885d10d60afc42d861b0652140c1908862824710b40ce851b096a0d6a07bc141001d02c60ad83e101ee010c01f8041016606640408013002e005401e80110162048c41c88610106021442c886502520c5c3d880eb10da0ac443381550ab612bc43480f3024a217443584110286003c0ea89688253216c430842d10da04a443381550936155425784bb10d221bc09282b70c3621ac19485031dda218a0b6c5dd0ae90556433842d0302127c435812510d104a643084b510c210b40ce851b0ace14bc43480f310ba0cdc1b2851b063606f423b816119d5048e0ce80eb03320204091868f0252035406b849b0aaa158425f84b3123a25e44c089871306021430d8663056e04944bf8329130a140c776897c8163056c1f08043007e02c40598013002e005401e815502da2114041887705f2067419f836503a70c44139416d802200f400a8017002602cc058803f00860f840ad8155033a03ac0b68317059a0e2c2aa855b095e12ec25a870d010603ac0cc808110f61ecc43f888310fa03cc3318873024a074c440438b85f2020c0758199010221ec24e887f05620e2c43e43c78aa21d34233438b885a060444081250cc616a444142cd859a0be618b8874859b0664040887b05f215542ad84af097612d442688531096198c092838b109d074e0e98143078e0b321c5c42d0cfa050c1c5467d862e10460ce816e87170e2c20b42f9885a127442685a910a6198c158884b024a060442742b1862e08b60ce851b1d95074e1c5800f03a600ea0c0c19d0df505b601e8015002e004c05980b1007e010c1f0815b02aa0664040816d030202144208411093612bc25d84b510be19f4116823390ae09ca116c19d0d46225445988b10562198c30d8233045a227c17c8ebe8d4703cc44c88930cc60adc30d81250652225c2818f01111d19f645586a31dc5104643884110b521274351819d0cfa225445986630466227c1888ebe8cfb03cc44c867d10eb0674386c33f06c91bee28a89928cfb0adc33182f9063e0d5c44d870d0c3219f437d8282882306743518891067e16a445786630466104444e48719112127442fc88b01e62214351c3370d45210604180eb033221ec438842d1082126c2ad84af097612d443f888310fa))) (q (q (ReplayFast.packedGroup 6 0xe47de8123095e0ed2803c4390c0e10f403550058b0e15d2801c529082d40061a0853903193ffe19d865e9ffb15e42bf8edc813b027405f4ffb846a0fba7fcc55307dd3fde2dd833f066a3de27fac5bb066e0cbc7bc4ff38b760fb4385839302463f5e2938fd69fe309141104ebf8b763dec75f82209fdf147443b4fed8e360dda0fdc02103f607027dec0391f7910e621c86069fd71a340254fe9837e0c540e04fe7892e04327f2c1f70b0606fc00181dc9fc700e409143ed80fa0f321f4c3ed0aba0fa2736c0211cd93f8629a865e8d1b1a343904f458b123d127efc11300993f7627284529fb7089418782209ea307e47a84fd9887a02fa7ebc4af10f53f561fd83be9fa70b1431d4fd18a220f9a7e7c2251f9208827e6c339020a3f2e299818e88ff0efc23f80909ef716ec7bd4fc9861e0d927e3c46106ed094601882509f8306840cf802b1f813f164ee8fc513a53f060108fc09f8b066c0cf8f6e9f87066c0ce82ef02953f060fa80668d4f008c0ce819f0d4d094612880a49f7f06740cf80e29f7b16241c946ab81f60e14355872c9f7712b47dcc52f0acd3ede27283ce9f6b0f641dd4fb3866614b40a4818a8d7b007435e4fb180ee16dc1e74625858a18ec3128ede9dd30c547744faf8922113a2d4c2cf0b513b2628684bb1d92061c329815d05b208c27d6c0fd024d0ade15b86190c653eae2dd822504420c3c12144bd895e12f40864fa9803e21da2f7c5ef022d3e9e25f863a9f4b13942284fa38a22145c22848419d520624048884101f53b7e2d88ede9f433b2c1bb4f9f87a60fc41e64f9d9f1225d27cdc13112013e6600e849b89360dda7cbc40b07a13e56482896b025e269a494c8b7126604cc4944f938b720bd41114f9185b2084a7c7c4d1130d3e3600a8e689f17118c1bb4f598b723d627c4c9b1025e24427c3c22b0f293e1626882d91d0d3db600c8f6c9f0700741ba471188f61c427c0c01d1eff0e641bb4f7d88ae0dda796c0271e5906e60dc82729e0f3c1c0484f7b80fa088a7bcc07d04493dde1fb8ed69eeb00e41ca4f73836608f27b8c1e903953dbe15381069edb09f40d7471f803a1c7a3b5ceaf0ed53dae1488f6984ee09c2782cf0507753d9e2da85749ecb05d40484f6383d207327b0c24d03953d7e01688689ebb016c0604f5b9d121bb27acc07905ea08927abc67503993d561fa8ed69ea707d47a8c02b03b53d3e1cd83751e9b1acc1c04f4b8af615d27a4c51b06221042279c50f09e53d1e03b800e9e8b00e40ef4f43896a12b41c74a099412159a7a0c4e908a11c9639283809e7f0e642d54e5b84e609c416982911cb53cf61fa83ba9e7712cc0954f3987b20de479bc3bd08aa13042284f35851a09ca799c4791e6311542274f2f89d2114a746c2271d193cb61b5815a9e5727c41b24f299d62083a793c3d917013c96144899a8eaf000438c8e6289ab1d5c26a4f2385220732327c64f09fe1bc2790c39d158521f600d8ecb10f93c7e00d84611cc53c76124824b1e3a30140188d529e3b00e40198bfe9e0b3c1439f4f1b8776170c2fa4f19802e2b12270c48f02de0e5421684e09e2f091410944e1872a114c1d384e0954f2a9c00b801318d12a9e563801b154d3c563658e5f04213c4e09a80909e233b2c1bc446b88d611423c2c3990f093c3e260847908a5138626c84e10acd31c600c8c709e1b3b2c1ba4f0b802619c2784c5fb0b293c1e34986ec9e0b19ec107486b83ce21aa780c0150ced3bb636283569dcf13041df4ee3848e073a72cce59041d3b6674e820e9d9b007c0364ecb8e320002760c247041d3aae1cf83829d1b07840df4e7387422afa736c1f50379399607c8e5d9d7619c2726c0130cd1266e17282728f0f1e1c25d865093330ce40c74883802619da440cab1002e32723c2c785072521f61ec84591ce521ae00a81ac908311e43d2c3f102451e5633680011cbe1b1c3c9c21103620b4c3b246e983be077412281e10dd2083a3c5c20f03c209140ed478587e20eea3bfc2f304e51dce0398e6c8edb109473083828ecf00b4034476584ee09ca3b1c3f707091d862f58712816306540584755884e2202399c66110810a4e0ca8292894f129c44147178cc221aa33ec6630cf918de33186368c6b198c31a415d832a05720afc19502bd02d60cc80b48c67198c31940bb833202ea05bc199016d180633286008237065c08d4117832e045a08ac197022904660cb81188ca3198432846538cc2194a2fec6650bf91be638b86f88e131d8439946c58ec21b12334c7090cd11aae38486aa8d1b1c2434646bb8eaa1aea354c7550d511a2e3aa868a8e8f1dfc3a347418efe1d0237ac77f0de91d3e3c5874e8e5f1e2c39747538f4a1d4a35cc7730d711a863b986a08ebb1e143b6475b8f2a1d9a344c7950d111d663c987648aa31d8c2a847138eba1542388c75b0aa119e63ac855086af1c4c1ab46678e220d5a000c667000119a633c8000884b19a400040b9833202e20c1c193030509a6212826890f3067443e4875834221e2431c30f10e9195618286548d0f066443145a18cca1a1a0b7c03702dd02ce25a80b282ab06740aa443388661682060c1a1018102fe0d080be82d706740b54169833a05a21e6c3690799063e0cd818e8317066c0c5444f86d6113a226c36b08991c563328e4c872b0d9c1ca439186ce) (ReplayFast.packedGroup 6 0x6741b0855f094a196c48844a5833606744658327205e0c04381890f057a12ac330819d03421fcc0c88565094a162c31a8791132a09ac302890c894b19840ce81a10fe6158c0c885650abe1824486826b132a1e44252890908da410e13a862b08a541062b2855f07dd1c0e180866103360674465832703421fcc81781910aca188c47780ed05661814486826b132e0a5e3818296a07f066c0ce813502661904468503d8342066c3fe826b12b140ee0cd819d12b604c447f4f9b833606747cd5039833606740cf88290262210a81bc63d206b15641ae865ea067243c0978972a06304bc2868974a05f066c0ce819f109e04bc41947118cc60af425587110c6940b62b285a50c113bb607682b31dda060a7cdcf9b12b940ae2ac856500ea01f420a5029855209d2444c33f1111409e1718272a04b2b2c3068ace8ae315c4013815a9fdb06540cc81930fd6018c460412b8592036425c812a9fd7092c2fa45198a320c7c06b8876894b129430b86329f8b04fc7ddc51508213e86082853303150fb62dd83ec9f1f0b2c31d447f87f6093423f442d872a10b40914e9f9d3e08427c5c17501e93c1e78382129edf0f3c21583d09d6b0a241394a0b8eb61b22504c3fb1d1d280639f83be933f0bbc79a42cd800a0b324c0c2ef1ef523b6129836491d309cc471c2bf04e9229e1fa8f8f1ca5228e2158fa308a63eec228488785da0a96152827490c318344ff481b8c1e280240ac3630342067c1cc839b074227ac4dc8fbd005a204603780690042080a406c02d003e01a2405c1a103360d7405580a70062095a3f7c19b033e00d47b747dd8aca157c2ba857707dd1ece0d0819b1d6917be43080ef1239126e2b181a10aca067c1d5806e88df06840cd82af8066102c05341db83ce1c7a0e4c5630ab215942af8a0908b2282a0dbc363041200ac10140cd86860d142f7815e819700441b181a1033606741b0835d13ca11bc06587ff1182202c48e80cd018e126c49f81b71dd503360d0819b01961ffc237880b13ca00441b1836106ba273c0118eeb033a067c33480010e42229a065c46f13ca00441b181a1033a0d841ae81db019a1ecc3f788e9101626e401080cb000103360ed846f034206740e487ef102a0334063880d102507260ed846f13ca00441b1836106ba0abc40587dd13ba072447688e9052226e40e380210da2032e0658eea8fbb11bc40581db13ca00441b181a106c20d740cf87dd13723f040378eeb0936238c0e888ec8fbb07140ed8fc508dd076e23789e5139e007c4dc88e90f66076c405835d06c60d840118eeb003e26e4008819d033e3c0433486cd0e421f720edc9cf003e26e447480cd0342204c40a81db101b09b440841db803e26e447481c913ca008c0018011033a067c13b80e508aa076c7f5837683b70d741b183611dd606840f081ed13ee160c0ed81a5101a085411d40cb8e321b1c1bb80cb035d202e0d0819f03c2011403789b888df067c0ce846f10551ece002819b033a0b4c097814b13ad11be0e480cd033e0aa444640cd8392000c14880cd03c2161c0ee40cd8006067c0cd8291020e274c23781c913ca00443d981f5004606dc4dc89cf022601344438689019a3fb23d9c003033e066c148810713a62794008836306c20d74775880b1372007c4e7849b108a206c07988a50f66228c0668e6a89370324063849a901727941ae836306c23bac008803d004a202c7c681ae901700440cf819d04ee039422a8fa088df066c0cf891d01da21820e4c9e5000600441b181a103360d841ae819f13ba072403789b908de273c0118eeb03ce202c48e8861055e26040e3829101da041c4e94981833a067c36c86d108c6229e36387dd86ee06bc22a827701c90abe00180050342066c157446f833e27942b1855f018611bc3ee47b38ac6157c3d9481b833e066c4228005033a0534453813113ad11be0e481a1033e01bc4dc89dd0186267c00185630336157c064811313a6042423c881b008a26040c0846f091e27aa40dc5630342157c23b881a933f030c4f280030ac6066c2af819f0522041c4e981130fbb11dc4ff8461114507264ee836306c23e2c4e781c9052209c40db828e8c93192432f41c983c2000c00281a10336067c4cf87dd108a0724157c245010602944e641c993ca00441b1836106ba0abc4dc80211dd6072436c86d108c61b1c1bb80cd035d0abe02682af038d267e0f089e5000600442b1836303360d842af835d033e0324063849b1dd600840db89b9133e044c23689d3021211e4247818113d53e2e1b18023003e0802474c03d13ca00441b181a1033a067c3f7882b008a2354471824511da0a440e8820113ba008c0db81c7139e23a436c80cb1f1523b60cf819d1056066c4608003020e23b407689d291c706740cd88c103421fbc0018005014a238c04189cc9f8b000c0898fc4858f0e841cd89c2813b10c404e40ad858e0afc0ee40ab8156002405650238296408628a8876a03f0ea40168392a03b019c43a806ca03709c480cc30d04e9405e1fb8892a02b0d7c15f81c1037a15ec120501380da019c257843b0acd1d4615e84ab02321d4405c501185820744103500f8a72063a337c029021d122e80882750cde0ccc0c6848b201d404619c8fcd031a403e2968452a01b12d42568394847308e41b2500b80ee102c1e650098b12)) (q (ReplayFast.packedGroup 6 0xf4022897b0b360ed208bc1a1102e067c45080b113161d544d2826502ae066c4ab82bb0ac6064443687490d7e1b0c02286af12f6045c2d481770c22198c1ab40cd8342205c058898b04ca067c450819b12ae0aec286815f0c2212ac15e817901860a4c0bb80cc82f3057c30886170615057e0d088170162262c132817f135a19840ab819f1142158c1b181910c76411c09485a312f6269415c84a506ad02c60ab81a1102e067c450819b12ae0aec063856306c60d8418386790cc21434181835104ce09ac4bd89ad0252176c30889a70c3212ac211899d03660a3c061815f01621afc0bc86af022d0c0e18386790a1a068440b819b12ae031c2de85590aca05fc4d685db134e108c1a586810e8202dc1ef8081010a0c0a1a5c1a1102e031c183867902fe26b42ed89a702ae067c45085630abe1b0443780c98186032423b89aa82ff19840ab81a1102e067c450819b12ae0aec06385bd0ac60d8c0c8817f0c2218ec823858b0b421e0c4ca82b30c461822183c157033e228406385d90bc626b44d3850b060e1b040af80c301920c2e4d5855f0ac6410c23843078342205c214826b018e16f42ac85650d021d042f5868707be17f404083fb06070edc20a89a882af0aec063834b069a0c1c18181570616262c4ce89b10bb226b43c781a1102e10a40cf88a1018e16f42b180bb0f321a6c25587810c2218042c58f8e8f1f262c06385cf133a068440b819f11421f3c1b1803d008a011c4bd89a50366166c104454584d610a42a24787833a06843f988fb0576031c132826b11ba1764388476188521d842d0471183360674486812f12e1184615d8611135d19e615d819b033a3e72319c235043d18460cd819d2065182615d819b033a26844a3813111d516fe1d5806887d7031c2d8864d0b0e05b62d8816c85b709ac2fe40c7818e0aee0cd819d029e275a063c19d018e0aec09a819b0266157c1b0865b11a20c0427f860903421fac16d88cd0852199481b8559032215941ae865f0c22193433c85b70976194c2df83eb118518460ce819b033e207c25084ab119218844674609818e0aec09a819d033604cc2ac83610abe0d7429084c7098a148c464878711890aee0d0819b0aca0aec3fe8609085218144ac4609818e40e4304903b09560af4388819b033a0aec45f850103220d842af88f90ebe1e3c319865b0c223e6a480c685017523e6063819b0576148426384c50a4625544a8855906c2157c1ae87878cbe1e1c3c8c5590aca103c2468a628f0f16dc32d864c8c131c440cd82bb018e182447c87870a421e42388c19b05760d842af86610e2123e60cd82bb018e40e425087918c422552304c19b03421ff42b28429084e25644a685a30c111e1e063819b033a0aec45f850103421ff481c81910aca1d7c2a887a10d0a1e1c4ac8609205a168c48d894d04ce243a3c3c0c70336067415d88bf0a0240dc1b085650abe196c7cd87170b7e0fbc4a747118cb62572327c78f0c6d0aee0ce80c70262159415d860511f90aee15d80c7026215640ce83610abe0d7432f864f20761e1c063903909560af40d0819d02621fb4214826b0cca0aec292819106c2157c38886f10b1e234c32d8f9b0c9a049418285b91ee6239a327c1a1033a04c43f6842904d619942929039033606441b0855f033e188c31088eb021623e407682b31452128432d8a2b0c9e3e6a3c3c4ff0cb6240215dc1a1033a031c09887ed20720d1c0bd8177065a0cac47088eb05b6188c47e903b08521d4402288d30f22074438240c7818e159415d860513591c3e3c386368577067c06388a1057626bc387819d11f6068440b819b12ae06441b0855f12ea05fe13582bd061625cc0bf817d06ae1a6c343497386161434214826b09560af4378855102f61a1434342bb8e1e031c0cf88a105760acc822470f818e066c4ab819d06c2157c33089748577031c82389970576067c450819d11f6068440b819b12ae40dc2b1836303220d842af83571dfa1c3c25284bb0dba26944b9897b008a196c31d8f890b16168c286871703e226b40d185c10486262a4b9c0c7208e265c15d8972a08f066c4ab832b208b188c4d04997833a031c47d819b12ae0d842af830b12eb196c7c44973833e22840d088170ac606441ab84a50b522692252c69b121d0aee0d0881704ce09ac4bd902d1359031e0cd902f094a04bc06384a1095625bc3108972847b066c19186231295031e0cd84a5025e068440382ff205e0d8c0c88361047a248c022826705720b6c4b8866508522444191894b0c4625cc2c787990176030c0638697128a1b7415d81a3051d244615c8267008a0d5c399c69b017508f60cd84a5025e40bc11e82b3057a252c3118972847b1294097819b206e08f4191894b0f2225d40cd862312e6184439947058ab20d74382479186c2157c32d47058cbe095c2dc864c85b71594302423d894a04bc0d0819b100e159411e826b0c0a25c211ec4a5025e1e440d0819b100e0bfc817856303220d5c34d890f12ca08f42d48972847b1294097819b205e068440381910f220bfc1ab869b121e25944888971132e1c144ca87a306c2157c32d84a505fe04bc81b819b033a0d8481889750e2e194430c85c1128a24a40d9823d04160b6a488c5650b4e1822487c047084e02ea3c8c19b0cca198c4b8902d12e51c0e2db8574894b) (ReplayFast.packedGroup 6 0x11413382b9033622fc1b185630c76162c2de819106c202040ba8083010a05ec47088f502fe23f433285a10a8a1e043c186b10dc604540f880c3034609e414788e682ff15fc2ac81a10aca0d740cf85a300de097420b89bb092e3dd20bec1a1033a1fb4469804504ce0ae40cd88bf0a4a0d8c2b1863b0b1606442af819f0d2e1a6c34286af0f02180447e85a300de23c44d984a90aa2046c27d80c308ee23da08bc3630ac602c431d858b057606840cd819d06c2067c09a87eb103e22d415c8267008a045c46685a300de23044e389c90952109c0be86e103e207bc0d1817f01721a5c357811b018609f414788ba82ff07140cd819d06ba0204126825d117105f60ce81a103361fac213819f103e12a42ac85650d361c2405c83a301020dec1fe84171189045e0cd819f033a0aec0588135103e06843f5804504ce031c2de8429022e1682059c2bb016203141b185630c76162c06385bd016616a40bf81a1033a40e43f688fd02fa23c20bfc3630ac602c431d858b0576031c2de81a1033606740cf81350fd6207c46688c102fb09ac0bcc4290b42011c08bc7330f0103160cd819d207604d446740b38ac60d8c0ce80b3025223fa059c0b10576158c1b1819b033a04d409488ce81630aec2b183630342067405888fb0fe602cc133826b11ae1c4406281290c21031606380b101660aec0ce88fb03421fcc1358711018a099446e85d50b960d440cd88cb033e20cc3df84ab02f2046407680ef11de045c4854179816202cc3c38679033a06843f9826511ba031c15d88fb04d61c442ed89050a120d342de86ad097640dc329415f82ea05f434c8118818b06740d087f304ce235c0cf88330aca011c0bc89028167031c0ce80b10f7e02cc06280810336232c0d087f301062394042890702af15642b2835d1112197c12d841502da16c481583ce818b02cc1b0855f018a18f432b40c5833e06740588833016606843f980c5008a235c0238903007a1efc063856306c6159406685b10b3604be1d98207041216247a540cd86c2157c32b40c5833a068405887f3018a02e434d819b1196067c41980cd0c221d4407680ef11de18ac48540cd8166067405888fb0336232c19387bf018e0644066815706ae0bf446e85cf0bbe04ba0abc19d016223ec3df82bb018e19944db87110b62174c097c61f0ae903360cf819d016220cc159862311dd02ce0ce819b057619e406685091f2a02c446581a10fe61efc2ac835d0166020c472870507d6197a059c0b1033a04bc4838679019a1414484819b057614247ca853b11f60c0433080c511960c9c0cf883303421fcc0c88eed11de188c30882bd0cce0d5c34086c50172060c01e804701de240c4858387016504be0ce80b10cf20334282890903360aec2848f950a7623ec1808661018a232c193819f106606843f98191010a3bb447786230c220af433386810e8e02e401e8047120610cc05983b706f61002066c679206e067405888fb060219840cd88cb064e067c41980c70b7a064432987a3132a0acc15e815711dd03160ce80b111f6066c4658327033e20cc0d087f30576031c2de8563032215342a1842308523e5438885db0bae19e409290370ca61e8c4ca82b905660af446b88ef0c2216947e940b58c7a197a058c2bb018e16f40d0819b016240bc097880702be26d4066834505ae0c9411e8611095605fc33c90310e2e1e743cf87a30d5e1a040c3811b12020464062841f0d2202d20c3c2bb016204bc0cd81a1100e40bc0af89b5019a031c2de82d702fe40c433c87170f4212944b2879f0bd60c9449e8323129600f402289232022162c2d385a10e2105fe15d80b1205e04bc0af89b5019a08f430884ab03360674192893d0646252c16a81a1100e0bfc06385bd0ab206442b2817f0e2210a40c389290bc6177c4b5850b06061e0434d87430ebe02dc1ef83f901020edc20a896c860706840cd880708521f2c2ac835d0c02163c49182938cbe07443148edd04ad061e21482310dee061c34d87790176180401e80450b164044491417f83361f2c2ac856506ba174c303865f0afe3b744f0415f8342066c15d80b1025e201c0638559033a0d74132826b12521c442e585d902b3193432f40cd83360aec058812f205e033425084ab12de188430840cd83360aec058812f205e033415982bd1296055e3118610819b06840cd82bb016204bc40382ff205e031c2de8563032206742b286671dfa0d5c3a085eb0d6212944b28157122203340af86f12062142c0ac8f950236175c01e8711076a162c2a2415f857602c4097819b1246259406385bd0aca057c2fe871102f3169c303415f8a7602040cd82bb016204bc3e580c70b7a15642b2835d07fe25b420a8417076e16cc1c4865f0c9a05b41ef896a819b064405882ff1dfa055c0d0819b057604bc066880682af06840cd82bb016204bc40382ff018e16f40ce842308523e5438885d70bb619e47648928819b199c34080b6819315fc76f40b193fe067c45087cf018e158c1b0855f019a26c432b80b105660af430486250c2102c62af819f1142158c06480b0822f18b42ba40b18342205c058898b04ca055c0cf88a10322045c2a48541095621b430886c3208e0d5a08bc0c706c2157c06689b10cae16c40d088170162262c132819f11421f3c2b185650eaa269408b85430f32)))) (q (q (ReplayFast.packedGroup 6 0x131c29e853b0166067c40f82bd03421fac3da86630b7a064406685b102da15d446185df125227b41ef8f7b0e8a278416a80b4810b0d842af863d0cae40fa040c19b033a0aec05980b1008e04cc0cf8135103e12ac0d087eb0cc6031c2de855903220d740428343064622f405c808111a2194c3d0875f084610a446188cd0b920562040c0c70166198c15d80b1008e04cc09a819b033e067440f84ab010a0d0c19188bd064a22e405c80c50df20b541a381a10fd61ed42de855903220d7404087130bd608c449485d90bbe233408b8293116902e60cd819d0f6a13fc27e88d1118615641ae865f0c5205b2042c19b033a0aec05980b1008e04cc0cf8135103e0af425581a10fd61ed433180c70b7a158c2ac81910aca0d7404280b912520bf406284ff09fa234446185d7119a15142c5858d1182197c0b68585075503163d185bd033606440ce85510ca6020446840b9833a06840cd87eb032202e42a884230852230c2ed88cc8173066c0ce80b8810b02cc15d80b1008e04cc0cd819f033a04d440f82bd03421fac33180c7032202d44948085017313fc27e88d10bc6230a042c2bb033a066c0588047026a06440598663026606843f5819f103e0af405a892909561ed406385bd06c6021446880810e2617ac2e785d90bbe23341358761022e1bc42c588b505f622ec0d985750b0e080a05ac2fd04ca2652042c0b3057602c402381330336067c0ce8135103e0af425581a10fd6198c06385bd03220c0432989950f4209ac132875f119a24a421185db118502060ce81a103361fac21184291186175c466404781660aec0589039057a12ac33180c7034206440ce80c50a4a04c43f6811911fa09ac214808111b6011c0be84ff09fa3e6c2f188f2808f067405882bb018a04c404088db03421fb408c88fd0f6e149405990390956198c06385bd0ac60d8c0c88565007a011402388d311e202147cd85cf0bc623cc27e87610b1604ba042c0b105760314098819d207206843f6804511a600f404088db023223f4214826b0a4a02cc15e84ab0cc6031c2de8363032213fc3b085510236162c4ca8209060a06cc47340818342067405882bb018a04c43f69039018e02d427f84fd1f3623cc2e68081008a04544694081818e0aec05880b509fe3e6c0628131033a13ec47b81a10fda046447e87b7016640e405c808101060214470815711e904560ce87b703421fb402381250b3623c205cc1a1033a1fb4214826b057a12ac2b1855f01721a5c3578114824b06840ce87ed0ac6159401e8047076a23c205ac1a1033a02c415d80c502621fb408c88fd085209ac3db8525016640e415e84ab0cc6031c2de856306c606441b085650abe05fc3b0855111a6162c2c6868511e202d47cd86570b62049401e812e824b057c05c411b81660aec0589039095606840ce80c502621fb408c88fd0852198c29281910aa21a1406385bd0ec2162c15e817f11a609ac0bd832d065602e44708609007a404205ac0b30956064405885250cc61d7c3d080c70b7a15641ae8309016a194a08cc19d01620aec06281310a4a02cc81c84ab0cc6031c0c881830232234c09285510ebe1a141cb87a1023604a446d411b830606840ce87ed20720af425585bd06c60d842ec8f9b0cfa239c0d9828f0186046c01e80470412169c4784129834206743f685630aca099405d803d008e23c42d383b4824b02c415d80c50262067408c88d303421fb421388f10b4e04a208cc0c7057602c40599039057a12ac331855906ba02d4098819d03421fb40c890390a4a060c0bf842311e6175c7cd85db024a011413385bd02f2194c0bb879d0d5e04620c1c19d09fe13f47cd85d711e505fe022826702fb057c2a88685017105e60d0819d0fda16f40c88543084623cc2ed85d7024a3e6c4ca87a30ca503160cd80c5123606843fe80b301620aec063855906ba05e42118429129e256432f85c90bae19320bcd039033606843fe804504ce067445f85010f8612ac33185bd03220d842af89010f461e0c2a884c90e2e3e6c32b811712b2032409441178b1e1682062c19b0f86031c2b280c5207a045c30340c58162066c0ce88bf0a021f0c0d087fd01660aec81c84ab0cc6031c2de8191018a05e42c581170ec2256208bc55906ba045a0bcc19b0f8606843fe856502f2181c4ac41798ab20d8c0c8835d08521544480865f007a16c410382090b0e3d2a062c19b0f860aec05880b3018e15641b1835d098e1314291852112a22554062865f0f2218ac31385b10c9a3d2c0b68203036e3ec40ab81de8253159430340c5833614f43e185bd0ab20d742c580c50c02256408bc5991dbe197a062c58b20720af4255877b08f618d2059c0b10576031c2de856306c606840cd819f016604c409987fd1086256c06285a90c7604a44a6858b12b240f40bc40c581620aec0598131033604cc48d82bb016202cc099819f033604c442181a10ffa0114133895b018e16f42b183630c76031405d819b03421ff41b185630c7603142c5819f1086011413382b90abe1a5c34d86af0f02129c300895312b2168c4a684a9022b1a8c08d40c58852109c4ac85a3129902ce05882bb018e16f42b1836303420674062863b0166045c81c87ed022a05f4214842711fa168c478417d834206743f688d3008a099c0be80b8822b06840ce87ed11a6) (q (ReplayFast.packedGroup 6 0xda40198f4692030cf412e474d86d21d323f9c2450fe500360068edc8767160c0fc83b291ff39a4435468f86ce3d7a2adc68f0ab6104247ec1ff0042070246dc07504450b6e03b840b00660b6a398c3690e61234e46988da91573bc4455838091f716c480248db9cc239541c088db0395173e1cd85a70e56118c2e747178b6e1c5a2efc5b70bbd11ce13b847291f305d4126861091ef18346f346db87361b6c27a48f58b0e3b72479c39b03d20602478c4ad0c5d23be0c9819701e923ae14888a08d6313341fa86b08b4f1b3436c85a691cf15fc42e48e5899e3882173c5b5046e0b9c11148e387f61522470ce830849237626683be91b7078479f48d7848e3152469c5f90be9234633a8e9691971c6c461ce551d2d230633a8ee2908305d442048bf802e19da237c175027506b623781ac917b18346ea45a783d2169a451c2490eb914c6298865e86eb1c8439f8374914305d4444c8890ce1223e148810a85b70e4c16d81228def05d437b867091133aec07d45178036145a437c60f19f5205612486770db21bb440a42db830e102c16d900a90db1834593468d80360e840f581570d1a3f7a432c60d1919205e1248815841e3a340e547f38b7208923f6c60f1b211f3e16c87b686eb0f641ba4785868a11321bac78506e91f2e6f0860b1bbd1f0e66f860b19b91efe1fd87508f6f3ac472847a59b8e15dc6e247a39af615e471447a188b2055c72687208f3307a420647918ad2125c3174091849a02423c7c0170f170e84786478788c214023bcc39908aa0dda3b0c24b1e0d1d7e12282911e89174e3a285d28ebb08ac10747559f6a39d4731472f88c231d235fc72f0d7d1d4612586908e8b0f643a247498496084a3a3c48d0245103633a8f60880f103420385668e8b118c39e87851f051d0e33483210e7e11e43d283be8e6718346a2471789d60f3a388c60d1a1d1c163068c4e8df308ac1258f288def1ae409d46f18c5e0cec7f046e983d6072a370c60d18f91b4e2668e848d97166c67845998b3235fa362c3d90d87006c2308f108d830fdc74746b38666062a358c9870a111abe1fb8e7a8d5b11e43b146a387ee1a4227ac39b09e91a6e6f6857b1acd1a6600e8b708d2f2db42bd8bac8d0f15dc5ee468587fa2de233cc01b1659199e3068bdc8cc718345a04661802e2a3a32cc1690622194e18d82228c8b05d407d4633975a006c59e46259766006c5a1461788b2185a310c45908ae2d0230fcb890aee2e2a30cc6e30f05185e22b8c768c230a541c04609840e06f2303c3fd0bff093434845fd803a006c63345e387fa092c0ba8f068bbf13ac1e845d7802e3c322eac22b1d3d174e11586cd0dda1e2c74545cf87023e7c09245cd8cee1bb476045cb87fa224a2e4c22b1d81171e31885968b5307a42b586cd0db2169e0d6832d1ee11696148811101f111be23785c689c310fc27045a38c1a2bca2d0c60d1af51676009839d1f8d13ee1ce845909f5166e3068cf88b3318346c2458d873a0e022a8c2f1044515363068c828a93133474745458c1a329a2a1c60d1acd1506240876c8a7b389c3058e248a770e6c7a68124818f17d40638f708a4b182c7064521855225fa28bc1130742055c346804c8a1b005400c8aaa8a170aa4317450989020e12282c60d1bf51406765815689ff0cf40c54321899a0c8422444fd85521ba227dc3770d6613d227bc39b0d8e1c643ac8e8b024a170c2ca44f589020e0a270cc0f0c1a3022264c52909e513160f481e7154512ee2b582e904ea0cdc11244ab87a20f34293851109e1129e16484b30d1d12961d081ed1f3112862568476890f0f3429484f088eb0aa40ec447383c206ba238c55d082d11be3ae86ca88670a3c17888e2884f11e4317442385560d6a20fc3371da51006197840087ff15a41ff440186623d12189c64506250ffe241900d089d0c4e189865687f30f447b78fb887d7154c2aa847687bf15742b08476876700ac0ee43a78586049a1cbc44f08a6143c23b43578b3a18ba1a8c2a904e10d361248f7086973ffc3174347806e0e9c2438394868b143c28b83ce86870e6c1c1434185e209ca196c2271fe10c9e27282670647228c1e8430b8a1e159a184cee708a50c1e01683a907290c162668e9086070bbc1394301892e00dc1ca42ff88ea156c23942fd833e06740728a0285f70a4431742db9fae0f42074c0e10da603a216bc3991e190b561248e5a85a319943b042bd8332151215dc58109c10ae640a89f684d701f475f426380fa3eaa05bc26b016d02d613180b485670b0480a42af8b6a18ca149c077055d09e61618fac84cf16dc7db42658af23f92128c07504a104be2dd812e81630cd4058423d86723e82118c31b1fdd06de25b8f8e830f01dc23741838b02407a0bfc341201d05f62c48f7482f301e47e1417785a23e9a0b6c0791f25057e2dd8f7881bb146c06e41598a3e19620abc01707420dda099c431017d04be03e83ce82530d9c779412587363e0a08dc0ad04e104661fe824d111d045e17088ec816f10a405b886505b5045627b855309e903361268e970bee031e3b886d4818b0aac13840b98a26195a05ac5f10bfd02ce19b81d104a902c6325852b0cbd02162c28fe28103161c31740478ab20d7406380470cbe16c432640478336067415d80b1008e04d409980c7010a020429088c90c4e) (ReplayFast.packedGroup 6 0xe444da415593be16d42de8117067201541aa8353069e065c0ca8191007a08840aa809905be1eb441182b705ce13e41b28827058a0b0441b8821034a08bc37986dd03e2164c415805b00a6003a15bc339056d0b7e04c8339027a0ade0c68557017d05562de80550a8e0d541a78197032a06440cc87d10fae04f4188885709f20b1416087d90fce1f540d2822f0dea1e7c33e893d0fd1045e0aa81170b7a065c02a81950326207c18889df0322215c27c82c5058220fc4298839056e20ec10a82df0b16164c2c788450872214216fc1970326214c41f85bd0a96151c1a982df10aa268433e85dd0c6d0b7e0cb81950326207c28f84111eb2195a15bc197032a064c40f831103321f4c3d7854706aa0d4c1a7803d034a08bc37986f50dba1e7c0f8867d0b262154422851f00b6014c07b8410822f065c02a81950326207c0aa8311022e01540aa8193032e065440f83110322215c27c82c5056d085e07b8f4882ab277c02a833b0326065c0ca881f0322210c02e815505be056442a8349042e197c41d85570a56181442788510c82170453a434980aa064c0cb8155032a207c16f815910aa210c4ef833b03220a0416282bf134218fc53b42df82aa277c02a833b0326065c0ca881f032216e4111828106360b1415f8117056f26844fe4155833201540c981970fa606444ef8195103e0cec421854b0a8e0d4c1a785bd0b6a088c14082c5057e0b044298839056e18f40aa885513421c3c2c585930b1e2114428805b00a6401a15bc193032e20fc4298195103e152c2a382df10aa19f43ce847b056d0b7e18d894682ab065c0ca8193103e0c6c2de854f06aa0d3c1a4851f0bb21044428812d0b1e18042f582de822f147c32d405d844a08742b585b50636090c1b282bf03f5015619d89df00aa01740cc8191022e064c0ca81550fd608ce06a82c3046509fe266813882ab05540c8805d058609cc145836482ab01d47ec806300c201e403e819100ba045c00f80c306aa0d4c1a78195032600f410c82f102aa09b47f688b5119a22dc13f88ba82ab064c06a80d7062206f40aa84110a3a114428c89d90ca61a0c0d28921123e14dc49146839286251429b89408ca724c449689330a6f0db44ac4519927e24ac48e891912c901560c889df00ba045c1618195032601542b987b510ae0a064d3822280ab277c28c819100ba045c00f80c30a96151c1a9834f032a06640c9800f00aa013c3f587ff01aa035c13987fb10060c4449e88090c3a0a04380868308ce0db4232880084ff06942c8827f03e21b7c37f45198322017408b801f032a06640c98519001e013c3f582ef01aa09ca28cc191058615cc4634117823a0ce408b8ecf031e14b403c82ef04e603540a8411786720474161802700ea194c28c8117015214dc4db818a822f23b408b828b04e5194e00f85730d390176161819100ba0ce413c80fd0aaa063c0c58653136f01d4463c2ef04e63b4c11146538b72197a28cc07501323f3a02ec0ff058606540c988c70972049c014805d0e9a146403086530f6a23247f688b50d3a3f644668591136e0c1c4fa49b7832606544f4837d082623124dac37d14b926a61be89e88ca7146c0b5887700f20c4400785730ca514660ca819903261eac3f5800f0a3626a202ec1990326008402e8057132e1fd406e85190a361fdc4048fa910f2267418882e70ff63dec1f481a51002171452148c781fe06640c988c700ae26ce4d88802935706640c9851d0a2a2004403836d08822942463c1950332064c4d98803118e1f24027800f00f201d44d789aa936703fc4d8c44f135926be07f816b0a2a11324d5c195032626ac2ae816b135a231a4d5c9ab135b26b45288a2108c229b24d6c9ad1432116c52b49ad88ae116451249ab8332064c05f88029233069448c49a980f205aa4d3c31b06c9269672e88ee9343065c0c98ef5107d053e136845308a2037c0a7815100e63f324cec31710ed265e0cb81950332064c40f80570fd5265600e898b87361c9227cc2bf09f125fe12481ca883f0afc20e841f1da125ee14e828704e125d63458463009a0ddc088897388aa039a4b8c029003e047480e491581c22454073496f85a609ca4b6c23910c525ae2c0857492bb00540f38eb292b70364093495992b2133e4ad84cd099e381a4adce0f09a237fa4accd211a2e132c68a4919923233ec67884cb19dd246648c84d1099e35fa4abc5bb00fa0ba477c4955806a041a250c4a108a10fe6244845283af0a840eb4345868a0fe24a8c07d0b760882337c285053a09c2095cfaf09220aac062866f0256042a08ac95102291c1e14c803512aa09c22f5c5eb0e0d194e03c86530295255614d82c9020d2546278851107d9252e29c80c50315251e28f8656927b147c2084929806a0a9c0eb491b866e0d92256c1130026033a191c56f06460f3a1fcc4ad07f124461cf87248a4f143c25685270acd1cbe22b872e921f133c37b490d8c1e3192485c60d18c124261158b9e920f18345f3432d83ce21ac19681ca920b01ec5a940a18142054a332c5791bcd036e06d8fee89f7006c27d42d183320b4215ec66505790aee01b82ba8e070da438143278b6e0c9a290c5870a4115461b58edc883b16e42a840b5883a02d238bc07b0e2d177e03d85de85cf01e417343478b020d1a183c581060d0c062c283009207))) (q (q (ReplayFast.packedGroup 6 0x8343fe41178326066440288772042146c401844d135502f60c9819901fe20143d580f70ffa08340b387f702860c6c40388770a36200c226844113dd025e0c9819901fe0b0c0148127097226ca032c0550416045c013809700ca02f409f8199032605a418d87f70f8208f209fc193003e035411b816706360184120823b0af6070205ec065012e045c01380550416065c0c987af10760c6c0b48ea30475019604b8117004e065c0c98065062e02f43d7886902d102f618b80d502d1019604b8117004e0564032887902d6035c0b380bd044204fc1b4800e82cf06640c987ab001d01960ac8097022e009c28d851d045e059c1108064845f147428d8159012e045c0138199032603fc4d782210f56200c402800f00be26ac3ff42218326015c03189e3044208bc1b687c7001d08be3e4800e84431f140074159812e045c0138055032e06640c987d3107e0564421820d107a0cdc04e82210462146c28e884b045e211a118c097022e064c0cb87af004e08c2117c193032e0c7c42a87af0b8a19543cb879f0ea61d0411883d30326065c18f88551092153c2a3853f02ce14541e5884f0772190450f84d308b20f6a110c193032e21240c884651f7610441b288470796213c28f82c50772268453341598622017204bc11700aa065c0c881990326025c0ac87d3012a20f41068843062213e402e4159812e045c03b805503260b0c0ac80bd012a018c42b813f044208cc0b5851b045e278c1b6894d041a24d2117c953041a24ea110c937041a253a0d4c22b13b1056604b806502730c4409c40658a96151c1a9834f0332064c0b484110186035406b851d0a3e1fec40188011012171430e86550f3a3b943a7828308ce06941b687f500ca1ffa04bc055032e06640c980970fa61fdc18d8158812f001402a820b0322025c18d823b056604de19d8364812f045c04b80bd00ee065c0c9883b0586018c42b8137027f14741f341378326065c41d811700ee0a4449689d5026e274408e816902730c5c1394137832624ac4978195134a0dbc47786a50d6e04e41dc8a4e822f01540c98291022e04fc110805700c2018c117811d01aa035c0de8137125624c40d4892d06da278a0d4c437017d04de0c9813713a206a448b81a7134906a60d489a4826f06540cc8193145a2814513813711dd08f602b800e845f08bc11042378f82003a117c16b0aba02fa110c1170332064c11080ff02d205ac402831f062e146c28a88090ff6200c4d788070c3a110453642218332064c09f87f7022e0b0c02a820b0522007c08e80d5044202cc3fc820d10ae1ff2110c19303321fec3fb8197032a1fd40de81a5145a28145138f8b026f1a9433986b70116083409b413f822e015418d813f02b3082c2a38353069e06640c981691f76104406180d501ae201c28f87fb1006202430e82210ffa0cbc17b863d02b1088630e854706a60d3c320815987c2194208bc1970332064c3e98117027f0c6c05f855d0821045e0c9819700aa082c41d81171086083441e833704b5045e188826d00b9028e106883c80bb0adc0b44055832e06640c989df00aa017403e807900ea028c08b87d30266064c0cb81990fa63f644288849017e157421b8411108e0c6c18f883b0b5e170c5078a6507f629ca08bc9df00ba01d403c90008147277c02e807500f201540cb81950326400440f405d80aa277c08b805d014618ac0ac40a3832a065c0cc805500ba1f443d680a3022e0ce44ef8fcd0a72063c014800f0042016c0ca819703321f4409f8431013a098c20a413f832a065c4158831027e20ba0acc195032e20c40cc87d10f5a009c04d869d105e055602d882b027f0e444d4405d822e0ce44ef8191027e05540ac801f044205a404c831100b905660aa813f022e01544ef819102b20c440b484f91229055609f811700aa277c0c8813d02aa056619c805d013202fc43a8557031e00a4007806d0ae60b041404155822e04fc0c889df067204f402e8099003e02fc2ae899d04e504fe051811700aa277c0cb81990f4e0554117813f0fca056408b8055032e06643d3822f027e08f411b801f10f2146c16f423780aa065c0cc81170f4e08bc007413f827e1454118c879001d08860c6855310f105660cb81990fae05b409e81590fb63dec3f483e90c821f7c2e28a7482ab028c08b833900aa06440aa8221045f009c014817e8443019c16089a682ab0c6c01082428147045c19c805513be06442da8155044a088c11b8365058a0afc1608221045e0b9c051801f00ce00ac013825c81473f140cb81990fca1f9c3ec823110ee1f7c09785530a36063c3f180a30c361f841dc8a6685cf01540cb8199022e0ce44ef81550b6a0894111823703220d9416082c5044208bc3d38fc5005204144af806701ba0b7e22689ad0fc508be04c80bf0aba155c43b8971031d088619c8197032a06643e88099017e21d42ab82210052063a0aac9df0b6a045c02a8197032a06440cc8155046e13e416f822f0fa10b7e09e8659056f3d2400f80e6845f045c19c89df02aa064411b836505820b1427c823500aa065c0ca87ad104e20dc410822f047a0adc013809b001e06540cb882f1062153c2a58353007a007c02d882b0722164c1be8a1b074628ec13e87090c9d08be17789de844306540cb8837104220ac2c98fcd1fb204cc41885ad105e) (ReplayFast.packedGroup 6 0x5c1b0824306d204fc7b3857f0f16290209fc2270282239c09f8a4882830e84093871e827f005c11388fe814b04f405283c10aca157c0828ffb06c2090c2f0813d06d23d9c4de85bb00fa04fc4de89bf003a19dc2d3857f138904fe00e83d30aca04fc4e29009058e3c3209fc5bb06d2160c3ee413d8aca157c1f3413985e2011a052c1050e160fc40cd819d008e08640a682150aca157c7fd822707a6158c1b181a106c2090c2f085db014a061c12883ad040204e409e813e82730d8c10085650ac60eb409c813d8afe16aa09cc363040215942b183ad0336067407b8139024e1c7c48e88d5130a04c451741399482076c524412783da07ac51b40a5814a1c2c1f883d302720e34093813c827f26f44e2853b138504f64ed89f70a7627aa09cc3691ecd04de2ac8565071a105a052c70b033615640d08565014a221442e41278ab215942c08416820b0f4c08281270bae26e206bc1a10336035a093c3610482178409381050aca157c1f385d106d203dc099c5850ae9049e2af856507ce0d8412085d106d208ec2bf8f4a820b0f4c0828126815f0da405741278ac6157c23b811706c208ec09382d7004206840cf806900de00b40ff8f110cd211843908a61111629ba093cfc100420d8c0d0836106ba067c50b8a151e1a19dc1cc86d900d201bc01381e103663b8417e41178036273a082c3610d4e08ea07fc6a708ee114207ec62d072d03de16389c5073a297a06bc67f01ae203c04487fe81af06840cd881881ab0e7476b40bd84920fd478240b5806e3f9a059c57911f902be0138f4681470cd417b409d9e76255204dc28504e102661cd86ee812f0aa480c835081273e8c1f740658b0e11d2031c077015d017625984b9089d016e25c895a80b312c47c740578af21bf202ac029020d014e0298d2311ca386a029c0531c4e13446924053899a132c697405186d21bea027c04f00a2015402980fd00ae06540cc8059003e016a02cc05300a203f402a8199009e065402b87a9004e01640074057804e065402b80630136024c007836706d61ee43dd89e906fa1ef429984b30931016e07f8279097226c43f84059867201cc29c818a80a70654027819300a206643f58061116a3fb40298193032a013c02a8027132e06643f587b500b2013c0ca819300a23fb42a7854b06a600f402d878d0c6a188c467405b8e1a016a02cc77d11890156028804f00aa06540cc8193007a01643f58fed00c23f6445a88cd0b220174462809d1172019436e877b0e2a092c4e5406586aa0d4c0f78247139501762c88193032a082c2a7854b0676017405a825b117101763c0870900b70e8c1be862b1191016602880fd02fd014e2c58593119e12fc7e94051832e013c0ca8193103e01440bf8055009e01440ca81970326207c7e6883100a60ce40cc87d10f5a00a400780bf026621d42ab8437105e0e44415818d105a0df403d814714b20ee44194053832a065c0cc87d10416153c2a5835506a600f4010805900b63f64410882b106a16440298823035209a43c189cb0dc607bc0e2824704b22092029cfd9106a164411f81330b7a20bc134837d0f021c241d14051832a065c02781990fa2064c40f87ad004e026c049882f00a204140078155106101460278195032e064c40f81990fa20264412833900aa06440288823041a20a40298365061a0b8c4a54053832a065c02782bf104e014441182c1104206940cc87d10326207c04980270f5a0a44032800e80a30154105805106be014a028c04f032a065c0c9881f067206447748364809f013c19c819100a20afc3c4405180a2013c0e98273027a0172032c01100422694513405f8ad215bc2f24053847600841594051809e014c028813d04e5014e06a817104f10146027833901fa062c2a9816b01aa074c208404f832e064c02780530042015410582b300a220ec0c8831b026d014602980210332064c0cb804f0fa61ebc03280550416025c02880f71086017c0514097844e014c010805504160acc0c98197009e06440de8317123620f410686b480a701940298317204d017e02880bd0165014e02a8065009e064c0cb820b012e20ec02f81a903321f4c3d78191022e215c27c80f7058220fc0298839034a035c422411780aa01940278193032e082c04b883b00be06a40cc87d30f5e0644421820d107a246c15f82c1107e20e40d280d7108a014c43a80bd817a0ca206bc193032e20e40cc87d3007a0e64093806d10a2009c7ec4097863608ea02fc193032e06643e980591072016c422801f000600140c8803d0352278c02f816506220c5c4218153107e08340d2883d1426049c04e8851109210f404b884b0a4e21341c8837d1475025e0cc8193032e1f4c1b68459108e28fc273809680bf065c0c981990fa6016c422801f1f523fbc28d884706da212a027c06500be007c0b180d501ae04e402782730282045a09cc13900be035c06a819903261fec40188090c3a27f209cc05f01aa01940b081630efe195a093c35506a61644134861903e1045e110800f06d2025e21b83e680bf0b0c02f831702e2049c0c882a306c9017e032902700be013c03288771fde157428d822100e602fa02fc2c30332064c02f87f90272025a05ec143001d025e19b819106c9017e04b80ff00ca01540cc8193027e045c3ff805f017904fe18d83110fee)) (q (ReplayFast.packedGroup 6 0x275c023812f00fa0fb406584c107e204e44e64047827e0d8c1b0835d008e273403b81870462099c4f583f111323caa023c9e106c60d841ae804709ca06d2023c04705a60802022c045011504e637b869105a61fca07ec0fd13ae04e41b1836106ba05c40dac8611e5505c681a85630abe11dc7a04139a06a05c481a8563033606742af819f08da038c00282f881ff0b4c75c40fd827e40d41b1836106ba03f409c89e113da03fc77581b5139a1efc4fd41b58cda397c4f68211045627e410982450cd21c842b185590342066c2b2855f045e02ac26084cd13e20dac228845506ee11dc0da89f71d263b7a0dac3990342067c280839b137220344f540ff8ac6157c0da89cd01fe08ba0dac13f0ac6157c37b80ff8982133407f89f0827340d406580fd027e273437b84c1027103f681a82d301fa2784065810b139a04fc0ba8047098227b44ee847f13f5042e169902881fb0b4c02380010d8e19a439f90350ab2157c09684ef021613041b1836106ba27b41de827307b209dc4fc80fd036a26e41068eeb035e07b44fb85831dbd08362c3815481fb0b4c13a82910ac6277410689db0d4e03f40aa420d884a39543ca820d039d06d613b836303420d841ae819f00563f0477581af03c2019c00f81b4846f134437b4233803e02ba118c07707da202a117c1a1033619a475c873f048a0efc1f880aa8443296c0938a3084330e743924207803600744e786a713b5080633b86ed0426092c4fd41db84963ae20dcc01f01c506d60d1836306c20a3a0d2c0470ab2066c0ce855f09e2069427641a9803e22c20cbc4551ced06462bb8f66824f066c0ce81268317065c227413787ee1c92065c0750195049e273807b0299041e178902880d30d8c0d0819f040e080c016802100d1032e1b181a10336067c12880cb004e1ecc0838127026e0e244084127820e032c01381a1033609442dc83630aca157c0c8836b0316126c093820304ce3d2c1f7418b832215440cd810701961ecc0d082510ac60d8c0cf818b0042007c101806f070e0e5a0c8c13706ce061c76e818b05e206420c5c1070196009c0d0819b04a20d8c0cf8067040606d420e4137820e032c01381a1033609442b183630aca067c24d8203004216fa083c361020e04dc2bf8ffd1dbe062a083c3670351032e0838367019606a62c08edd1dbe15e41b0818b848610720bcc66909822802065c9b9020e00cc06541678cee169a065c0cb13ee0e844f240cb86ce158c2b283b50196003a09fc08313a5041e04189d3020e05e40b2413786d2002c0934107831616e40b389b90342066c1288363026e081c0d480f105e21074023813f03b608040838629037215d2100c19b033e17ba0edc1a1033e20744528045130506a63158164826f059c0bc80f1010615642b1849906d63ff42dc81a10336094423c89b9026e0e0c391872d0d8e3abc0d480170cd105e62bf81670342066c12883630aca0bc4023813f1ffa3b7c10086050c4616b20b3c5630aca0eb20b2c2f104e904de09b89b8827f0da41b5813f021504de0d0819b04a2291c0bc82f11da2011c122810b026e1b640e581eb03ce297c7fe8a3c826f220c7808a1d0d4e28f2093c5590342066c2b2840f014d042e2ac855f06d20dac2774083833604ac1b1836106ba3cac155808304ea0bc440d40f387f62372041c7ef01e6020c02382d3033e0aac0b380b5005e27344f589dd13da27841fb82471d6e05943734107820e049c52440f382ce0024041804706ba0d840cd819d029a0bdc2db80370aca03cc1e88559082d041e0f381eb148103ce0d0819b06ba01dc43887ef04ad020e0d0819b06ba1fbc0ed808300ee095c4384083833604ac04140d79d623e42041c19b033e020c23c82ab0215020e041800302cd020e3f789dd033e066c04182910216125c4f587ef03b6067c0cd8083052201540858497020e03141ae8255139a03cc1c1839901ad03ce148827505a61c9c72f8eb713c1020e3f781db0336067c15580c502ce02d402a89cd0ac615941d6835d04aa020c06bc36901ae062c09b83c501e615d2041c1a10336204c4c78083129103ce2b1836306c2157c2bc846d1f7e0a3a06bc0f301ad076e2ac855f03b613bc21184ec842b1cdc39f8e5503ef19ec0f8cee31d863ada0f7c01b0cd1076e0cd812a82d305a475b41d3803a06ba0d9c01503ce39aa0d4c9c1148a0cb451c41a580f6052a0cbc4790ed906460028559033606742af8047029613ba0b3c19b033e059a079c36306c20d744dc89eb073a3c0a078c19b033e03b4446884501e62292076c0ed134603bc4a440ed81e203b44b1418b831603dc526418d83ee160c0ec418b81ee294c1cf89c082e30bcc274804682d73b040b4ce571dc5059e155810682cb066c0cf8e611caa0e140e78479111d058e74086e682b30d9c2d885851e9505562d88f4a828f13047ea41439eb6083a0a0ce5f12de084209fc559033606742af814d02960bd4276410587fa0e12052c13f020a04f42dd8369014a15d209fc5650abe04147fd83610bc2090a052c13f014a15942af81051ff60d8c2bf85850406126a09fc5650abe04147fd8361027a090c2f0836106d2090c2c38f66814b041409e85bb06d215942af8ffb044e0f4c1b082430bc2029409f81411ece04a42c180f70e3e07b44fb414186c60d841ae8eea827f) (ReplayFast.packedGroup 6 0x12347ee86f10592135c3c242c98812100c0be84b706a5016e164805a87a3092c1e84493873a0fd4392448f8bfa31c46a8448585de072a23dc7210d9e1c6c72a8477839a11d67b581d288430e6c78441d1866e074412b42bb9cae3a620eac01703aa1b1c38c804d02220aea19ec013122102a6373876f0bed029e05384ff0151027e1b5807901ba0bd47ac800f02a6027c19e8fca83bf00ac0ef43178c1e35d216bc4210a060b5a13cc1e703d22b62136c27904da377a06dc31701b511b601a82a70899119e2db83c888cb0e6c1ae443d887a3cd222dc1e9069111361638270858b18bc19a8530815b077c05682c485170a2c4cd413f87ea04fa220c077040110f614681c3838609c221cc2a906b510de7e68152855b1614156442d899a1b0220fc60d15bd10761548415816209d2208c39b032e0d0a207c2710c5e0d847c7427f823a01520cac4af089d064e0ca819304fd101e2e3862e82c7091c0b18eb682d309cc13882d3052205a2202c28d018910060ba8ec687c300741f082b687ff2b443058ace87d3182c54b43e795ea182c57943e187960f6e146835087a30ff44554081855202021e3c3c70797006c00b8a7a878f2ccc0098a86878b0f14572801318f50f1600d8017155d0cfe19f8e190c1e383219fc60b0c1a383a14ccdfd0c1637ea137c58704de0cfc04d82990cbe14c42aa82a90a16099431d4299a0520cfc14c43c38c1a38ea1e0cc4f0c1a311a1d6c90b18a90eae3068d1e872f0ff43a8438d8c1a372a137c33f01360724431819f055209ba14cc2e505e205c412b809b8532026a087c17308f2043a1c4c0771f2d0e1e001837f8b0a0dce2468453089e048e091842d0a52143c806817c86cb16140918535066a19221b1c48d072d0b061b3896a83870cbc0e181c1058206921b0c4b711e10d7600d8fc686ab0bc40e5c273039609d21a9c451089e135c242817c83970afc7bd8ff5033d021e04381ca869f0d3c1cd8f20869f39cc6934349893a06ba1a3c07d0401063e036806708760eaa0a6c14d031e05421a2c3a103da074c5058596867315a4248862e832f11e4798837682db113c26081968207040c0a940dd80f23d04274816d05ea03740a8433387b23dda194c17302990c9e0f481d28473139c11c845281fb124407e8fae8637123c18d4127824e114a191c48d0922333a11cc56b09ce01ec11c431f8a521374202817c810f021c025431b88a600dc093430b88a608e611c845082930524245812a85fb09cc474819e85f301e41ad822f06050b9e080899885bf14a420a42d789460db41e3418f8666063a167cb6f172a08ac5dd42c783be02b413a82c5861a0cc40b842bb800606bc1bb827712e50ae61fa82491d0d0ade00b8a80843b0d6412e821c855b124c09142a3874a05f214fc1e7002a2382141c60d1ac50a0600e8e6284f31cbc6db845b18e509b630b8dbc84d72ec4134c60d175102162c48085085a14a40be4109805e061408441498256124407b814908a505be2c0803702de216c247819d068e14a4131842d09b605f2133c52d0a66114a07dc1cf1d7a03ea131c44f0992114a12dc36b1dbd09561238f0684a316dc16d423d9d5a072a11dc27504e210041868170808f011c4db4239808e0d12118c047064508be023841e8443011c4b64207808e101a100c047064d072602382388373011c80941b5808e3f3a0d4c04704d506960238fc88343011c7f9419f808e3b4a0cec0470575066e023887a830f011c439417d808e159a0b8c04706c904fe1cd8987070104e60ab80171d95049e0238569024614a4216844f07fe0c2a08bc4b702ee18ec14f810c81fb15a401a82ad03ba18bc2cf82cf096e18ea07bc2ab04e903c6334872d06fd03963368739112102961fb83ba8107160476f406987ea2272023c0a50b0a011c10389e4808f045c023817100d203f403d836906c61a9c10481a90405011e2b28563022e0eac041855901fa01a40938499008e066c0ce807b05f206944f283d3027e06840cf806f01ee03c4136813901ca11547658372827305c408bc57f014b03f40528369008e1f742af80fd03360674034807b029a049c2b1819f022e11b407180110006007c09c411793ca045c07e804703360674034807b029a0f041e982b91e1905c607e8069024e04b44f2804707a63c34788817108b229a41cd822082e3288c1cd8a1c8273011c07e83c113ca0f4c2b18565076a3c341c980f6814b03f402385650abe16cc1f7406981fa0da402380a502e216cc03485810fb901a64fb8047014a27941e9878f036a0e6403489b90342067c3b3406993ca011c1e9878f137200440da8399027e275c05281a1033e01bc010801f03c201a47de817d07e211e409c86910ebe228209cc04701fa0f04052818713ca0f4c5018a0702721b3423188b308aa11440e441b5808e27941e982071e1905c68208046814b011c2b2855f07de02944f540578042015a052c0fd13ae029409ec5770b660da43cd40a593ca081c07e85b3008e27941e986690e42222c78689e50cda1adc02383d3033a067c07b8f1108aa029453484590372288a052c0fd008e2794052813f08a213041e183c109ca1ecc5388a0d08de0b4c16c8223149504e67b68a1081fb04f402340cb87e22252023c9e5040e011a045c7b7049210941698e7e808f40d407e8717027e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c844b445ef9cfa2f822f5c62b0bd5177603e830a884f0a44213861f0bba17aa23bc4770e5917ae2b78bad003a0cb40b28b9d01162f822eec56f0aee0a445d5801d0bba17863058bde8bbb05945cd85a781162f6a093c1270b7d109e14885a717062e3c5c0839b003a09c42c585690c1a2e1c0c58455036e109c37745a7852207a42ee801d0bc217ac20386c90b4d17ae5df827505e2182c5e045e1852209c40f4827703a61b2472a8407172a0d345de44078eb639842b4839b080e0d0a2eec2911762182c5d9827502ca0b4c5c98baf069a395c728440788f2101a2ecc4791e6225a21bbc6690eda1c847be83771e662dca2d2c3a10e56118c0ab8f7d08aa2dcc208844f091a2dba2c9c1e11cd50ce62b680211161019e7a981f500cd085e76181c6809700242e84037816e2f445f18217178e00dc100832c806f00dc548858b0afa008410b8bc7015e2c945f1804b17760e6c19c83830e461c642328b3d0e5a3abc03e8b9d0bc23b8a10bcbe300962eec1cd833907061c8c38c8465167a1ca475d80b717a2162c2be8037152200842b68593164a009c007821709222d3414680930b4a09c22c9c04b17760ce41cd83830e4e1dc41fb8be10a2f09342fb435d82ea1aaa19cc0b717a2012c5dd839b0b1611e410bcbe3042e15f42298be31e6a192c196c60b17c90c6e1558338842f2cf431981779d960d7205bc60d17c5012e01b8a91005a2f8c2e8860d17a100de5f18017074200dc36c872b08c6055c7be845517a2113c208848d177500de1d0801703d6162c2be8be30dd2237c1488edb167a11841ae85170e362d3401b8e610d121d6c5dd858d009616542f88087016d02d605a81770f21083e2a78b9c83f307a400e81bb88ee11ec04ac72d0821019e004800500da019c04a887482a318ac13a40db800a0bcc3bf871709d6036c0a841a18c1e2f7a0b1c3fd115e1d22093c60d0add046e0f3897e81cf15945af827304ee09d414885c3175600742b7856b0ad2109473382270c1a236c111821f179e2c8c0048245063621045a54093801200142b6828d01ce09cc10b80e080a303ac0288bb90ade170c00e860d0b7e08e45af8093001212c45c4860717b5024e11c8b5f0ad608041858bdf09820b6437b40519696014404985bd0bba19dc08d40938bba01f42b5856905b62c8c5a58593024e024c5e741278bba15ac2b482db1646164c2b2835516be243c5ef40938ad608e45af86f709820f3c7b7809282371b64366807d0ad615bc2e1860d0b7e046c0168039151e0cb45c4411b8ad20d4c0d0405182c62e2401c856b0ad20b6c591805117ba18345e78239024e2d7c23c88a10522046a028c163171200e45cd856b0ad20b6c5918011003600741f0805116762dd40fc8b5f1ea60a4412288410dce084c1698f3482c72e6c2b5856905b62c8c0dd820f0022006c00e8b3b16ea0a341398271037a0b4c14881e102c5083e5cd856b0ad20b6c59182470cee3ae436c82d317b639c474b41bb8bb2089c5cd856b0ad20b6c59182470b7a083c11f86e70dda06ec5d585cd117e006c5478b3b005a01445af88410bc30a4476d45dd80221d340168a8f002e2eaa2ecc56f0c1618345ef85bf0baf139476a45d1891a049a2e2c5c3175600742e245c78c1615ba2e2c56f0c1a16fc2d783f517b5170e2b6856b0ad217045ec8f4b16e917062bc857716ed16fe5e7857717a107e60ee81f503f22dd22d7c6690e7e0efc78788928b5b19dc75c86cd05a61d940d745ab803a19da2d3cf69035d167e00e8573800210943638e550ae606ba2c9c2d30395164600084250d8e3954196458f848e19dc36c80ff839e0a4407f827488ef3abc36784768ae73dac0e6456f8d0e2f8a2b3c035054e15622b2c56b00f212ec17e40ad806202b22b1c01d0abf19b433487390abb1c8479c45598ad211322a7c24711c1152e1fd824b1d0d151e174853f92f605c2044c8890cd21cb41c28089113508ee2b48502823700e408d823a863309d4326827306320afc0b84287851605c4143829b04e114ee7b783cf07ca05f229cc1eb12fd14de3068d8e8a67315c3058c588a4f149c6ff45058a0a37da293c60d1c09147e7c683248a3b0d3472b88a2895b3c2c35084ac8a3705d449d45198c1a385228ac60d1b79144e7fb865e89a701042698c128a1f135c0be450b8b0a140e01c84ff86a212f615482c6869300540f38348821b002408640858a1e403404241c3838609ca1b8c39b06e23ccc1c14037806e15a4155830104e2125c31784bd050a18ea192c1ed002a06ba04fc4e9013d021601c808484430cc411043138cca359a15bc01d056d0b761708eb4856b144c189427b8b063d4212fc01d04561b343768e8b0362084410782b504be09ec19282dc89f3183c61d44ef9a42182c68f44ed962e08ac59244dd8032006c5b644d3986e092460e44c9982a092460f44bf965a08ac59e4431848e0a7a035c43100d5067e198819e89731614246838e896f1cfc33d87350d8e08ac3c944b3816203da258c3510552161c16344af82ca08be117834085fb01e417782fd04450d9601b836701ee16141b2857485c70a9c03981850e0e058413a82eb02e105860b082e30295128e00f8f2c893b005c24dc39d032f19a43b68721032d126601985850e8d0f262db84e5079110261fd8f131fa90d4e2c2807d0b76) (q (ReplayFast.packedGroup 6 0x15b42b4856b1e962494028c56d0ad215ac7a580b7022e01445b4408180720212028c0b70d2e170c2e0823b09620d445b7802b1502014422a81b702ae020438d84791cc20d0a08bc0b70ada15a42b58f4b0b82062c5a281491f5e124418d802f022d062e05b856d0ad215ac7a580fd0d2e170c0c58b6f031e113c23c83430e461c642328b2d12f6182c5be8887051605c20c7c56d0ad215ac7a580b703162dbc34b85c30b8211540c7827504e20c340db862f08f20cd404c84dd0a7e2cb20c7c56d0ad215ac7a580b703162dbc22a820f0d2e170c1cd8291031e00240138b1704d22cb413e88a9048a091c5b58fdb0a8e089213ec56d0ad215ac7a580270d0a2c5a134c0b70d2e170c1cd826901f9063e05b856d0ad215ac7a5818b16de1a5c2e1839b01fa063c007801106ed063e05b86970b8615b42b4856b1e96062c5b7839b01fa063c596826989ba0dda0c7c56d0ad215ac7a580b704fa2c5c002826903c20a440c58b6f08aa083c2e08469031e044434280b70d2e170c1cd838111521ca41238ebb16d63e2c2b28b5284fb001413481e10ada15a42b58f4b016e062c5b78455041e1a5c2e1839b01d603f42e0807516d60ddc26e8b2d08d2063c02d82d516f109a6148856d0ad215ac7a580b703162dbc22a820f0d2e170c1cd80fd0302073423c86d908a61cac35d846309820e04208846506e2004459683d304d2003c13e8b1704662dc41fa8b7884fb0fc41fb8b71120a0f2403e846f16fa0b645b5426987e2002401383cd162e0fdc5b8420f81fa02dc34b85c315020adc0f581570b4a1c6c36c8f23080d062e05b85c301fa1a5c2e085690ba21234016844f15020adc22a81eb0d1a169459686d912f611a40e6863b05f503f605b856d0ad615a45f18f4b16f502de02080b703162ec411d8b8f01fa083c5ea85d1091a00b42278a9508aa055a107c23b171e07a400e860f17d63d5c148827505a60bc45f387b71741062e0c582690316010405b858b016a08ec5c085691daa17441c3848d005a113c543827d041e0d2213ec27704fa09c41398b33053a03a40a28f488317010405b860d003a062c173867501cd0b9e0c581e9003a1b2472a8f63052209c4111c2771cd5083e148840e8317007411d8b870ba21234016844f1506115428040fd8e361c8472a86cf01cf07a423a8f62816b0aac05a40b781ce010405b85bf01fa2a44093c02d0ba103f607380fd024e02dc2df801d0ade01040f385d1001200cc592860b17ca12bc107412781ce010411d8b8a81cf15bc073860d0b7d039e2bb804101ce2c8c01985d081cf049c30f8577008203f400e856f0bc219dc36c86ed01ce07c45cd40e785e2039a093c23b008303b4020812681fb2eb42bb8baa808303b402080fd03162ea42b38b4909020aa42ac8271005609dc54381d5864a2644755418b81fa03b4020801d0736062c5ea856705522d442ac86db09ea00ac3108723152a07b40ea418b81da010430682a90ab209c40158277151a1294309834481fb03b40208bb705522efc5d2855904e2115c0158277094a2a22077c72b08c617641c140ed81de2e94026c04101de12c4018802b06a203f45a48bad04ee0aa42bb83af17562a1c0bf81ed064a0e7c00a86c91cc21a241c1804d08f203b2077c04101de04fe01584b081f318542cb40ef81f2007402080fd05520d44258809704ea09dc004803105a603bc09f8165031615dc173832d06c2088c7358bb903da2a221b0cb23094a29e2111c01d044639ac5cd81ed15090cb65a584a514f90b9e5af84a514fd088e00e85e31cd62f6c0f68a9283172eec5a68b25173a2d842f18be0827f0104154827501460aa413a856909760b14086c2cb02e103be0208351012e03bc11682a90ad20d8413a82d3096200c4004827701f203f42b2810d0aee3e3c0bf885f0c5d04365dd8a91173a0e744b48f990e3a078472f8f1700c903e622a80ef8082014620e8450808301440208b83171e2e0400e839b0c1a2e1c3058b9101de11e43778455031503be5c084531fba13045c6813f17090106028842700823d8c36c85ab1749010602884271ec61b643958463065a010400e841080830cb402884271ec61b4436386d90d521cac0f481a317623db459980f903d23d8c36886c71eda2ccc23c844f08d2114c36c86930d161cac2c581a30ad225ec31d862f05562d240208a87040a0ebc1a4839f002a013413b80ef04e63ecc48e404183d23db4599801f00820e0408680af174e0fd45d7410d963a0ff45d7404183d23db4599801f08f215a422784690b1625ec31d862f05562d24229852b034615b42b5839906fa0434007802705ce2c742e2827304ee037c4be814b044e2d5c11180411ec9171632582038c162eca086c44f08a625ec08680d9016209ca086c009040503e62c5856d1d560e141c18a87073225ec07c8b4912be04741558491021903e607c8b1d07ee2e9c11c864516ad03e601380f90222080e1018ecc865b0144213826b1ec61b443ac86c70db2118c0f4839b11e6074c4b485970c36110c5ea40518c3e0cb42bb8bb900a217145e2412b873a2a3a028c32d0aee2eac2b7860b0c1a2f7c2df8201047201dc03e8b2309162e6c028812b16950cb62b78bbb016e16fc2f584530bde2f1c272832c8bdf2eb405b85bf08a613042278455003a16bc33485ef06fa) (ReplayFast.packedGroup 6 0x83e69c8d071a6a02a469240e7817a039c091cd390c1634da073c48d082a113c131829108aa126425c839912d21c6c38e8e551cbe073c0f8824917f902f6688860b1a1d0136229844f04c613cc09184b91e86155c01683b48003013400083aa801b110c3b64001801a01342cd860d003a34fc21280011caa1b1c073400d809a166c5ad800d096e1cca006c577001a02f2066c24907ea156205ec5b10aee0b045ad87110c1a34b418c8d48809b03340268d17017a33c2077c2811a6902f600e80bd1a0e0d2469840bd9a620aec69a404d819a2d6c5a9820f017a03bc2be8d130b7a0132092c1e904920fd41a6823d0db211e439e830881df2d6c0668b53041e02f41de81250822158c00e8d29073603bc09b85a900ea2fea092c41108360504092441b83f234a2208c5631a750ef65ad80bd01db16f407643498a1e0592132c49104c90aee12481e9003a16b20d6c1e91a0a34341cd83f508ee0e0205ec36b0aa215d42d880bd1a36344c68c8d1d0a7e340a05ec01d05760f6405e81e9069208ac38f81ad073617ec69543499a0a34341fa8f4e817b342469e80bd1a4d0aee69d8d431a520a061fa8994841f2d6c0668b53091a083c0938ed505762af400a8280857700742468ed5024e0a0620a82910c9609cc13b834908b62b0a107c36b0aa215d42d8820f1a36340c68c851d1a3908be15d834c841f15ac5b040cd8c7a2d6c1078d1719e228cc51a8d37050234941de8d3304be341c0b28291045e01d45fc83f7019a34d21dec577077a003468343bd9a6a0c662bb85b104920fd42ac86e70e6e084c1df82d30982221c18c4281946a28cc31e8b5b06ce3b7c699825f1a0e2d6c0b28291045e11ec03a86d917f23a5c69a425f87b2097c231873d05023e0c7da83bd08ba117c20d852309a9083e5ad8b53041e10440768b5b0ac62d5a208c25b0aa2157420885648abb096c2a8855c841f2d6c5a9848d060e083c2e88009006615b4257856b1a062af45fb822b048e159c3ae456d84b62d82107c48d060e096c5a9855116c215ac6818d1d0456092472c8291041d15ae00e816c801b00340b245679d3a21aa2aecd1b1a52350c685801d0ab915966818d1d1a2609241fa875d0ab21b9a208c141082115761fa8249084a15663b788d28a7f17ec1fa8249018d14ee1b58190815309241fa80a90c8617dc43f83be81530fd412480a9042514ae33a897e8a4b0f64052421f844e087a287c29105e209cc13b845a828308ac1ec801d028112de1ec801d0cd2109a23dc0090e890036006822e87730ee41c244119a163414686839587b23cf4208873508f21c64287844e828312dc79b8140840f00cc1038394824b342c6848d0507b207a423d8124817b08ac05e450f88aa0a02107cabd19d633f468d8d0303ce09241388277041d13d613b8348816b125c05a836489670ff4126823c887b008c21e4415882a114a132c4b308a5067e1ce8968831b06340cf826489db01d4257415782ae227c3744207840e0e4a264c3eb09e503061d080c086670e6c199416d87b205b225ec36b024e161476a86470ae906060c0813f1575120e00d898a83031b2c0c08ce7055209d424184790162114a241c18119ce120c6768eab0e4e397c1cf84bb99f6127e3058cf8873f0aa413a82d3096200c45fa816519ee1d246744181890633b41cf81eb093e11e475581810e5a0a447578cf90c1633ec0b28ce90a7233da24fc48319da33e43058cfb1fba33bc67b83f50976127c674824d095e01d45fa44bb87ea092424f448387ca16142468ed519ce113c09184c1001200cc5fa8cf90c1633ec7ee84af19de33a410a8fd519ed0a0e1418d66840f120c10344a59d5a073224fc39f1d4a1ba2163c2a9087200d455e8ab515ce12c401c803104ea2b8454f82d305e2178c56940358552161c01a82c710cd08d611a88da8833358c64d885b1ac10f7619a865e863b0c5412140b98bd2179418e80b8872301dc03e84190991065625a8194867300cc1c840c18bf60302164c58505921bc20d4cbd106722dca0d2c1cb07ba0b8417481a50351100e4ab8170844b08ac4f340c18dd21dac11240a78182029a0bec17d0b6614ec20183cc88eb0b647c886eb08dd100e201832c88af160412d4445a01614441c444278e7e1c841de84451cc5104679e8e791ca5103e39f855c82db12340b68ed4880f17e477740818b12113c040845287cb161c76a848d0102113a0fbceaf03ed0f6e03d84e704610ebe306860f1be50e9e306890c8707183454a43798c1a35321bbc60f0c1a2faa1b8c01b16710d8600e8b72867308ac5cc432d89be143a0bec3e507c605f218dc5251c1d0c363708c7a85f7183457442e796da0054543427d984609a63068c2a84cf007400b8aca844b07ac2ca422189da2c6a107c22b1db203f20f9c1f302e105061bc849f0e3a09dc0a041f5801212f20eec2e902e103ee0ba824701f506de13386b283570b8418a821e831f228478786f683170f740b841778c162f5208bc02b0552156207ec22b03550216170817080cf08ac76c81b0806f02dc34b85c3010a00dc5c5823b010a02dc34b85c3006e2e2c5bb80fd17760e6c3068bd100ce0f8408b81771679045e05b8697010a2ddc2e1803707b62e2a033c09b0ace15a419c8f5303ea019c01581dd00ba0e9c1468f35044239b2042c0b701fa))) (q (q (ReplayFast.packedGroup 6 0x741a68b9883e31bb436c81f0869b1394228845508a611e44498f1107e20f4c1e442ed91a23b8c6f242db8b3e07a43338211803a19dc37682db05da0d341108e6704ee09cc1698210869b15fc381801d0cee1bb436c860d09e62e82108c21118510bb601b801d10da15fc334872d07fa23441c2829108f209d480d862f05da135216dc369019100de1aa803684a3161416d4037806e0944184c01d060318345d8425189de00dc18484bb04a219dc37686d90602183427a8c61069a317227ac70309e7091c3ae8f710add13be01b8309097619dc18082510c1a2c9c1b485b70b161bb4123875d0ade15d2180c349060112de5698dbb069e3072180c037061212ec12883010c1a2b7c615834f1be10c0601b830909760c0412886770db23dc40f481c5096d0c0647b818307e20ea412883010c1a30ac6f885ff198112ee2c28308896f167c26944998c1a2e821d5c01d17550e466e58e2f02d62bca184c037059f18345df422d83d215ca0b5c16b036504c60f4854e806f00dc2c28131176d009e0138868826300dc27280ed8c4e114a01bc5b706d215d4076803706122edc12882250aee04c20b5c27705a904c610581a9026209dc0b48b2082633a6437286c71d422ea2076c03706120714272825b088208047d283470bae0e445ca82cf163e08fc0e28259131205ac148812d09160b5480d8927045a04c446c403781da2edc2db83690aea00dc112434f802a079c206422586aa2e6201bc25116422f3c0f48225006d03b62eb80ec869300745c940ed8e0603b42be4309977a175c5e9423d847a002c0dd423d80160a04091400b8502002c1a78d3480170a040058b5d0c1a08f42c38d00847b2d6c005842706120a045ae8349075608f2223c3f50887224c2238e8e875718a40b2423d8c1a0fd469f81e91a1e09241a6823d08861b621a4c2810d950c2600583090c1a161469643098502002c2c28d2485030d2427783b90932002c1a48b5b06120a041d543098b0a0c2224cc34909750ee621383b90693002c15d858716a90aee24c82bb16a62d5c00e83488933109c5af44918b0e161467f42bb96a6109c0058b5b0576161c2488d191a0633f40928b6289230aec5a9849116b60a045b1449196a600745ad82bb084e11dc69e42bb96a6109c00585870b0a33fc6828d271a560aec689447b89820b4c2a544278afe002a1dac1f7076a1cb425b43b3889e0ecc228441183c201921d9c479098239f21a7c60d1a9103362dc812880172d6c00580cd000206046898ceb08da324c68e848107ea13fc449802b08f5002e000800b069e0aa413882752036043605e82e902190d3e0058411003a000409bc2a904e209d480d827705ee0cc42c980648017002c0838000801710441d980cd00022d6c005801d055209c413a827705a619a473581e100ca091475c8d0b07b2109a005c01d16b616c41bd846d09fe002c01580310aee0d3c2a0813717d91046066841110dd002e27f800b200910460008107076603340008ce9055211b427f8275191e33dc01882d30902058c5fa43b3800203341d9850308210ece1d9801d0002124408384ff007234147c38d28892300041d982a909fe09c4005802b007209dc76f8abf0a3e349a1d9cced0303140c00040ef89962822066c00116b6033468b8cf1030234c407783b31a4a0e6c00e8521026e2fe21d9c0cd1a2e03bc0008cf1030234c45ad803906ce148411d8d3517f23d9c69985fb093103be0008cf1030234c45ad8d07076603bc69243b399e2124469981230b6204a611d81288303048c5ad82a903020594683418185520ecc5608d35003a06042498d2483030d9c2488edf1a650336066818100020aa41a8841500b202f20c0c0cd0302000426cc2a9012e09d405e82e909ab18e40b84181819a060225bcf0f1ca511de1fa85ae830300041548097014609d207ccf0f1d1d033600080cd055212c40b2841504ea34741f280311a0611e41698d1302c62fda066c00116b6060406683e5003a0aa4258841504ea00ac23c834f0c96114422a89690dde118c6938abf01f234b2066cb5b0002060408383e506d63b7c066439f87ea0e567298f0f077d03365ad82a90962033420a827508ee00c423c82d3072a342c0b18bfa83030e7c0c08cf2873f0dac76f8cf505520e7c1d9867b07c2103a24cc3fb0e8a1dd42f940f983da1b343b480f90649125e26c846a892300e42e9447b802a2af223bcd4302823432000c00116a9117e1cd845d870225e439384550e723b9c2284443888e3a2220dc60d16c910463078d2e877b182c5b343b99a82182c69f43b587ee085610a83be86f305941a08365852213d21abcf0f0ec502f61628274800302f400081ba841f007422c86691e22111c39683b88377183c1bc41ad85a639ba05ec0bd000213ba05ec001017a048a073c2ab092e0c041ab8364817b02f400084bb003a2d6c2af8d470c163512066cd290282341205ec001017a0334091800106d63d9c02684bb003a16f40d640cd8a76048a05ec001097602f406680e6835b0c240d681e9037506b62e38d4081cf2d6c07381ad05760eaa073cd411a1234f40548d26819b048c026c48d009902f600084bb01ce15dc5ad820f16b602f418480cd0757352c3058d48819b092406683f50dce1cdc1df821309820b4c229896104e90c26697860b1a59) (ReplayFast.packedGroup 6 0x160461a804b1f0e3072099c22d188104060648c4280ff08b4624407780ee01fc00e82e681b7050c71c407780fe03cc01b8077084a395406d81e705b5036e09980db039e2b5206dc0db15f901de079807f006e04040f38077084a3954096848b045a0de414b82ed036609dc138827305220b4c0e3818f048e32ea080c03701e601fc03b81af035901de10881e700ee109472a8379081e115c0b78101048e085c75c410186f219b472f81b304ee09c4139829105a6063c080855f1979084603b821108ae1604025867703e212dc2af8ada8423103c0b2829111a22bc203bc66d1cbe08440f384251caa01dc0b781b304ee09c4139834105220b4c0e3818f048e32da108caed08ae160457d85c915aa012e257804b0aa106be0d7822d161106be1fd88d1081a01c4148816504f106b633b86cd035a079c0d78277084a3954116827106820a4477f8dd0835b08b457c41479ec212cc36c84790e7a051c22941438b92374a093c48d1daa0d8c227856105be3d0a080c1ad196501fe03f8101006e05940a18127003a2e9c1fb829107462d245d78175049a1b5a0a1c07f068216e40e2843306b209740d54127839e01fe08080f3006e049c275801d0422050c1fb812d09160dec0e2807f196605d4209825909a624e2108c4eb003a03cc01b812d00fe36d466282111c0513ae079813301e600dc096807f09d5049e08080f3006e049c00c8b371662050e0a181f109821cac3568452824f04040798127026600dc275c67703e232dc3038dd282670fdc2d7412784ca03ca080c0f3020200740998ba50b72049a099c133097a03ca099c101003a03cc01b8265025a122c0e28db31986091c0ba8df5082609646fc83fb1271049e1b581270265040608081cf8682059417885b9084a39540e7410181e612f408042ed884a3954753829105d911fe74b866b1fa9040608082978cee08b40f88dc4820303cc01b8297020211ac5d2855f1775103e334866d1cbe103c33b857f04b611fa207c40f0b9236ca23fc1f11b8d11ae2bf825a80ff0dac03f895e8853162c1b5855f1b8e1e9420dc5b10f350e8e0148286852f04045da4287823a0ec41434101891a0c1a03bc67700ed03ce0798101164104d61fa81350081087e39e8040820321b4079c10101e6079600e8ba882870fdc1238142834f3d9410d85088287050c1df81a70e6e395477040f381e604020f1c60d1c9105ee3068e2e81e700740bd80f3175d05ee01b801d174d04d639e88dc81e7133400a80f3049a0fec23f873702ea05ec7548e550ede023c7b08e970bea10a40f281e301760a5c34a4101843e2c840808037043e2f0c334877707ee01c409a8165052223445e9413587ee145c6ee4071848e3a3c03881351d71087e080821f006e0e8c38243bb9f0e317a1d1c60d088e318210fc037020219dc36c83a30b720bc40b28273039f0a4413b81cf048a087a1d1c67703e219a439f88bd07ee23721a3c67b06e90c9e6258f8718410b062bb82c082372a9462f811b184d01de70e88d103e20a4403b410184d6040401b8347064e2c845e18bd107b219a439f83bb07f62f4a193c03710da19a439f83270da603cc5f043478b7a0e8c1a38b20874700dc1a6886d0cd21cfc30680f317cd0d361938bc2843f087c733408386ce020a1a3cbd1016e16c41608bd30f322f3a195c037064f18345e542bd987e18346224101859e2eda050c1b3064e0e8a03bc1651b8100de03b844100ee139401b845308f22c5c08080a102322de2080c101006e2dba080c5d700ed028603b8037068e2daa03bc101006e0284235807719e1040601b80a108d604046784037857a01dc15e8441006e02845ae42bd82020af401b8b56857b040401b80a10656007415e432b96ba139476a8b58857b0d345ae415b80ee040208cc1191d86058a06dc5cd07fa08ac12485cd00e219a42a784250f322344114832b0eee07947548feb057a023a050c4ef083601de27585df00ee0da406d82f30142056a1b2c77f06ca0d6a277c101083713bc20d410180f613ac2ef81010a6a0d6c179899902a501c61238070820301ec275836901b60d6c179800f0202054a12ac67916d9043e1fe8163021e095207fc24901fd13be01b829e88d700dc180cb73053f18345bd4211848e01041fe86931ec906e600e850c835b33242e48bf0806f0d5401b418b87323b32043c67701f500de043803708822ea45cc801d0cee110407dcbd300831bb436c8249035a394201bc03706020dec00e8499045a16dc00e860d06d21e545ee822b00821e6a043c355010e2c7407d818b010e091c14f8a86831703ec542834f173d03ee108808709de163c008801917522ccc27282011fba3e94145846b110e002423c818b050e2d2407d829107f209c406c81b889df021c5c944bb802a079c33b86d905b70734148827104ee06ca108c301010f0d5416d80870b3e07a40f38a8e810f0b6c01b8211003a0d343348677084a1cb436c868916422a3400e81e70b1a0e7404342e595ae2c144518b0285b70d5401b82db05ca12ec277801d069913be00e86770db22c841238f71179d12ee17282db003a00dc1a684ba89ab11e422a80988977308c6ec879917a50b9601b82db09760da42bf8edf09aa13940a4888708a608047d280050012410c31582e504e2062c02d901c89ab06a400e87948977)) (q (ReplayFast.packedGroup 6 0x14745e9404f97a202dc5e983f5049208bc0c7804f018d03ee07d80ff045a04cc00e84bd05cd04ce00e8ba4823708b407d40ff81f6027c0f2822c81f7003406e83ab0b4d037601e84ed001a2e6a068c4630bb20d0a050cdcf04ca32da04fc03d09da027c184822c813f00341d585a711ed013e1e98227080d007e57f860d15ed003600682f9001a036c06e801f001a013c1b28a8c809f013c20f80898116030a027c3650019007e01e800d06b6013c04f80a101a2007c2b8808904d60034096863d01f627cc5ea825f17a20c645e940fb8116241a068c0fb013e0284135849901162cfc22c820f02350286006803d00e6028434780fe8143027c050800d0efe09dc5db80830352399a050c0a1174a020c0c140a1801a1dfc13b812d026611640d686690ce2399c78886770e421a8411483d707aa1b344b480cf01a212a40ae86bf014106b65ca808310fa2e72099c00d0efe09dc5988b35010612fc733400d807a13b4099801d003200dc01e800d03ca2e9c1a481ad035f050c5d741ad85ce2e9459985810752125c103419388ee2e7a0c7c21f1e7905ae0418e22826700f4276813302d60dac064818397263e1c5d64133807a13b4099414387ea0104395873d072904ce099814302d6157c23b836b016e106c5f041438cee05ac01b846b0306050c6e9418380822e5a0b5c03d09da05aa0bdc6770082382a0b5c00d01f719dc07d8b98826700f40b5817b007a13b40b58183026600340c78db701063e1c704418f807a003404185810066063c33481b306ea09dc6ed82d51c81063e581834705c905ae0c18133007a063c276819315c236cc0b58df88327064c6e4814108d638b20c9c08b0851063e0c1800d007a2bbc0c785b900ea16420c7c00d15de370c0b58e22830700f427680ff060e12340068b99001a020c0d4879481ff19dc36c8bbd01fe2e520bdc0330b020dca099c03d09da00dc5cb803702660d9c2c08edf0359050e7c38e38826700dc0c7400d86120032061c60d16210036099800d030600dc01e800b0266050c00681af0106133406186770cda3a3c18286d90d6e03fc0c9817b07e606c452a8ccb0a82120430682d7064106c633b86d901fe00bc14384bb15cd003601b800b02a600340d886771f0e1b6407f8be0801b133400641b1810619dc36c860d01fe38ba0a9c67700820f0a0a1c037001604cc0a181b102a604d428c4153826606c401b800b0286054c0c1c08b1f0e384a0a9c1830106054a0c1c4cd039e03940c1415395c2054c6fc41cf8cee1b6407f8df88363050c01b8133035f19dc0208e02835b19dc7c386d901fe38e20c7c08b1c39054e0f3852a828700dc005813306561334006803700160cac266803d02a6050c22c818f006616043a1418f841618341c841438286160401980830cd2022c1ba8c8a82a700dc005832b02a61164167830708f20c820a9cb35010612fc3ca400d82360c141b6800c82872ab40b58c7e826700f42768498823719a4747874b0e4211241be896882071304194400f85ea01e41b584e9001e3cba033d02302a500f601b803d0016036c03380dd803a09aa04fc0370699022624c8b98801f0374007406780ce022401b803d00161dfc1ad829104ee0be422d8c2518b6092444d4089807a00dc005835b05221dfc13b845b05f223044688de480cf02240818037007a002c04f877f04ee036c08d813302863154629824900cd050e01b803d00161dfc13b82f307760fd4124889900ce03dc5f9413385f209f208dc09f006e00f400580db0236050c0998c548287027c08d8037007a002c48581338efe09dc12480671649046e01b803d00160be41ad8c1f06ca2a7431583068207022404f8037007a002c06d82f90206046c6118c550afe0c6208dc037007a002c17c809f04d215fc18c890a820700dc01e800b0112027c04180db0579027e01b803d00160d6c14880db013e23040a1835b05221dfc13b82f902660bcc17c877f04ee0d6c14883f71132040c07b811b197d050e01e803700160d6c148809f11820dec06d82f9038a096420981430aee16c41fb8ddd049a1f343cd41438aee16c41fb803700160d6c14882f305f2226446080f70f3632fc12687cc813f00f401b800b05f2036c04f803700160d6c148877f04ee0be42c781030236242473341339bba376c08dc3fb049a3a5c36c86d10daa1cf436387711e3606c2081c8d11bd5027e2bb80830b62071412c84130f36027c6e18e23048e0fec3e6409f871a091c3e683fb02f5022601b803d0016036c044400f813e040c00740db9e5e0bcc0a84089806e0f0406d8037007a002c17c835b052202246e782471dc61b543b88e3507fa17da044c037007a002c1ad829105e60be404488c1023502262408088823703dc65b40db806e0f0401b803d0016046c17c8e1d01063ac406d40e78b02039a08dc037007a002c1ad810185222342079c3f511b901de1fa845c807b01dc01e807f803a2c7201ec03701e601dc01e807f020211dc1168c5a80ff01fc080c101023611dc61b411b820211dc2af846b18bd04060e786770db2308407f8c4c807b01dc0c7813301e600dc03b818f0202160422b8015007a012c1938f010286157c36c811a826700541168379184a022c62d4101802a04cc61e801506d630bc2af8100831f01dc53c807701e612f458f414388ae) (ReplayFast.packedGroup 6 0x182c6ad40c180362caa040c01d16d101367938b8a806709240604001800200cc1bf4001809a00042c2848d039e3b5422784d709be0b240f38f4306c501362eb80018102013400040818102000206bc01b166d027e00b8a8a808b0b643a4400186f6000404f8045181a300c24683e503360dfc0e7844f17fe30040168f1d181611540ab8a98808b00040cd80d7038a000412c809f008a1614246837f1daa073c2278009005a135c26f8455040a131416484b91e860e640be8221047e1af4269897681af027c000848d07ca0dfc0e7844f182600b460c845502722a6a04fc0010262000406b809f023609e40cd80e519ee091c6b240e59daa00dc26b808b1abe161424680e484f3046c000809f006e035c6c8819b011635a208dc001013e00dc2c2848d06fe3b540e7802d09be079c116409f81ae000404f85d70a16046c6a8409f813e0dfa06bc001039e035a107c5b30581073e2eb8581091a3b5422784d7059212e47a1827881cb0b2407240d781ae0074022811b000104c62738ed4824f0b640ed411b8b0a123476a866909ae1c8416481ce81af142c02280010336049c269811b0262035c1bf8ed5005a139c55e843119f904c66ca8db906fe3dc401686d91e022b4a093c01500320dfc0168aab0b0a123476a84df03cd046e6df8da502623842022c5d7000100f61078dd680030524000803d01b60114025cd870c163612022c03d01b6000413e803d0b0a12341bf8ed5089e00240228217024d0116000804506fe00b457e850b1b4e10c46e94045807a036c28580450002012c2c2848d06fe3b542278009005a138c093811b041e10c43058afe841f182c6ea404b8002142c5c24045800236a42c2838706fe3b54126802d1602257413b827104e6049c14e8044807b0004140803d1b06301c64f8d6d00963554246837f082a00b41488ac9002e2342025c58904be012a01ec0010a16083c01e827d98a2182c627420f84fa161400e828106f60a1c66c8323046a32bc20a820f0522232a143c01d0cd21c84143848d041d0a1e00e86690e4200346d3848d06fe073c00483f1095e1d446cc427d9c06367c1bf834f005a2b8a123c24701ad09e61d2832c833716142468ed506a6113c26f83ed071e3d0c0cd425f8d322e9a11acc9f001a32ba01ecc17007a301a000c3b7000201341db80810003000411a816c849f114c264844e846b00b41bf422f9ae2005c566422d83722a9a0facd75002a2baa06ec0dd1701060e26e81831665071e56980151abd062658e801b162901fe03f8b1682ab055454c801d153d055600a80171805037600b83e11505027e01c802d1e323542048c4d108e901c636c86ed102d00061db800100e202062c2836702aa02040fa407180020edc026c081009901160a280e88003000406e800d008a30340458c01095e00241bf4045800203740228091008a037406d848b076e000415d800d087e0dec1fd8071013e326c20c8ea709820a4423f40f58cd63a5a048c00d04ca3292022c3b70002037406d82bb001a05d433b866d084a1b6433981890122123420a837f0522002401680f5095e2b346b28247008a071a048c3fb012106763058c3a81bb03740ce82108453182c607419d81ba067410ecc3b0c1630e206ec3b701ba01362468ed50b0a013427181e7024d037610e80dd043f35cc3058d7481bb12341db85851daa130406e826301cb19a439081ce81bb039406e421d833a123400084150522234470a860b1c2d085e271811a8423303c3058c10841f098c0e742078c1632a20ddcdbd0c1636fa028c2dd02e100061f281bb0b0a0d9c00085b100a215d2000c3b7000206ec0faced50b0a0d9c0938647016215d479a857c83cf113c4bd84690c760d2a0e7c44f0ef20e3a0ddc1bb1b4a182c6d141bb891a3b5422784c108aa3a3c33483f10e423dfc25c419d891a3b5422784c108aa3a3c33483f10e423e0425c400180020edc04040fb89822822040c5790b0210f409340018a160002025c0390102113423c88ea8003162c07d8457033a16040008cad196232640258141195500062c580fb08ae06ec1db858b01f6160422b81cf01b600040f3814118261be46d041e79b621efc60d41cf809606ca0ddcd590abe35420d9cd9d0abe36520d8c58309b106b61708546824706ec09141a9849e02120c8c43b1eb9063e2bf853a8307007433c41798b6a08d20b7c58703e901462de805082db0adc173415d8b761772006c1a30019052e00b89748267005c24940fb81f60f945c44125851e0c5410e410187160bf419b898c81ff134450440fb81f60f942c0836b01fe353c6a8819102da356207fc0fb07ca0edc2c0848d024e114c1bf844f0982002422a812504c603fc080838e824b113c1db816f09c62dfc08dc2ef06060e2c06f8999029503fe6d08a09182503ee1f280fb1b5e182c6d640fb87ca0edc0b780ff17fe357464c80c701f60ee207fc3b702de16041f280fb07721234227826308aa0e3c07f810187323b2c4b440ff995a36940638c1281f703ec1f8848d02f2114a07dc48d01bb16042278453071e12d427184db0545031e16c8236816f07ac4b3409f82020592027cb73001b03ec01e804f02360074006809f009e00dc5d38125175d027e2768b92801b00dc00680dd178a050c5ed404f807a027c01b8bc3001a2f3c2768b99009e)))) (q (q (ReplayFast.packedGroup 6 0xd540b28291054e018c2128c071186355207cc217029d01b607c806d02f903de154838a80db03dc014811f1ada01b40d8898b1b01047e05480290223057405881ca821f041c0be410980f20bbc18188e90249040e13280a881f311dc05440f78a4200a201fc24d026200fc7b2402b80220f84015874d0d3103d626886c080c70fd41db80f900c503ce097870b1ede3fe420b40d3822a1c2a054c0a91b1200a40698d8301e6329424080f5181a0fdc3078d9102ca0be4148835d19ed03ce01482ab01e503d601484ed0fd903ce0b287ec81a702a46c4802906aa1fb2054cb73056e00a4276816505f20d540368291047a02a4240805b0d5605d460340a986aa0be411e8165052213b408382ab193e2fbc64c80f501e502461218980811f16ec03e835904ba3f6a039c52908e213c2036c3f507fa301a031c5cb11260fd4603405b899a39f2014c02916f1010e00484b0805f07dc10a872d06ad00a65b5802906f6010c1db83f500c6104c017807301b60a0424581430122092c02d82591326326202dc0290086018c01780730122092c1fa83b701b60a040a1808f09160ecc1bd841301521efc2f1817500220f841698611127200ac13a82730732074402d806c81530ecc22a83f5015204fc1f040a988be1d5465080cf194502460a18bff08ee04fc0aa408f993a3544601810b0bc500fe754836f007d01ce031802f008600a4047807301520ed4072408f81a6024409f808e8123092c1d9845507ea0edc64e8d7501220a0409f84b106a20aa4563800904ee09d425682d318d2152c78380df0205034e601813f07c2015454c40cf8b06096a039cd5d00e63c3c0f8408f87c211da031c04307ea00a416a81431aa202042d74055873a01da021cb6d0086097c02a8c07013a2b24045813f1aa9015604582d51aa9010e0178b6d0052010c02a80631fba0804482807f168a11e40ba83fd04960a541c2406380aa05b4108824b011e018c5be80cf08f2114c2608475093d033e0b182d9021d018e6548c8f00c60b6402284790dda114c35d84c1040d023e008836b00f6139c458845308f204640404055802e004422080af07fd010e014805500863f7423c80d3162d010e02a8029005e010c04780cf01ee0ff40848751021e11e4229841d0116339a087c119027e339a084c0cf024e323a07bcbef17ea04e409f8bfe811f01ec27380db08a611e4047821080c72fbc08c813f1931010e017805516da00a408480431fba11e403180d382c60b4c0a840438086033c06980f707fa1d4448241098086080406780d301ee0ff43a88219157503de24d8a9881a72ac46478bef07fa0114456858c819f33ec60883971951010e03d84e708a2114c22a84790086023e0b182d3086e09d2021c0431531018e102876c80ab0b240148b6d05aa022c24d8ac480870e74377402f84ca00a6167802f0052358c6b7813f1aae0d840454029805200bc2a1804300aa0edc1fa85450c1e2264306801b0d6208f40478b7c80ab0154240860d027e018c0088d850c1e02bc03980371ab501ce10d8d5c80c7022c6ad4055993e04fc64c803700c5010e64e8481008635b43078e7d1ca635d4266872d19d63abc1ad82911c9e04fc6a84043993a120409f8d510232300c16080ae807f1cdc79e402996e6150c02183b7005e00d4014823d01e6133439a873b018a0aac07b869f0d7209dc1698135027635440b9827f00aa319c247811108b2033a014c02f008600d4014803f021e0474014818500e6058413f83b1053605c201fc035007e108c3078c6f0036111a017c02f1ae22b341ce822f1b1219a43908f7d1b1d00be1418b6d005e04cc812408f9d8a1dfa01fcd511ade108c07b8d7505a6132c15c402f805e010c01f808f1afe2b240698c9e811f023c565826719e20e7413c8c0905aa355c01b87cf1b19023e08f8109002e22040aa808f157504260f381090a82023c102c39d1531079e0f38aba823f0b5408f8017073a150415e41e7873a1504647403f9ada35bc01f8d51006e0c5a01fcd6f05aa00fa08fc2211589010e01a817c805f16640178042821322045588bef013b0e7413c403f958e300c64e83fd007d010e0ad819b02b6010c0f3809d01a7005c1ce8540813b056c031c60f1951010e0ad8316805f056c017804300c602740f38aca813b005c10c406387fa018a021cac7180600d46a880430115018e1028c08805f0da43b9809d004a034c017818500c6095c1758ef681a70da43b9801107e2224c23c810901a6047c18f82cc85ab00c425842cf8a6e3622164c13f02f902a65ff80a9182107c61fa83bf0e6e395415c8ec31c9d043e15580f708460b4c0f882b9021e132c60842c18022022a04ec2e301390af60458c988437046460841f197fe35740d3c4cb0a9500fe01f8898813b0a9c0c288970e0e0272047c3fd0496069a01fc3fd049600fc284821b011d010e1fe824903ee07c439686930702010c04742bb87fa226215bc24703350a8e0048200852f114426a8452850f11e404c427d81023542103c27d08de081a13eccf908de329a13cc3fd0e49091e306860f1b2508fe3078d7c844300dc0f342058c1e30420f3c60f15a105f60be8b70809713b402541cf9afa182c6bd419b9b1a182c6c5417d96d200dc0abcb7d0c162dea09cc6070f9e3002098c3fd11f1046e1cd819681cb) (q (ReplayFast.packedGroup 6 0x16c05e403f805a002c000803f020e04d46e0403f80860802016c00b000200b401ac149198500b60058001005a37d4075800b00020114046809d006a04fc0844035806a00fa04ec3db09ce01ec2288351012e0aa405e83f90596053406f828e811b00046e680538c16372a022c00106d605740e5807d09820b4c02286f7002200544588a88808b0574273803f8002344a01ac001177a19dc3768045178100b60008351055204fc083816f04ea08041698e1d1b822bb43a48f010dd9002e029802d18aa00b4029800b007e311c04e813f02662a82016c053005a00d408b406d803a03d201ac02d00a6002c01a8107026a32e2016c03f00a6002c00e809d011a01b4016823d055209d4169835104ee0e2c07387ca805b0fdc33486a30b0e0aa4747872d048a13440ef802c80db38dc71a82a907fa05846e7838b047a19a4348898b0e4a1cfc1228e33073a09ec036408d813a014c01f800b003a04340a183f7003a19a40ba86a30cda3a3c396873f0eee19cc26184c70a4a029404683d504c206644c588930b1a11f405d82d10d021c4c2f98a6a821b38d4154843907fa08f43a881651b9d0276029850b176d014e086809d00a6002c00e8131088e183c6314131801604d4005801d013a014c01f810702a10436029803f021a014c005803f020e04d4610410d8c1e314204ec17700a6161c15484b104e209d480d8039183e0594086405380160074029813b0139049e01a8107197d027600581350016007401f8053013a04fc3078e3d026209e204ec13f020e2b5404e8dd280a705dc02940ef8a16387a029c13f007e002c00e80530a1637046e482a901de238c13a8dcd05e608f2029c03f00160074029850b027200d41548127028d04e601a8cce80a7002c01f801d0a1604e408382a904ea0e2c169842700a61bda09cc50b020e04e430782a904e238ac13b851e82ef04d40054117806a1f0a01fc03f0016007408b822503021f2a02dc2cb00b5053e01a8c90807f002c01f8135803a045e154814e807f00fc0c083ae81cb04b4051403f807e002c154827505a60394154827104ee007407340e586aa09a42588009027e00d41aa85b7003a03945598669026903961aa84810c1a172c6f8403f801600742c382a904e209d413b82d3007e045c07280bc822f0aa413a82d304e209dc2588039003a041c0738c1e807f0aa42c3803f017a0aa413a82d304e209dc00e80e581ce0aa413a84b1001209c4165805b0072183c6e6405b92ae16ec0be403f855209d4169827104ee12c401c813f0b0e1c0c083801d071a17540ed860d1cd615bc0f68af08017002c619803f1bfe382c154805b02c236dc1c58d1714120594267405b827e0392005c03f0016045c6188c37006a2fc4240860f00b630ec21c8bf6822f00fc005811702ee183c09f81f482ef005409f82c6822f0aa401a817708720e2c13a82d3022e0fdc44c8ccb199a069c6594177847a10b408bce030576331203fd0170b96380a01fc00b007e30cc0f2831b006a331c0ad83551a2e382c1cb8db6807f00fc03f84f905520d540a78c1c807f05dc00a8117027e00fa08bc587022e0b1a0bbc00b02ee0cfa0c0c2a90b0e01f44ab85bb017a09c413a82cb02fb06a40da4177855200d41aa866d04e209d472f827705a639ac0f08065048a084c6dd82bb196505ce0bb8bd6807f183c01f416d84ea09dc16985d482c309d416981da82a330a461083f50a92183c11e84391859053e138827504ee0b4c0734147871608f2005c00b0a1600540a3813f15dd051e00a813f0b4504e63078af4822f045c381400b8016142c61740e79d7239ac12284108017142c5db850b001603363078bc0816b06a413a400b81ce14142c4846d0016382c6638dff019a36dc3df84390301002e0a38669084a1cfc754803906ce08ec21c82a911f602d40058f450456091470081391c25051e1b3823b11ea14520a1c4390479039e073850482770fdc22140958e42025209cc40903b504d61ce872d0e4216347cf8f8282632c041ce8e0682532c341ce8e10801f003c636412791c63352092c01d1765047e1fa80150b5d044e0078d7881cb00740724109802a2a22081c86708e624a207ec22b1e2a03f207cc0a91ac1039600a8ae4816b161c27e406d95ee01a4582403f8c1a2c4a016ce451c1e2c1c1fa858c801f00b4000800f16dd00b6016803f033600b4123803f85e20594139803f057e0a3a016c02d016a355c6b180e518d500b65b5802d04aa022a016c06d01f22da401684b081f3150c07c822d011503e6036850b16d1039e2db812881cb35bc06cc01b011502d6285806c80f3039c05a406d80c616846bb4063801e2de201fc4ed0b720d640d5810704b900ae0898e651e6612b2007c0a90052003c031802b07ea0ecc01f8165095e0d041488009030605b403f80d9020e09f40a3824d03c2062c454403f80560edc031800f015200a4036810300f20a0401f8069114e1cdc23c8e55082a0a440728e97045100fe1fa8c111aba35d401f8ca880f301b41d9807907160c0c07c810880db0edc5be806d0502229c23c810f883a114a036c01106d601e4458816c805700a4087800f005205f4015821e80c7003c054802900220dac34e816c801f02a4014806d001e0d54140806308ee0d542768c07020e3554303823480c702a4014806d09da) (ReplayFast.packedGroup 6 0x8c01e82f706220c3c07081bd023a078403081b7039a1b5472f809702d2084c03d82450466016e05583f100b6098a04bcba1011b182c5d1403d813a0a3400b843d0af215ec03f81a3094608e401e816900f72c9c3058b28807b00f403d860b1bd237bc1998c2c80f71a6c18983331855005e79a828d04e2008c00b899f0119005e04e8001002e2e9400b807f013a10f479a828d04e20cbc0e280230af20acc05482f705221014074814508a611e45d8860b15d602dc708401780fe027421e857b1e6a0a34138832f038a008c2bc82b301520bdc11c8291000203140748145002e025c03d83e6812f025c3058e2a802f114422a845308f202d414b8015002e027c1ec8a90816b1984377839d0252182c58540a9861e1822052c1bf1fd20902051c36b0f610236170891505860aac04689148143008c1af81211229027604e807f02e5027603f8376812f068c3d1843c811b156c074407b91be01ec36c407f80fe0a2c4438023051a09c4159817081030e6c7aa401792260d0a00ac017002a237a038c0710e561cf41cf407f85e23cd203dc1eb0742052a036c24911ad016e23c84a480b3018c0e740559782182c5df405186ee05ca027c3af0f9501260928b7c808b02045c0403f8136014201cc063022500d616a8008805f00bc14f80091aae013c0ab402f8002018c5b740159d5e0252005c3f7005d00260058009002a30246018001180a04fc24e8a98802b002c0048015006a35bc0008d6a806b0054154800b001200d40008275021e04fc24483e1007235840b283dc80730aa4004800b002a00d413a82d30002076c6bc40358a1635da00ac00900c5002e00484e1087e02a4005843f01520aa4258813f04ea00e41f082d31af2076c07c8165047d002e2858d6a8013002c15482750962000c1a8816f027e161c04b8149021e002406d8015058900262c382a904ea00d41628351012e0b2c02d806503c204fc0048155044500d6005835102de04fc0048107040200d4154827505a60d4413b813f001205540734035800230a460f8c21023e2a72016c55707dd002600581490016002406d8351012e12c42c382a9027e043c05e816f000609d400ac4a705960114225814500b10026004802d001605241a882a9027e043c13b827508f20b4c01f8163192e2ae400a81d5006a3384671813d019e3364672806d199500fe005810f08f20aa413a835104ee04fc2c3809702920024016803f047a012405e82cb00b601940f08055197e2ae40d881d519c1015608280550e461b1c0e9405b866206a417b4055998a229c6664049827e10fc093810719660284559801d00a900fe154827506a205bc04b8201030203940a74009801603ac01f835109620aa409f810f04ee05bc253800304ea0b4c00480450896051407181b901cd0026005810f08f200fc01682a904ea0b4c0b1813f001208f4024805b002a2b9a02dc00b005a00fc0878479055209d41698163001208f4024807e80130aa413a82d3021e11e41a8816f04ee04fc2c380970416080405e82f705960cc403281e1041203f409e8d43161e0054004404389a21aba004c8a1052209c413a901b04ee0b4c17b8e6b0dee0cc40f084c103ae07640048230807f03ac016800b06a2025c2588587055204fc0b7800304ea00fc08784a70086012414080db008a02f40a2844b05960166071828e809300740878479055209d4169835104ee04fc37b86691cd6172c260872103c211440328455048a067c3518afc8087002c0878479007e03ac021800b05520e2c0168db51b760d440b78e7d09820112021c00b000200fc209835104ee04fc15480eb005a122c11e841502ea11e4253804300b2374c56e83f7002a212407880491cd501660e385ca808712241548275020e0f7201fc00b055209d41a8816f012e03ac100818100b6028a01ac16d04e100b60058001006a023400580a5006a027401f8059005a0edc1fd824b1f0a0a040a4807a806b029401f8035005a0edc005800100860a045de80eb003a0d440b780fb0089029601f8035005a002c00080a501ee02d41fd808c816b002c02c83b70002122c140889d0e6a1b1c05a8351027e06c413b8ab7064a334205ac01d054e1c1c05a8102814b00fc01a801d005a0edc005800101ee0a040528e31021608da052c00101fe2f0201fc035003a002c01683b701b60a04083803f026a027201fc0010cee1bb41a88587055209dc13a8e6b05a607840ec82450d22084c1fd8dc8806b002c01f8034811b052466a40598002052466b4035800200d201fc00b000237e401683b7001600fc02c8043050203ac046807b86a20aa40b7827508f60112021c001008638c46e4813f018e0054578404380020fec02183fb0ea203fc6e6405986a2161c15480bd0362016420a4043802a010c08584008087000409f8af4807f002c000802d006a0edc06d8281000205d401f82a904ea0b4c6fc83fb0ec100fe00081071b6500b60058001005a00fc0218139014a0f6c273807b08da0112052c111013a0074000814906a2161c154813f017a335c64a8277156e18c416c83450baa334409e8cd2813b00040a48cb4808700fc00580010086388430580ee808703ac01f802d003a002c021805b89ce01ec022c45106a20fe4158814c808704dc0e2815d039601f426084e705a61bdc24883510552))) (q (q (ReplayFast.packedGroup 6 0x22c3908b051c8632242ce816b0029006e00b83c7003602d428a401b8016007c6db40078006001c002803c800f000c01e80070035007e005817a800f16c43d88007003e01fa00dc01b0042126200dc01700160084001803d02b2006a010c021002e0f1c3068077011602240208e148043002c00b83c701160054644401f850a0acc138401b9b9e31d46ee8dc31bb22b5c1fa833c800b15ec034807e800700f40018355000a12640058b99000b002c00b801b003e015c0028076803f002c00b809d1911006e00d808b0016028a00dc0330006007c010801b015e18342c78c608037006c28c4033802e002c17f800306d200f42db87b10066015e02d808a806716dc0ad81c51c7e390c7058d3508c200cc03c825102fe336c03682590a363152019c01b00c2388a00fc00b002e007c04c8057003e00cc045405780060da401e85b70f62007c06185190c1a01063d08e468067006c00982fa803f000c1b4803d0b6e1ec40058017003e321c6428033155d007e0018369007a16dc3d8800b002e0f1404580159c7e390c70587871609000e01e80410006002c00b84991b9e09b404f400380e2009c0014005802e01ea001c085000602940018071010a15e40058017003e001440a83c2800b0f2c0098c7880070054038803d010a002c00b8057002200140018f25110e021c2c7857f011602a41f8806b055a0e4c1d280a70759015e0388057007a01fe792807e815315245b140a58022054a00ac03d06b60a7400a807e80d701ac4324085810a01c4013c579004d021e062828502e102160058017078a021a038c00b010a01c445e8dce80e301c400b800b010a09b40d1809f0a2a3a54306887d0d35027e63a8ddb1b6e006c3ab40858016005c042809f0a4e153400d8152813f021404f801700ee01ee306807a813f0214005809f0116028e00d826a813f146443e81e2813b005c43240858016005c0428c811c6a03646ff40858016005c59c805b011619a4042409980ee0f2c18640858e4239047218f1f1c1500ce644803318f501c604c80710042070a038c071002e198c0388085070502661428289007a01fe32e817080e3002c5cc807100fe002c010881517a501fe005801700b501c600b807100fe198c042c60d1742004c33b86d90c1a2f7429c8be680ff0e0c038407781162192038c00b1786002c00b8ba917a22f543628b3880d72ebc5498bbd09f62d3a034c28503f50186765846480af15e414281fd0381010e306860f1c9500f6028800b80160054337807f02e1005614490268017002c020803d002a2d9201ec3bd002b002c02080930016010400a8017007a2ec403d811b17b900f6005803d0af2002c47380151796002c00a8043152a04cc5f340438af2239c00b83c70cd21cfc7028bb300d22eba00ac00b002a0106792816506820a1419d8170802b005c02b80430016005401e836b00421a7400d804100fa072c0ae8e9b05a6130408d8b230dee2d2a020c04308c2006c00b800b06d60054010869d007a01ac1db824f08f2010402b84610c1602645ef404380160dac00a80210d3a005c03083b7049e11e40209017033901063128043031100f60598289050a05c417482a4802b00f400b800b00820052035c24f050e2f1200ac3c7014a0594148806b14f6005459d406b83de065c04a812a807b005c005803d00c32e9c1aa82028083005c0058061014a010202bc60b16850106005804100ad01861b58ffc80af15e44738ba68083005c01ec3c708ee2eba005c00b00022e540308017001600f4020807100ae01ac5cb40718016025a030c017001600f40c9405782362e6a020cb9300170104005800116b1002e0208b6500820274000801716ae015c0058b5b0882008e2728fa5010a0f7c1f58fa3082e119a005c00b002e0304010806100460e6c03b8b6280c300842bc807116c5015e1de80418082005c000806101750106020801700f602da020c09d00ae02a402080aa80d70dac0634041802e028c0358b3f166e01042208fdd0e56027c58a406b8042028c00086c30196022c0cb83d303fe2f241cc83c908820a8c7ee852f00d6105a051c6690116157c04a8be117b616c405140cb8cd21b0c04a83d3178a0f240658fdc8157027402b80ab0153005c054801b019e2cec1cd8b3f00821cac1a1838108f20fd47ee80d6819f006c010836b002e15e459f807101ae031e2db87b08153005c0d78ba708823f740c4847902322eba04fc4790209015e04e809f0406015c33480950bc1015e02b8227011619dc376885917d1027e00b860b0c49027604e80a9013a2e8404e8017078e2e4c24d809f1551027604e8017078e02ee0458001177902de0458be6813b005c1e3809d016b005c1e380ab81162eba054c001172902961e38197073a0fa2050c2031761027e0f787210b3a2a1204ec08b093a2a4a049c00100a90216250845280ff0bac152407b9762006c5a04061966a006c5d2405b86e22ea201ecb9300362cc2013c02103fe0292011cb231e5a2d7a00bcf35051a09c419780170046267c05080848047027403f8001007a0a6403f809d087a00f400b8f35051a09c4197829105a60dac01181bb02d2087411980270946024c17b811d061e06dc0de81e100c2073436a8e5f0426091402d403d813a01fc0008055002e027479a828d04e20cbc14882d300fe) (ReplayFast.packedGroup 6 0xdc006803f04e9004e5c68069001a09d4169800f08823f7402f847902c60052006c00d000e002c009800f0036018a006c00900f200340048b910c563f72006c00f0026018c00b800d0033001c00c4017801e004c031800900162e1400b8d95003a008200bc009170200245c2800f0026018c00280168043001400581b280270024009800300022e14002800b004e007e0078005009a014200ac00b16fd004e0008579000600242bf870300d1003e004800e802301dc142818c801f004c003800e8003002400080070022003a000c0110002002c5ca4011801200540088b80802b001c00580150052000c0058022802b0044004800b1b7a002c5bf800d01190046008800b1736001c0048b888023007c00a8007002200b40108024805b001c0048b848023007c00a8007005a004408d402d802a001c1cd805f07a200960048b8c802b002c5cf8015004700245bf401580060054031402187b2020200fc005003e000c0048b8a803f0014005801f1bc6001c0048daa803f018c00e811a800b001400f8007004100460088731015e0372010c00900d1007e00280198016025a004c4b105520d4403280088027002c000805300a9003e0008b82800b0dac007820d001e19bc44381c90b620dac7a5826500da00140018019076e03b400f82b504ea09cc148827715062cbc0098b46803f15ec03d40198c7a2e1400f8022800b0014007c035001e00640068b808033003c01a800b0031003e01a8001001e01c4005800716d5003e006803506d6032400e8001170619a4007401f970a11045c840199aa2001c6af4017800e05045c5400f812a2e22005c019002e00ac007800d0016000400f805708ee385a00fc019002e002c000860b1bf611dc70a40198056002c007801903f2005c2af847717c2063c5ed40198056003c0068092802f003c015800d0006005a007c02b000600bc00084ed00b1002e005800e802f0074024860b176100560f4839b09ee108439180d10ed1003e0158003001e012c017400f803e00aa005c00b035a072a005c02b000600dc2dd800b005e008401c400b801e005400b8025003204440054025805616ec01b80218002018448140178056005403e85bb006e003c012801700ba00ac00c81670079005e0078019002e0054005c07d0b7600ac01b800b067e04f42e78020804b00ac00b81c5000600b4012803b0e9900b600b801500fa16ec02d82e9008e254401685db00860fb2016c015006600ac016801704ca00dc04383e3008200c2023c02b038a0972019c02b038a005c00180250e9a00ec047800f003200cc01581c50ad2023c01b800304e20a3c16580bc806700ac148829b1136091403540178056005401b8001001e083c00b801900661e64010402d80560714047807d0b760bbc4c6890100cd00560158003005a011c0178015005a00040158037002d011e2428046802b0054015802d000216ec01b810102450056016812d008e01cc0968047005600dc00a40738056003c00c88d10522072c13882e90109011e000802b006e020a020c555018a0aac24a9001030d00c60158037082e034a016c1110062011c044807d0b7600ac01b804100e610ac0168f6e811300ac01b85530a25011e2dd802b00062634048825306be011a018c02b006e000c0e2808f012200c2042c02b0006071418e825d12a1016e01581c502be3bec12e400f8056000c007805b0c162d0202dc00d168500fe05883350a62114a015c05b005600fc15082e904e9016e02d802b80ea2e1c0008b83171e00ac5c28085008b2e341fa80450b5d02165c0802b170a2e341fa80851716063c2bd8b89087a120c597408586d600ac5c283d901022e247fe8084810f16ec05c812e810b182c5c8402b80560d54034c079172100ae034805a8027004c01540838b76102c016838880ff000c0068062809f0034027407387de0102018c07d0b7603cc039802d87da0454288802c801300c4004407b8bda179c21a8fd080a32a0c5c68051170101e63058b8e80ef02b400440758c1a2e3a038c0631aa50196144806504e9017e0388b2680bb15dc1b585b30aea072c0ae805d056a180c1f1805e808710bc021406584de0cd40f9806480e3182c59480710012141c79281f304de0192011c001004501c658c806f80060034017406d8af610f202ac0551b2d01ae0ee815e80d30b7404d840280bb01f418580bf065a06940ca805d00dd018603a844508160e2424284ab09e20ce42968191052500de001803680b714840044057800635ac0068dfc80ab000c6b0800d1b9901461fa80d480870f3c80183cc8083121c1e7403d97be182c5ee401b801a025a00ac0010065001e00a8007001a0dda003c007002a00340008172802b001c00180010601002e066853c800f001c005800d00a9002e003800316dd001e00d800700160052019c3a70a65002e00e8003006e002a010c1a1179d001e00d8007003f00345e6860b1795001e00a801b000e00340284007803a003423b80068037000c031401780862f4a00ac0a1001a000c5b6400b8116001e5f4860b17cd000e0e2803d0006001c1788179055e09d419b825c800f00f40018005001612640038021027a000a005c01b002e0f1c01e8003001600541368ad718ea377c72687210a0216746ec80831b85005600b83c7000600f400580170cd2)) (q (ReplayFast.packedGroup 2 0x141bb4001801a182c0008bd4801b0004015800517ad000e24c8001001a358c00180091b35003600081a3006a013c005c07500022e1a002c4ed00dd0006000800d04ea09c400285830021001600080050016005c0138013001e005403f80451709005e009800f002a01fc00f8b84802b006403440138026) (ReplayFast.packedGroup 0 0x4004800a8003001c00180010056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26860 : (runProg 6 (evenMask 217) (s26860,get4 s26860 0) p26860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h88 h89 h98 h119 h122 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26860 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4775,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1036 u88 88),(R (R Z6098 u6 6) u70 70),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1999,Z7083,Z1999,Z1999⟩,⟨Z2866,(R Z7743 u98 98),Z2866,Z2866⟩⟩,⟨⟨Z300,Z4974,Z300,Z300⟩,⟨(R Z1330 u25 25),(R (R Z6717 u6 6) u70 70),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2204,Z7265,Z2204,Z2204⟩,Z3335⟩,⟨⟨Z555,Z5146,Z555,Z555⟩,⟨(R u32 Z1523 32),Z6862,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R Z7420 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3569⟩,⟨⟨Z741,Z5375,Z741,Z741⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z6961 u6 6) u70 70) u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),Z7540,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4905,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u81 81),Z6205,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u48 Z2041 48),Z7110,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 (R u123 Z3031 123) 127),Z7775,(R u127 (R u123 Z3031 123) 127),(R u127 (R u123 Z3031 123) 127)⟩⟩,⟨⟨Z344,Z5007,Z344,Z344⟩,⟨(R u89 Z1397 89),Z6741,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2249 48),Z7314,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3417⟩,⟨⟨Z605,Z5201,Z605,Z605⟩,⟨Z1572,(R (R Z6894 u6 6) u70 70),Z1572,Z1572⟩,⟨(R u48 Z2402 48),(R Z7452 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5658,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,(R (R (R Z6979 u6 6) u70 70) u122 122),Z1834,Z1834⟩,⟨Z2670,(R (R Z7593 u98 98) u119 119),Z2670,Z2670⟩,Z3878⟩⟩,⟨⟨⟨Z153,Z4925,Z153,Z153⟩,⟨(R (R Z1145 u70 70) u88 88),Z6378,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2084,Z7139,Z2084,Z2084⟩,⟨Z3115,(R Z7823 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z5063,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u96 Z1444 96),Z6786,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z7340 u122 122),Z2295,Z2295⟩,Z3455⟩,⟨⟨Z652,Z5238,Z652,Z652⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R (R Z6914 u6 6) u70 70) u122 122),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2461 48),Z7478,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3675⟩,⟨⟨(R Z933 u81 81),(R Z5990 u98 98),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1899,(R (R Z7008 u6 6) u70 70),Z1899,Z1899⟩,⟨Z2749,Z7652,Z2749,Z2749⟩,Z4196⟩⟩,⟨⟨⟨Z184,Z4942,Z184,Z184⟩,⟨(R u32 Z1209 32),(R Z6590 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2156,(R (R Z7167 u119 119) u122 122),Z2156,Z2156⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z506 u73 73),Z5104,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1497 89),(R Z6839 u98 98),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2333,(R Z7384 u119 119),Z2333,Z2333⟩,Z3514⟩,⟨⟨Z703,Z5270,Z703,Z703⟩,⟨(R u96 Z1650 96),(R (R Z6941 u6 6) u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),Z7503,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3763⟩,⟨⟨Z989,(R (R Z6054 u6 6) u70 70),Z989,Z989⟩,⟨(R Z1950 u6 6),(R (R (R Z7027 u6 6) u70 70) u119 119),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2779,Z7672,Z2779,Z2779⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u88 88),(R Z6130 u98 98),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2014,Z7088,Z2014,Z2014⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7749 u98 98),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z320,Z4983,Z320,Z320⟩,⟨(R u89 Z1338 89),(R (R Z6722 u6 6) u70 70),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u123 Z2227 123),(R Z7274 u119 119),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3352⟩,⟨⟨(R Z560 u73 73),Z5173,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1534 32),(R Z6870 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),Z7428,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3613⟩,⟨⟨Z772,Z5426,Z772,Z772⟩,⟨Z1797,(R (R Z6965 u6 6) u70 70),Z1797,Z1797⟩,⟨(R u113 Z2617 113),(R Z7548 u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4910,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1100,Z6274,Z1100,Z1100⟩,⟨(R u48 Z2050 48),(R Z7114 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 (R u123 Z3043 123) 127),(R Z7784 u122 122),(R u127 (R u123 Z3043 123) 127),(R u127 (R u123 Z3043 123) 127)⟩⟩,⟨⟨Z349,Z5018,Z349,Z349⟩,⟨(R u123 (R u89 Z1401 89) 123),Z6752,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u48 Z2260 48),Z7319,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3428⟩,⟨⟨Z616,Z5211,Z616,Z616⟩,⟨(R u32 Z1577 32),(R (R Z6900 u6 6) u70 70),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),Z7456,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3647⟩,⟨⟨Z900,Z5727,Z900,Z900⟩,⟨Z1854,(R (R (R Z6994 u6 6) u70 70) u98 98),Z1854,Z1854⟩,⟨Z2674,Z7611,Z2674,Z2674⟩,Z3980⟩⟩,⟨⟨⟨Z161,Z4929,Z161,Z161⟩,⟨Z1161,Z6426,Z1161,Z1161⟩,⟨(R (R Z2105 u9 9) u33 33),Z7146,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u127 Z3146 127),(R (R Z7843 u119 119) u122 122),(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨Z472,Z5067,Z472,Z472⟩,⟨(R u96 Z1451 96),Z6798,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2311,(R Z7357 u98 98),Z2311,Z2311⟩,Z3489⟩,⟨⟨Z660,Z5248,Z660,Z660⟩,⟨(R u32 Z1630 32),(R (R (R Z6922 u6 6) u70 70) u98 98),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2466 48),(R (R Z7483 u119 119) u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3703⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6018 u122 122),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1918,(R (R (R Z7012 u6 6) u70 70) u119 119),Z1918,Z1918⟩,⟨Z2763,(R Z7656 u119 119),Z2763,Z2763⟩,Z4228⟩⟩,⟨⟨⟨Z189,Z4946,Z189,Z189⟩,⟨(R u32 Z1219 32),Z6630,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2166,(R Z7205 u98 98),Z2166,Z2166⟩,Z3319⟩,⟨⟨(R Z510 u73 73),Z5117,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1503 89),(R (R Z6845 u98 98) u122 122),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2340,Z7399,Z2340,Z2340⟩,Z3521⟩,⟨⟨(R Z718 u70 70),Z5275,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6946 u6 6) u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z7511,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3799⟩,⟨⟨Z993,(R (R Z6065 u6 6) u70 70),Z993,Z993⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R (R Z7033 u6 6) u70 70) u119 119),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2783,Z7677,Z2783,Z2783⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨Z35,Z4828,Z35,Z35⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6158 u122 122),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2025,Z7094,Z2025,Z2025⟩,⟨(R u57 Z2947 57),(R Z7758 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4994,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1360,(R (R Z6726 u6 6) u70 70),Z1360,Z1360⟩,⟨(R u123 Z2231 123),Z7295,(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3385⟩,⟨⟨Z565,Z5185,Z565,Z565⟩,⟨(R u96 Z1548 96),(R (R Z6878 u119 119) u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),Z7433,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3617⟩,⟨⟨Z777,Z5542,Z777,Z777⟩,⟨Z1813,(R (R Z6970 u6 6) u70 70),Z1813,Z1813⟩,⟨Z2647,(R Z7563 u119 119),Z2647,Z2647⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4915,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u6 6),Z6314,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u112 Z2065 112),(R Z7129 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,(R Z7793 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z359,Z5036,Z359,Z359⟩,⟨(R u32 Z1414 32),Z6765,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),Z7327,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3437⟩,⟨⟨Z622,Z5215,Z622,Z622⟩,⟨(R u96 Z1600 96),(R (R Z6905 u6 6) u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7468,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3656⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5745,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1868 u98 98),(R (R (R (R Z6998 u6 6) u70 70) u98 98) u122 122),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2712 113),(R Z7623 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4060⟩⟩,⟨⟨⟨Z173,Z4933,Z173,Z173⟩,⟨Z1186,(R Z6541 u98 98),Z1186,Z1186⟩,⟨(R (R Z2134 u73 73) u121 121),Z7151,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3181⟩,⟨⟨(R Z484 u9 9),Z5071,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1458 96),Z6805,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2315,Z7364,Z2315,Z2315⟩,Z3498⟩,⟨⟨(R Z669 u73 73),Z5260,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1636 32),(R (R (R Z6929 u6 6) u70 70) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R Z7491 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3713⟩,⟨⟨Z967,(R (R Z6037 u6 6) u70 70),Z967,Z967⟩,⟨Z1923,(R (R Z7017 u6 6) u70 70),Z1923,Z1923⟩,⟨Z2770,Z7661,Z2770,Z2770⟩,Z4733⟩⟩,⟨⟨⟨Z193,Z4966,Z193,Z193⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6670,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2185 u122 122),(R Z7217 u98 98),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3323⟩,⟨⟨Z522,Z5138,Z522,Z522⟩,⟨(R u89 Z1510 89),(R Z6852 u119 119),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2344,Z7404,Z2344,Z2344⟩,Z3528⟩,⟨⟨(R Z723 u70 70),Z5303,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6951 u6 6) u70 70),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2513 113),(R (R Z7527 u98 98) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3821⟩,⟨⟨Z1015,(R (R Z6074 u6 6) u70 70),Z1015,Z1015⟩,⟨Z1977,(R Z7058 u98 98),Z1977,Z1977⟩,⟨Z2797,(R (R Z7682 u119 119) u122 122),Z2797,Z2797⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z6193 u98 98),Z1076,Z1076⟩,⟨(R Z2029 u119 119),Z7101,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2959,(R (R Z7767 u98 98) u122 122),Z2959,Z2959⟩⟩,⟨⟨Z334,Z4999,Z334,Z334⟩,⟨(R u89 Z1388 89),Z6734,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2237,Z7307,Z2237,Z2237⟩,Z3395⟩,⟨⟨Z590,Z5196,Z590,Z590⟩,⟨(R u96 Z1558 96),(R (R Z6888 u6 6) u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),(R Z7447 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5546,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R (R Z6975 u6 6) u70 70),Z1818,Z1818⟩,⟨Z2661,Z7570,Z2661,Z2661⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4921,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R Z6362 u98 98),Z1139,Z1139⟩,⟨(R u112 Z2073 112),(R (R Z7134 u98 98) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3087 123),(R Z7808 u119 119),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z378,Z5059,Z378,Z378⟩,⟨(R u32 Z1430 32),(R Z6775 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z7336,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3446⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5227,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R (R Z6910 u6 6) u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7473,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3665⟩,⟨⟨Z927,(R (R Z5954 u6 6) u70 70),Z927,Z927⟩,⟨Z1873,(R (R Z7003 u6 6) u70 70),Z1873,Z1873⟩,⟨(R u113 Z2725 113),(R Z7646 u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4152⟩⟩,⟨⟨⟨Z179,Z4938,Z179,Z179⟩,⟨(R (R Z1197 u88 88) u119 119),Z6569,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨Z2145,Z7157,Z2145,Z2145⟩,(R Z3208 u128 128)⟩,⟨⟨Z501,Z5088,Z501,Z501⟩,⟨Z1486,Z6823,Z1486,Z1486⟩,⟨Z2327,(R Z7373 u119 119),Z2327,Z2327⟩,Z3505⟩,⟨⟨Z678,Z5264,Z678,Z678⟩,⟨(R u96 Z1643 96),(R (R Z6937 u6 6) u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),Z7496,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3759⟩,⟨⟨(R Z984 u81 81),(R (R Z6045 u6 6) u70 70),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1930,(R (R Z7022 u6 6) u70 70),Z1930,Z1930⟩,⟨Z2775,Z7667,Z2775,Z2775⟩,Z4738⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4970,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1324,(R (R Z6713 u6 6) u70 70),Z1324,Z1324⟩,⟨Z2189,(R Z7249 u98 98),Z2189,Z2189⟩,Z3327⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5142,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,Z6857,Z1519,Z1519⟩,⟨Z2348,(R Z7408 u122 122),Z2348,Z2348⟩,Z3534⟩,⟨⟨Z737,Z5342,Z737,Z737⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6955 u6 6) u70 70) u119 119),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2552 113),(R Z7535 u119 119),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3827⟩,⟨⟨Z1025,(R (R Z6082 u6 6) u70 70),Z1025,Z1025⟩,⟨Z1992,Z7075,Z1992,Z1992⟩,⟨Z2840,(R (R Z7737 u98 98) u119 119),Z2840,Z2840⟩,Z4770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4777,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),Z6102,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2004,(R Z7085 u98 98),Z2004,Z2004⟩,⟨Z2878,(R (R Z7744 u98 98) u119 119),Z2878,Z2878⟩⟩,⟨⟨Z308,Z4976,Z308,Z308⟩,⟨Z1333,(R (R Z6718 u6 6) u70 70),Z1333,Z1333⟩,⟨Z2217,(R Z7269 u122 122),Z2217,Z2217⟩,Z3337⟩,⟨⟨Z556,Z5152,Z556,Z556⟩,⟨(R u32 Z1531 32),Z6864,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),(R Z7424 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3572⟩,⟨⟨Z749,Z5376,Z749,Z749⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6962 u6 6) u70 70),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2605 113),(R Z7542 u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4906,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1093 u81 81),Z6210,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u48 Z2045 48),Z7111,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 (R u123 Z3032 123) 127),(R Z7778 u119 119),(R u127 (R u123 Z3032 123) 127),(R u127 (R u123 Z3032 123) 127)⟩⟩,⟨⟨Z346,Z5014,Z346,Z346⟩,⟨(R u89 Z1398 89),Z6742,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2253 48),Z7315,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3424⟩,⟨⟨Z612,Z5203,Z612,Z612⟩,⟨(R u32 Z1573 32),(R (R Z6895 u6 6) u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),Z7453,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3642⟩,⟨⟨Z883,Z5666,Z883,Z883⟩,⟨Z1843,(R (R Z6981 u6 6) u70 70),Z1843,Z1843⟩,⟨Z2671,(R (R Z7594 u98 98) u122 122),Z2671,Z2671⟩,Z3879⟩⟩,⟨⟨⟨Z154,Z4926,Z154,Z154⟩,⟨(R (R Z1147 u70 70) u88 88),Z6381,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u57 Z2086 57),Z7140,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3124 57),(R (R Z7827 u119 119) u122 122),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z459,Z5064,Z459,Z459⟩,⟨(R u96 Z1445 96),Z6787,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2304,(R Z7353 u98 98),Z2304,Z2304⟩,Z3456⟩,⟨⟨Z653,Z5240,Z653,Z653⟩,⟨(R u32 Z1627 32),(R (R Z6916 u6 6) u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),(R Z7479 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3677⟩,⟨⟨(R Z934 u81 81),Z5994,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1906,(R (R Z7009 u6 6) u70 70),Z1906,Z1906⟩,⟨Z2750,Z7653,Z2750,Z2750⟩,Z4212⟩⟩,⟨⟨⟨Z185,Z4943,Z185,Z185⟩,⟨(R u32 Z1210 32),Z6602,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2158,(R Z7169 u119 119),Z2158,Z2158⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z507 u73 73),Z5105,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1498 89),(R Z6840 u98 98),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2334,(R Z7388 u119 119),Z2334,Z2334⟩,Z3515⟩,⟨⟨Z704,Z5271,Z704,Z704⟩,⟨(R u96 Z1653 96),(R (R (R Z6942 u6 6) u70 70) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2483 112),Z7505,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3764⟩,⟨⟨Z990,(R (R (R Z6061 u6 6) u70 70) u98 98),Z990,Z990⟩,⟨Z1953,(R (R (R Z7028 u6 6) u70 70) u122 122),Z1953,Z1953⟩,⟨Z2780,Z7673,Z2780,Z2780⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,Z6142,Z1042,Z1042⟩,⟨Z2016,Z7089,Z2016,Z2016⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R Z7750 u98 98) u119 119),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4985,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1339 89),(R (R Z6723 u6 6) u70 70),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2228,(R Z7283 u119 119),Z2228,Z2228⟩,Z3357⟩,⟨⟨(R Z561 u73 73),Z5178,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1535 32),(R Z6871 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),Z7429,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3614⟩,⟨⟨Z773,Z5459,Z773,Z773⟩,⟨Z1798,(R (R Z6966 u6 6) u70 70),Z1798,Z1798⟩,⟨Z2628,(R Z7549 u122 122),Z2628,Z2628⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4911,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,(R Z6282 u122 122),Z1102,Z1102⟩,⟨(R u112 Z2058 112),(R Z7115 u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u127 (R u123 Z3044 123) 127),Z7786,(R u127 (R u123 Z3044 123) 127),(R u127 (R u123 Z3044 123) 127)⟩⟩,⟨⟨Z350,Z5030,Z350,Z350⟩,⟨(R u123 (R u89 Z1402 89) 123),(R Z6754 u98 98),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u48 Z2261 48),Z7320,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3430⟩,⟨⟨Z617,Z5212,Z617,Z617⟩,⟨(R u32 Z1578 32),(R (R Z6902 u6 6) u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7457 u119 119),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3649⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5733,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1865 u98 98),(R (R (R Z6995 u6 6) u70 70) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2677,Z7618,Z2677,Z2677⟩,Z3984⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4930,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1164,Z6470,Z1164,Z1164⟩,⟨Z2110,Z7147,Z2110,Z2110⟩,⟨(R u127 Z3147 127),(R (R Z7850 u119 119) u122 122),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z475,Z5068,Z475,Z475⟩,⟨(R u96 Z1452 96),Z6799,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,(R (R Z7358 u98 98) u119 119),Z2312,Z2312⟩,Z3491⟩,⟨⟨(R Z665 u73 73),Z5253,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1632 32),(R (R Z6926 u6 6) u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2467 48),(R Z7485 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3706⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6029 u6 6) u70 70),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1919,(R (R (R Z7013 u6 6) u70 70) u122 122),Z1919,Z1919⟩,⟨Z2764,(R Z7657 u122 122),Z2764,Z2764⟩,Z4236⟩⟩,⟨⟨⟨Z190,Z4947,Z190,Z190⟩,⟨(R u32 Z1221 32),(R Z6639 u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2169,Z7208,Z2169,Z2169⟩,Z3320⟩,⟨⟨Z512,Z5127,Z512,Z512⟩,⟨(R u89 Z1504 89),(R Z6847 u98 98),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2341,(R Z7401 u98 98),Z2341,Z2341⟩,Z3522⟩,⟨⟨(R Z719 u70 70),Z5280,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6947 u6 6) u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7522 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3800⟩,⟨⟨Z999,(R (R Z6066 u6 6) u70 70),Z999,Z999⟩,⟨(R Z1974 u70 70),(R (R (R Z7035 u6 6) u70 70) u122 122),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2784,(R Z7678 u119 119),Z2784,Z2784⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4839,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6177,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2026 u119 119),(R Z7097 u98 98),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u57 Z2949 57),(R (R Z7759 u98 98) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z328,Z4995,Z328,Z328⟩,⟨Z1368,(R (R (R Z6727 u6 6) u70 70) u119 119),Z1368,Z1368⟩,⟨(R u123 Z2232 123),(R Z7297 u98 98),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3388⟩,⟨⟨Z567,Z5193,Z567,Z567⟩,⟨(R u96 Z1549 96),(R Z6882 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),(R Z7444 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5543,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1814,(R (R (R Z6972 u6 6) u70 70) u98 98),Z1814,Z1814⟩,⟨Z2648,(R Z7565 u122 122),Z2648,Z2648⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4916,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u6 6),Z6321,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u112 Z2067 112),(R Z7130 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3075 u59 59),Z7797,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z360,Z5044,Z360,Z360⟩,⟨(R u32 Z1419 32),Z6767,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),(R Z7333 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3439⟩,⟨⟨Z628,Z5217,Z628,Z628⟩,⟨(R u96 Z1601 96),(R (R (R Z6907 u6 6) u70 70) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),Z7469,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3658⟩,⟨⟨Z920,Z5875,Z920,Z920⟩,⟨Z1869,(R (R (R Z7000 u6 6) u70 70) u98 98),Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R Z7643 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4068⟩⟩,⟨⟨⟨Z174,Z4934,Z174,Z174⟩,⟨Z1188,(R Z6546 u98 98),Z1188,Z1188⟩,⟨(R (R Z2135 u73 73) u121 121),Z7153,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3182⟩,⟨⟨Z496,Z5077,Z496,Z496⟩,⟨Z1466,(R Z6819 u98 98),Z1466,Z1466⟩,⟨Z2316,Z7365,Z2316,Z2316⟩,Z3500⟩,⟨⟨(R Z670 u73 73),Z5261,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1637 32),(R (R Z6932 u6 6) u70 70),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2472 112),Z7492,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3733⟩,⟨⟨Z970,(R (R Z6038 u6 6) u70 70),Z970,Z970⟩,⟨Z1924,(R (R (R Z7018 u6 6) u70 70) u119 119),Z1924,Z1924⟩,⟨Z2771,(R Z7663 u119 119),Z2771,Z2771⟩,Z4734⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4967,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6673 u119 119),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7228 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3324⟩,⟨⟨Z531,Z5139,Z531,Z531⟩,⟨(R u89 Z1511 89),(R Z6853 u122 122),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2345,Z7405,Z2345,Z2345⟩,Z3530⟩,⟨⟨Z724,Z5304,Z724,Z724⟩,⟨(R Z1734 u33 33),(R (R Z6952 u6 6) u70 70),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2516 113),(R (R Z7528 u98 98) u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩,⟨⟨Z1017,(R (R Z6075 u6 6) u70 70),Z1017,Z1017⟩,⟨Z1988,Z7063,Z1988,Z1988⟩,⟨(R (R (R Z2808 u51 51) u53 53) u63 63),(R Z7686 u122 122),(R (R (R Z2808 u51 51) u53 53) u63 63),(R (R (R Z2808 u51 51) u53 53) u63 63)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z6197,Z1082,Z1082⟩,⟨(R u48 Z2035 48),Z7102,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,Z7769,Z2962,Z2962⟩⟩,⟨⟨Z335,Z5000,Z335,Z335⟩,⟨(R u89 Z1389 89),Z6735,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2242,Z7308,Z2242,Z2242⟩,Z3397⟩,⟨⟨Z591,Z5197,Z591,Z591⟩,⟨(R u96 Z1559 96),(R (R Z6889 u6 6) u70 70),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R Z7448 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3633⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5548,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,(R (R Z6976 u6 6) u70 70),Z1821,Z1821⟩,⟨Z2664,Z7571,Z2664,Z2664⟩,Z3875⟩⟩,⟨⟨⟨Z139,Z4922,Z139,Z139⟩,⟨(R (R Z1142 u70 70) u88 88),Z6365,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u112 Z2074 112),(R Z7136 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3104 u122 122) u128 128),(R (R Z7812 u119 119) u122 122),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R Z379 u6 6),Z5060,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1431 32),Z6779,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),Z7337,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3447⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5228,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6911 u6 6) u70 70),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2456 48),Z7474,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3666⟩,⟨⟨Z928,Z5966,Z928,Z928⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7004 u6 6) u70 70),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R (R Z7648 u98 98) u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4160⟩⟩,⟨⟨⟨Z180,Z4939,Z180,Z180⟩,⟨(R (R Z1198 u88 88) u119 119),Z6574,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z2146,(R Z7159 u119 119),Z2146,Z2146⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z502,Z5091,Z502,Z502⟩,⟨(R Z1488 u25 25),Z6824,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2328,(R Z7379 u119 119),Z2328,Z2328⟩,Z3506⟩,⟨⟨(R Z692 u6 6),Z5265,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1644 96),(R (R Z6938 u6 6) u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),(R Z7498 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3760⟩,⟨⟨(R Z985 u81 81),(R (R Z6046 u6 6) u70 70),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1945,(R (R (R Z7023 u6 6) u70 70) u119 119),Z1945,Z1945⟩,⟨Z2776,Z7668,Z2776,Z2776⟩,Z4740⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4971,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1325,(R (R Z6714 u6 6) u70 70),Z1325,Z1325⟩,⟨Z2193,(R Z7250 u98 98),Z2193,Z2193⟩,Z3328⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5143,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z6858,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z7410,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3564⟩,⟨⟨Z738,Z5368,Z738,Z738⟩,⟨Z1765,(R (R (R Z6956 u6 6) u70 70) u122 122),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z7536 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3828⟩,⟨⟨Z1029,(R (R (R Z6086 u6 6) u70 70) u119 119),Z1029,Z1029⟩,⟨Z1993,Z7077,Z1993,Z1993⟩,⟨Z2841,(R (R Z7738 u98 98) u122 122),Z2841,Z2841⟩,Z4771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),Z6113,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2007,Z7086,Z2007,Z2007⟩,⟨(R (R (R Z2890 u88 88) u119 119) u128 128),(R (R Z7745 u98 98) u122 122),(R (R (R Z2890 u88 88) u119 119) u128 128),(R (R (R Z2890 u88 88) u119 119) u128 128)⟩⟩,⟨⟨Z309,Z4979,Z309,Z309⟩,⟨(R u89 Z1335 89),(R (R Z6719 u6 6) u70 70),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u123 Z2218 123),Z7272,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3339⟩,⟨⟨Z557,Z5160,Z557,Z557⟩,⟨(R u32 Z1532 32),(R Z6865 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z7425,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3589⟩,⟨⟨Z761,Z5377,Z761,Z761⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6963 u6 6) u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z7543 u122 122),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4907,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R Z1094 u81 81),(R Z6221 u122 122),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u48 Z2047 48),Z7112,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 Z3034 123),(R Z7779 u122 122),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z347,Z5015,Z347,Z347⟩,⟨(R u123 (R u89 Z1399 89) 123),Z6743,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u48 Z2254 48),(R Z7316 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3425⟩,⟨⟨Z613,Z5205,Z613,Z613⟩,⟨(R u32 Z1574 32),(R (R Z6896 u6 6) u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),Z7454,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3644⟩,⟨⟨Z894,Z5712,Z894,Z894⟩,⟨Z1850,(R (R (R Z6992 u6 6) u70 70) u98 98),Z1850,Z1850⟩,⟨Z2672,(R Z7596 u98 98),Z2672,Z2672⟩,Z3881⟩⟩,⟨⟨⟨Z158,Z4927,Z158,Z158⟩,⟨Z1148,(R Z6410 u98 98),Z1148,Z1148⟩,⟨(R u57 Z2089 57),(R Z7142 u122 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3141,(R Z7829 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z470,Z5065,Z470,Z470⟩,⟨(R u96 Z1446 96),Z6793,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2308,(R Z7354 u98 98),Z2308,Z2308⟩,Z3465⟩,⟨⟨Z654,Z5242,Z654,Z654⟩,⟨(R u32 Z1628 32),(R (R Z6918 u6 6) u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2463 48),(R Z7480 u122 122),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3679⟩,⟨⟨Z936,Z6006,Z936,Z936⟩,⟨Z1911,(R (R Z7010 u6 6) u70 70),Z1911,Z1911⟩,⟨Z2754,Z7654,Z2754,Z2754⟩,Z4216⟩⟩,⟨⟨⟨Z187,Z4944,Z187,Z187⟩,⟨(R u32 Z1215 32),Z6609,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2161,(R Z7171 u122 122),Z2161,Z2161⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z508 u73 73),Z5110,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1499 89),(R Z6841 u98 98),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2338,(R Z7394 u119 119),Z2338,Z2338⟩,Z3517⟩,⟨⟨Z707,Z5272,Z707,Z707⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R (R Z6943 u6 6) u70 70) u122 122),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u112 Z2485 112),(R Z7508 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3793⟩,⟨⟨Z991,(R (R (R Z6062 u6 6) u70 70) u98 98),Z991,Z991⟩,⟨Z1958,(R (R Z7030 u6 6) u70 70),Z1958,Z1958⟩,⟨Z2781,(R Z7674 u119 119),Z2781,Z2781⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z6146,Z1044,Z1044⟩,⟨Z2021,(R Z7091 u119 119),Z2021,Z2021⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z7751 u98 98) u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4992,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1341 89),(R (R Z6724 u6 6) u70 70),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u123 Z2229 123),(R (R Z7287 u119 119) u122 122),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3359⟩,⟨⟨(R Z562 u73 73),Z5183,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1546 96),Z6873,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),(R Z7430 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3615⟩,⟨⟨Z774,Z5511,Z774,Z774⟩,⟨Z1810,(R (R (R Z6967 u6 6) u70 70) u119 119),Z1810,Z1810⟩,⟨Z2645,Z7551,Z2645,Z2645⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4912,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u6 6),Z6293,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u112 Z2061 112),Z7117,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3045 123),(R Z7787 u119 119),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z351,Z5031,Z351,Z351⟩,⟨(R u123 Z1406 123),Z6755,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2269 112),(R Z7322 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3433⟩,⟨⟨Z618,Z5213,Z618,Z618⟩,⟨(R u32 Z1580 32),(R (R Z6903 u6 6) u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R Z7458 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3651⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5743,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1866 u98 98),(R (R (R Z6996 u6 6) u70 70) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2679,(R Z7620 u122 122),Z2679,Z2679⟩,Z4052⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4931,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1167,(R Z6534 u98 98),Z1167,Z1167⟩,⟨(R Z2130 u121 121),(R Z7148 u119 119),(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R Z3156 u121 121)⟩,⟨⟨Z478,Z5069,Z478,Z478⟩,⟨(R u96 Z1456 96),(R Z6802 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2313,(R Z7361 u98 98),Z2313,Z2313⟩,Z3495⟩,⟨⟨(R Z666 u73 73),Z5258,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1633 32),(R (R Z6927 u6 6) u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2468 48),(R Z7487 u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3708⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6030 u6 6) u70 70),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1920,(R (R Z7015 u6 6) u70 70),Z1920,Z1920⟩,⟨Z2768,Z7659,Z2768,Z2768⟩,Z4392⟩⟩,⟨⟨⟨Z191,Z4948,Z191,Z191⟩,⟨(R u89 Z1281 89),(R Z6641 u122 122),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7211 u119 119),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3321⟩,⟨⟨Z518,Z5128,Z518,Z518⟩,⟨(R u89 Z1505 89),Z6848,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2342,Z7402,Z2342,Z2342⟩,Z3524⟩,⟨⟨Z720,Z5287,Z720,Z720⟩,⟨Z1723,(R (R (R Z6949 u6 6) u70 70) u98 98),Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R Z7523 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3813⟩,⟨⟨Z1005,(R (R Z6070 u6 6) u70 70),Z1005,Z1005⟩,⟨(R (R Z1975 u70 70) u98 98),Z7053,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2785,(R Z7679 u122 122),Z2785,Z2785⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4849,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,Z6182,Z1070,Z1070⟩,⟨(R Z2027 u119 119),Z7098,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u57 Z2950 57),(R (R (R Z7763 u98 98) u119 119) u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z329,Z4996,Z329,Z329⟩,⟨Z1377,(R (R (R Z6728 u6 6) u70 70) u122 122),Z1377,Z1377⟩,⟨(R u123 Z2234 123),Z7298,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3392⟩,⟨⟨Z586,Z5194,Z586,Z586⟩,⟨(R u96 Z1556 96),(R (R Z6884 u6 6) u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z7445 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5544,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1815,(R (R Z6973 u6 6) u70 70),Z1815,Z1815⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7568 u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4917,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z6323,Z1128,Z1128⟩,⟨(R u112 Z2070 112),(R Z7132 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3077 u59 59),(R Z7799 u119 119),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z374 u6 6),Z5057,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u32 Z1424 32),(R Z6769 u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2279 112),Z7334,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3443⟩,⟨⟨Z634,Z5225,Z634,Z634⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z6908 u6 6) u70 70),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7470 u119 119),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3661⟩,⟨⟨Z922,(R (R Z5879 u6 6) u70 70),Z922,Z922⟩,⟨(R Z1870 u98 98),(R (R Z7001 u6 6) u70 70),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2714 113),(R Z7644 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4124⟩⟩,⟨⟨⟨Z176,Z4935,Z176,Z176⟩,⟨(R Z1195 u88 88),(R (R Z6555 u98 98) u119 119),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R Z7154 u119 119),Z2136,Z2136⟩,Z3184⟩,⟨⟨Z497,Z5078,Z497,Z497⟩,⟨Z1480,Z6821,Z1480,Z1480⟩,⟨Z2318,(R Z7366 u119 119),Z2318,Z2318⟩,Z3501⟩,⟨⟨Z671,Z5262,Z671,Z671⟩,⟨(R u32 Z1639 32),(R (R Z6933 u6 6) u70 70),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2473 112),Z7493,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3756⟩,⟨⟨Z979,(R (R Z6041 u6 6) u70 70),Z979,Z979⟩,⟨Z1925,(R (R (R Z7019 u6 6) u70 70) u122 122),Z1925,Z1925⟩,⟨Z2773,(R Z7664 u122 122),Z2773,Z2773⟩,Z4735⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4968,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6685,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2187 u98 98) u122 122),Z7231,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3325⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5140,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1512,Z6855,Z1512,Z1512⟩,⟨Z2346,Z7406,Z2346,Z2346⟩,Z3531⟩,⟨⟨Z735,Z5305,Z735,Z735⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6953 u6 6) u70 70),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7530 u98 98),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3824⟩,⟨⟨Z1018,(R (R Z6077 u6 6) u70 70),Z1018,Z1018⟩,⟨Z1989,Z7068,Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7733 u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1089 u81 81),Z6198,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u48 Z2038 48),(R Z7108 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R Z7772 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z336,Z5004,Z336,Z336⟩,⟨(R u123 (R u89 Z1390 89) 123),Z6736,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u48 Z2243 48),(R Z7310 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3399⟩,⟨⟨Z593,Z5198,Z593,Z593⟩,⟨(R u96 Z1560 96),(R (R (R Z6891 u6 6) u70 70) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R (R Z7449 u98 98) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3635⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5603,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1822,(R (R Z6977 u6 6) u70 70),Z1822,Z1822⟩,⟨Z2668,Z7573,Z2668,Z2668⟩,Z3876⟩⟩,⟨⟨⟨Z141,Z4923,Z141,Z141⟩,⟨(R Z1143 u88 88),Z6366,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u112 Z2076 112),Z7137,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R Z7814 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z386,Z5061,Z386,Z386⟩,⟨(R u32 Z1432 32),(R Z6783 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),Z7338,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3452⟩,⟨⟨Z647,Z5230,Z647,Z647⟩,⟨(R u96 Z1606 96),(R (R Z6912 u6 6) u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z7475 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3668⟩,⟨⟨(R Z930 u81 81),Z5974,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z7005 u6 6) u70 70) u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2734,(R (R Z7649 u98 98) u122 122),Z2734,Z2734⟩,Z4168⟩⟩,⟨⟨⟨Z181,Z4940,Z181,Z181⟩,⟨(R (R Z1199 u88 88) u119 119),Z6577,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2150,(R Z7160 u122 122),Z2150,Z2150⟩,(R u127 (R u123 Z3250 123) 127)⟩,⟨⟨Z503,Z5097,Z503,Z503⟩,⟨(R Z1489 u25 25),(R Z6825 u119 119),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2330,(R Z7380 u122 122),Z2330,Z2330⟩,Z3510⟩,⟨⟨(R Z695 u6 6),Z5266,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1646 96),(R (R Z6939 u6 6) u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),Z7500,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3761⟩,⟨⟨(R Z986 u81 81),(R (R Z6050 u6 6) u70 70),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1946 u6 6),(R (R (R Z7024 u6 6) u70 70) u122 122),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2777,(R Z7669 u119 119),Z2777,Z2777⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4972,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R (R Z6715 u6 6) u70 70),Z1327,Z1327⟩,⟨Z2198,(R (R Z7254 u98 98) u122 122),Z2198,Z2198⟩,Z3331⟩,⟨⟨Z544,Z5144,Z544,Z544⟩,⟨(R u32 Z1521 32),(R Z6859 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R Z7413 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3566⟩,⟨⟨Z739,Z5373,Z739,Z739⟩,⟨Z1770,(R (R Z6958 u6 6) u70 70),Z1770,Z1770⟩,⟨(R (R Z2574 u98 98) u122 122),Z7538,(R (R Z2574 u98 98) u122 122),(R (R Z2574 u98 98) u122 122)⟩,Z3829⟩,⟨⟨Z1030,(R (R (R Z6089 u6 6) u70 70) u122 122),Z1030,Z1030⟩,⟨Z1996,(R Z7078 u119 119),Z1996,Z1996⟩,⟨Z2864,(R Z7740 u98 98),Z2864,Z2864⟩,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4779,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u88 88),Z6114,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2010,Z7087,Z2010,Z2010⟩,⟨(R (R (R Z2891 u88 88) u119 119) u128 128),(R Z7747 u98 98),(R (R (R Z2891 u88 88) u119 119) u128 128),(R (R (R Z2891 u88 88) u119 119) u128 128)⟩⟩,⟨⟨Z310,Z4981,Z310,Z310⟩,⟨(R u89 Z1336 89),(R (R (R Z6721 u6 6) u70 70) u98 98),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2224,Z7273,Z2224,Z2224⟩,Z3351⟩,⟨⟨(R Z559 u73 73),Z5167,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1533 32),Z6868,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),Z7427,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3594⟩,⟨⟨Z771,Z5379,Z771,Z771⟩,⟨Z1796,(R (R Z6964 u6 6) u70 70),Z1796,Z1796⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7545,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4908,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z6237,Z1095,Z1095⟩,⟨(R u48 Z2048 48),Z7113,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 (R u123 Z3042 123) 127),Z7781,(R u127 (R u123 Z3042 123) 127),(R u127 (R u123 Z3042 123) 127)⟩⟩,⟨⟨Z348,Z5016,Z348,Z348⟩,⟨(R u89 Z1400 89),Z6750,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2255 48),(R Z7317 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3427⟩,⟨⟨Z614,Z5208,Z614,Z614⟩,⟨(R u32 Z1575 32),(R (R (R Z6898 u6 6) u70 70) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),Z7455,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3645⟩,⟨⟨Z895,Z5720,Z895,Z895⟩,⟨Z1852,(R (R (R Z6993 u6 6) u70 70) u98 98),Z1852,Z1852⟩,⟨Z2673,(R Z7608 u119 119),Z2673,Z2673⟩,Z3976⟩⟩,⟨⟨⟨Z159,Z4928,Z159,Z159⟩,⟨Z1160,Z6414,Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z7145,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3145 127),(R (R Z7837 u119 119) u122 122),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z471,Z5066,Z471,Z471⟩,⟨(R u96 Z1450 96),(R Z6796 u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2310,(R Z7355 u98 98),Z2310,Z2310⟩,Z3488⟩,⟨⟨Z659,Z5247,Z659,Z659⟩,⟨(R u32 Z1629 32),(R (R Z6919 u6 6) u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2464 48),Z7482,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3684⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6014 u119 119),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1912,(R (R Z7011 u6 6) u70 70),Z1912,Z1912⟩,⟨(R (R Z2757 u50 50) u53 53),Z7655,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4220⟩⟩,⟨⟨⟨Z188,Z4945,Z188,Z188⟩,⟨(R u32 Z1218 32),(R Z6617 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2162,Z7202,Z2162,Z2162⟩,Z3317⟩,⟨⟨(R Z509 u73 73),Z5116,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1500,(R (R Z6844 u98 98) u119 119),Z1500,Z1500⟩,⟨Z2339,Z7398,Z2339,Z2339⟩,Z3519⟩,⟨⟨Z716,Z5274,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6945 u6 6) u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7509 u122 122),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3794⟩,⟨⟨Z992,(R (R (R Z6063 u6 6) u70 70) u98 98),Z992,Z992⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R (R (R Z7031 u6 6) u70 70) u119 119) u122 122),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2782,(R Z7675 u122 122),Z2782,Z2782⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4816,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6149,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z2024 u119 119),(R Z7092 u122 122),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7753 u98 98),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4993,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1359 u122 122),(R (R Z6725 u6 6) u70 70),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2230,Z7293,Z2230,Z2230⟩,Z3384⟩,⟨⟨(R Z564 u73 73),Z5184,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1547 96),(R Z6874 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R Z7431 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3616⟩,⟨⟨Z775,Z5522,Z775,Z775⟩,⟨Z1812,(R (R (R Z6968 u6 6) u70 70) u122 122),Z1812,Z1812⟩,⟨Z2646,(R (R Z7561 u119 119) u122 122),Z2646,Z2646⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4913,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1117,Z6294,Z1117,Z1117⟩,⟨(R u112 Z2064 112),(R Z7128 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R (R Z7791 u119 119) u122 122),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z352,Z5033,Z352,Z352⟩,⟨Z1413,Z6757,Z1413,Z1413⟩,⟨(R u112 Z2273 112),Z7324,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3434⟩,⟨⟨Z621,Z5214,Z621,Z621⟩,⟨(R u96 Z1599 96),(R (R Z6904 u6 6) u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z7460,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3654⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5744,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1867 u98 98),(R (R (R (R Z6997 u6 6) u70 70) u98 98) u119 119),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2680,Z7622,Z2680,Z2680⟩,Z4056⟩⟩,⟨⟨⟨Z172,Z4932,Z172,Z172⟩,⟨Z1185,(R Z6537 u98 98),Z1185,Z1185⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7149 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3176⟩,⟨⟨(R Z483 u9 9),Z5070,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1457 96),(R Z6803 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,Z7362,Z2314,Z2314⟩,Z3496⟩,⟨⟨(R Z667 u73 73),Z5259,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1634 32),(R (R (R Z6928 u6 6) u70 70) u119 119),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2469 48),Z7489,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3710⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6034 u6 6) u70 70),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1922,(R (R Z7016 u6 6) u70 70),Z1922,Z1922⟩,⟨Z2769,Z7660,Z2769,Z2769⟩,Z4536⟩⟩,⟨⟨⟨Z192,Z4949,Z192,Z192⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6662 u122 122),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2184 u98 98),Z7214,(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3322⟩,⟨⟨Z519,Z5133,Z519,Z519⟩,⟨(R u89 Z1509 89),Z6849,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2343,Z7403,Z2343,Z2343⟩,Z3525⟩,⟨⟨(R Z721 u70 70),Z5298,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1725,(R (R Z6950 u6 6) u70 70),Z1725,Z1725⟩,⟨(R u113 Z2511 113),(R Z7524 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3820⟩,⟨⟨Z1014,(R (R Z6073 u6 6) u70 70),Z1014,Z1014⟩,⟨(R (R Z1976 u70 70) u98 98),Z7054,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2786,Z7681,Z2786,Z2786⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,Z6186,Z1072,Z1072⟩,⟨(R Z2028 u119 119),Z7099,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2958,(R (R Z7765 u98 98) u119 119),Z2958,Z2958⟩⟩,⟨⟨Z330,Z4997,Z330,Z330⟩,⟨(R (R Z1383 u25 25) u59 59),(R (R Z6730 u6 6) u70 70),(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u123 Z2235 123),(R Z7303 u119 119),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3394⟩,⟨⟨Z588,Z5195,Z588,Z588⟩,⟨(R u96 Z1557 96),(R (R Z6887 u6 6) u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),(R Z7446 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5545,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1817,(R (R Z6974 u6 6) u70 70),Z1817,Z1817⟩,⟨(R (R Z2652 u50 50) u51 51),Z7569,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4918,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1130,Z6350,Z1130,Z1130⟩,⟨(R u112 Z2071 112),(R (R Z7133 u98 98) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,Z7802,Z3078,Z3078⟩⟩,⟨⟨(R Z377 u6 6),Z5058,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1426 32),Z6770,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z7335,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3445⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5226,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R (R Z6909 u6 6) u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R Z7471 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3663⟩,⟨⟨Z923,Z5951,Z923,Z923⟩,⟨Z1871,(R (R Z7002 u6 6) u70 70),Z1871,Z1871⟩,⟨(R u113 Z2724 113),(R Z7645 u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4148⟩⟩,⟨⟨⟨Z178,Z4937,Z178,Z178⟩,⟨(R (R Z1196 u88 88) u119 119),(R (R Z6557 u98 98) u122 122),(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨Z2144,(R Z7155 u122 122),Z2144,Z2144⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z498,Z5083,Z498,Z498⟩,⟨Z1482,Z6822,Z1482,Z1482⟩,⟨Z2326,Z7369,Z2326,Z2326⟩,Z3503⟩,⟨⟨Z677,Z5263,Z677,Z677⟩,⟨(R u32 Z1642 32),(R (R (R Z6936 u6 6) u70 70) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),Z7494,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3758⟩,⟨⟨(R Z983 u81 81),(R (R Z6042 u6 6) u70 70),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1929,(R (R Z7021 u6 6) u70 70),Z1929,Z1929⟩,⟨Z2774,Z7666,Z2774,Z2774⟩,Z4736⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4969,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R Z6705 u122 122),Z1307,Z1307⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z7235 u122 122),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3326⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5141,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1516,Z6856,Z1516,Z1516⟩,⟨Z2347,(R Z7407 u119 119),Z2347,Z2347⟩,Z3533⟩,⟨⟨Z736,Z5313,Z736,Z736⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6954 u6 6) u70 70),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2549 113),Z7532,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3825⟩,⟨⟨Z1019,(R (R Z6078 u6 6) u70 70),Z1019,Z1019⟩,⟨Z1990,(R Z7072 u98 98),Z1990,Z1990⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),(R Z7734 u98 98),(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4904,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1090 u81 81),Z6201,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u48 Z2039 48),Z7109,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 (R u123 Z3030 123) 127),(R Z7773 u122 122),(R u127 (R u123 Z3030 123) 127),(R u127 (R u123 Z3030 123) 127)⟩⟩,⟨⟨Z343,Z5006,Z343,Z343⟩,⟨(R u123 Z1396 123),(R Z6738 u98 98),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u48 Z2248 48),Z7312,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3412⟩,⟨⟨Z595,Z5199,Z595,Z595⟩,⟨(R u96 Z1561 96),(R (R Z6892 u6 6) u70 70),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),(R (R Z7450 u98 98) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5610,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,(R (R (R Z6978 u6 6) u70 70) u119 119),Z1828,Z1828⟩,⟨Z2669,(R Z7589 u98 98),Z2669,Z2669⟩,Z3877⟩⟩,⟨⟨⟨Z152,Z4924,Z152,Z152⟩,⟨(R (R Z1144 u70 70) u88 88),Z6373,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2083,Z7138,Z2083,Z2083⟩,⟨(R u57 Z3112 57),(R Z7819 u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5062,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u96 Z1440 96),Z6784,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R Z7339 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3454⟩,⟨⟨Z648,Z5237,Z648,Z648⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R (R Z6913 u6 6) u70 70) u119 119),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2460 48),(R Z7476 u122 122),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3670⟩,⟨⟨(R Z932 u81 81),Z5978,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7006 u6 6) u70 70) u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2748,(R Z7651 u98 98),Z2748,Z2748⟩,Z4172⟩⟩,⟨⟨⟨Z182,Z4941,Z182,Z182⟩,⟨(R u32 Z1206 32),Z6578,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2153,(R Z7163 u119 119),Z2153,Z2153⟩,(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩,⟨⟨Z504,Z5100,Z504,Z504⟩,⟨Z1490,(R Z6826 u122 122),Z1490,Z1490⟩,⟨Z2332,Z7382,Z2332,Z2332⟩,Z3512⟩,⟨⟨(R Z697 u6 6),Z5269,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1648 96),(R (R Z6940 u6 6) u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R Z7502 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3762⟩,⟨⟨(R Z988 u81 81),(R (R Z6053 u6 6) u70 70),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1948 u6 6),(R (R Z7026 u6 6) u70 70),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2778,(R Z7670 u122 122),Z2778,Z2778⟩,Z4742⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4973,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1328 u25 25),(R (R Z6716 u6 6) u70 70),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2202,(R Z7261 u119 119),Z2202,Z2202⟩,Z3333⟩,⟨⟨Z548,Z5145,Z548,Z548⟩,⟨(R u32 Z1522 32),(R Z6860 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z7414,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3568⟩,⟨⟨Z740,Z5374,Z740,Z740⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6959 u6 6) u70 70),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7539,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3830⟩,⟨⟨Z1031,(R (R (R Z6090 u6 6) u70 70) u122 122),Z1031,Z1031⟩,⟨Z1997,Z7082,Z1997,Z1997⟩,⟨Z2865,(R Z7741 u98 98),Z2865,Z2865⟩,Z4774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26860 ok26860)
