import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s26421 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372026947921477763116) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 88521021751322) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 6272586616372495335436) (lf 64327135158293) (lf 64327135158293)) (node (lf 3440913) (lf 9224263834251578359834) (lf 3440913) (lf 3440913))) (node (node (lf 783713206245908618) (lf 8043681238323460374586) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416524441) (lf 17247830066) (lf 12416524441) (lf 12416524441)) (node (lf 120410684874907) (lf 7305577264003856629774) (lf 120410684874907) (lf 120410684874907)) (node (lf 6641530507245635469328) (lf 765703199473877030) (lf 6641530507245635469328) (lf 6641530507245635469328))) (node (node (lf 84628054252200188107194376) (lf 17247928353) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499761) (lf 76973598670856) (lf 499761) (lf 499761)) (node (lf 2105561) (lf 891790798524825614) (lf 2105561) (lf 2105561)) (node (lf 6862900449926877265948) (lf 9076689890457726533674) (lf 6862900449926877265948) (lf 6862900449926877265948))) (node (node (lf 1319065) (lf 1157516373229092878) (lf 1319065) (lf 1319065)) (node (lf 14832738507) (lf 93463052107784) (lf 14832738507) (lf 14832738507)) (node (lf 140204310192311) (lf 81371645640724) (lf 140204310192311) (lf 140204310192311)) (node (lf 9371783745845017919518) (lf 945864780378947654) (lf 9371783745845017919518) (lf 9371783745845017919518)))) (node (node (node (lf 4899282953) (lf 8043708253324154880046) (lf 4899282953) (lf 4899282953)) (node (lf 7583703057) (lf 10805477412) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856315822150) (lf 7748380185467472363532) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3440927) (lf 91267250044964) (lf 3440927) (lf 3440927))) (node (node (lf 7674638256168252850316) (lf 9298239979323086733370) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001394393243) (lf 17247928388) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369933) (lf 747675606019506190) (lf 8389369933) (lf 8389369933)) (node (lf 7379535378184181071888) (lf 909818389160558630) (lf 7379535378184181071888) (lf 7379535378184181071888))) (node (node (lf 120409073901723) (lf 10805084168) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 1107963581577674760) (lf 2105521) (lf 2105521)) (node (lf 16980517069) (lf 6125012668180596998164) (lf 16980517069) (lf 16980517069)) (node (lf 8043555121041219354652) (lf 111055641018418) (lf 8043555121041219354652) (lf 8043555121041219354652))) (node (node (lf 1384489) (lf 1107963581577830414) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 135247849472008) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827243499579) (lf 945837293393559572) (lf 69827243499579) (lf 69827243499579)) (node (lf 8855220874082240544808) (lf 115456506396754) (lf 8855220874082240544808) (lf 8855220874082240544808)))) (node (node (node (lf 24740957921293) (lf 9371765743541136310324) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579237) (lf 141298385092646) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901719) (lf 945832893065084940) (lf 8120901719) (lf 8120901719)) (node (lf 3424597) (lf 7785037860) (lf 3424597) (lf 3424597))) (node (node (lf 86321931657363) (lf 8043708269816829296716) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009373) (lf 141300801110090) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 7453232281387094294542) (lf 8523604055) (lf 8523604055)) (node (lf 9372080975723843518480) (lf 8781559997477323096102) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 85837127663781805736230924) (lf 1157503178955145228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14362935495) (lf 765696601867108360) (lf 14362935495) (lf 14362935495)) (node (lf 140203907735727) (lf 1071938082556903444) (lf 140203907735727) (lf 140203907735727)) (node (lf 9297996768450533867548) (lf 111058459639858) (lf 9297996768450533867548) (lf 9297996768450533867548))) (node (node (lf 102816082665643) (lf 1157533965818052628) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465229) (lf 945866977925742600) (lf 5436465229) (lf 5436465229)) (node (lf 14020102025498824769596) (lf 6272640667264605274138) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 7600959370658021179432))) (node (node (node (lf 6346382602072256233604) (lf 9150666023434607001652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544570728486) (lf 1157540564364312618) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 52232909840411) (lf 909804098328018956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408249) (lf 1107994367903711268) (lf 3408249) (lf 3408249))) (node (node (lf 10671562899) (lf 9150666041026793046100) (lf 10671562899) (lf 10671562899)) (node (lf 4228309023) (lf 1157560360137310318) (lf 4228309023) (lf 4228309023)) (node (lf 761945) (lf 909805195020877838) (lf 761945) (lf 761945)) (node (lf 7379535382582227583000) (lf 93466273398826) (lf 7379535382582227583000) (lf 7379535382582227583000))) (node (node (lf 52228882915343) (lf 1157555955514064908) (lf 52228882915343) (lf 52228882915343)) (node (lf 6040420427) (lf 130849265975304) (lf 6040420427) (lf 6040420427)) (node (lf 66528305913909) (lf 765693307493105684) (lf 66528305913909) (lf 66528305913909)) (node (lf 6862963501421172195358) (lf 1126008766681628740) (lf 6862963501421172195358) (lf 6862963501421172195358))) (node (node (lf 11611234445) (lf 1157516374034399258) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 639588115316588556) (lf 1728595) (lf 1728595)) (node (lf 2105473) (lf 891797393312727066) (lf 2105473) (lf 2105473)) (lf 9298140890235679752232)))) (node (node (node (node (lf 10000375941) (lf 7896026214343152943150) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 141298384551972) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 693631316213841932) (lf 119311307530389) (lf 119311307530389)) (node (lf 3408153) (lf 945840591928442906) (lf 3408153) (lf 3408153))) (node (node (lf 927837191354310794) (lf 8043708259921224646714) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33539064487979) (lf 137449758998578) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 666610817961197582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8043483056850111528976) (lf 765703203097755686) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 1269787) (lf 141296639508488) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 693632409685573640) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 7748542316153569624078) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 7895918118056491204636) (lf 8781559999676346351658) (lf 7895918118056491204636) (lf 7895918118056491204636))) (node (node (lf 3489988645) (lf 88520216051726) (lf 3489988645) (lf 3489988645)) (node (lf 990906280989769868) (lf 93465468026888) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144050661371592886) (lf 7748524305053594992660) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 9371873817837565493278) (lf 1071965570348154950) (lf 9371873817837565493278) (lf 9371873817837565493278)))) (node (node (node (lf 324281165013975049) (lf 9371873826633658515502) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 16174686383) (lf 141304022384676) (lf 16174686383) (lf 16174686383)) (node (lf 16577667287) (lf 9224119711366920847372) (lf 16577667287) (lf 16577667287)) (node (lf 3522861) (lf 891806189405683748) (lf 3522861) (lf 3522861))) (node (node (lf 10403094675) (lf 9371864833728054919240) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065261226) (lf 945864784204152902) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853197) (lf 891790796242845710) (lf 14832853197) (lf 14832853197)) (node (lf 9371783738148436525072) (lf 91267250290726) (lf 9371783738148436525072) (lf 9371783738148436525072))) (node (node (lf 8043618172539944263826) (lf 141300800765960) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 46184589230149) (lf 765693303332175880) (lf 46184589230149) (lf 46184589230149)) (node (lf 2072749) (lf 7748326146669990330388) (lf 2072749) (lf 2072749)) (node (lf 6862999529118679597084) (lf 7785185330) (lf 6862999529118679597084) (lf 6862999529118679597084))) (node (node (lf 57727649128485) (lf 88520618442772) (lf 57727649128485) (lf 57727649128485)) (node (lf 122609439694991) (lf 115454224400392) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204713140443) (lf 9224443974938138624020) (lf 140204713140443) (lf 140204713140443)) (lf 7527082322370501181480))) (node (node (node (lf 24191134990349) (lf 8043618184630142189620) (lf 24191134990349) (lf 24191134990349)) (node (lf 64324987412501) (lf 1157560355305472038) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901657) (lf 1107962482066341900) (lf 8120901657) (lf 8120901657)) (node (lf 3391835) (lf 111055641018404) (lf 3391835) (lf 3391835))) (node (node (lf 99516339658901) (lf 9372081008709192351820) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107373) (lf 1157555960211685458) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 747675611254013966) (lf 14967070935) (lf 14967070935)) (node (lf 7822122132363240767512) (lf 945847188998209574) (lf 7822122132363240767512) (lf 7822122132363240767512))) (node (node (lf 103914386186381) (lf 747686058225090572) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 909811792090447880) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654084812974) (lf 747678906567671828) (lf 139654084812974) (lf 139654084812974)) (node (lf 8043699236229295472668) (lf 1071972167417741362) (lf 8043699236229295472668) (lf 8043699236229295472668))) (node (node (lf 102266259734699) (lf 1157540562887917588) (lf 102266259734699) (lf 102266259734699)) (node (lf 7583965257) (lf 1126010965704917000) (lf 7583965257) (lf 7583965257)) (node (lf 69827243729007) (lf 7748380193164053757978) (lf 69827243729007) (lf 69827243729007)) (lf 9371846801737359360040))) (node (node (node (lf 7527046286980775231620) (lf 8043618185729653817398) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974287311014) (lf 141298653626410) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072629275) (lf 8781596011980690964492) (lf 67626072629275) (lf 67626072629275)) (node (lf 3391869) (lf 1071967769371164708) (lf 3391869) (lf 3391869))) (node (node (lf 14429708441) (lf 9150666042126304673878) (lf 14429708441) (lf 14429708441)) (node (lf 12819325111) (lf 1157562559697469558) (lf 12819325111) (lf 12819325111)) (node (lf 1056849) (lf 78073110609934) (lf 1056849) (lf 1056849)) (node (lf 8043681219631762702360) (lf 909820588183814186) (lf 8043681219631762702360) (lf 8043681219631762702360))) (node (node (lf 86441664369572614550798350) (lf 141296640360460) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119860593524939) (lf 765703198936973320) (lf 119860593524939) (lf 119860593524939)) (node (lf 65978550091828) (lf 9224137730163476873236) (lf 65978550091828) (lf 65978550091828)) (node (lf 7379508364282998194206) (lf 111058459639876) (lf 7379508364282998194206) (lf 7379508364282998194206))) (node (node (lf 1433647) (lf 141297579343898) (lf 1433647) (lf 1433647)) (node (lf 6040485971) (lf 639588117464072204) (lf 6040485971) (lf 6040485971)) (node (lf 1056881) (lf 891797393312874522) (lf 1056881) (lf 1056881)) (lf 9372026945722454507560)))) (node (node (node (node (lf 581641) (lf 8855274920576303972398) (lf 581641) (lf 581641)) (node (lf 8781505959783715651726) (lf 17247535140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990910679573217428) (lf 891789696731217932) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3375389) (lf 765703198936973348) (lf 3375389) (lf 3375389))) (node (node (lf 44531361898509) (lf 8043744288718243676218) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638576050203) (lf 141300800766020) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 6272586617472006963214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8043492064049366286352) (lf 891803990382493734) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 50031738740763) (lf 141297176444936) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 78068681129992) (lf 1548473) (lf 1548473)) (node (lf 66527500509225) (lf 8781596013080202592270) (lf 66527500509225) (lf 66527500509225)) (node (lf 9297870667660967264284) (lf 945849387216158762) (lf 9297870667660967264284) (lf 9297870667660967264284))) (node (node (lf 3154452519) (lf 1157536164438687758) (lf 3154452519) (lf 3154452519)) (node (lf 61029271330891) (lf 1125993373518610440) (lf 61029271330891) (lf 61029271330891)) (node (lf 113643749955257345633878072) (lf 9076689878363098628116) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 9298140884738121613342) (lf 9224480031222948347974) (lf 9298140884738121613342) (lf 9298140884738121613342)))) (node (node (node (lf 13624254603) (lf 9371900848231422787630) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 141298384650278) (lf 16174686377) (lf 16174686377)) (node (lf 14430134471) (lf 7748398199865981878284) (lf 14430134471) (lf 14430134471)) (node (lf 3473729) (lf 1107978974740693028) (lf 3473729) (lf 3473729))) (node (node (lf 14161240211) (lf 8855392028460266979400) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 1157555959406379078) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353237) (lf 1071934784022020110) (lf 16980353237) (lf 16980353237)) (node (lf 9371846788543219826704) (lf 7748524314949199642662) (lf 9371846788543219826704) (lf 9371846788543219826704))) (node (node (lf 1286173) (lf 17247830024) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 909808493555515400) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 747678904554389524) (lf 1957999) (lf 1957999)) (node (lf 6863008536317934354460) (lf 945864778902454322) (lf 6863008536317934354460) (lf 6863008536317934354460))) (node (node (lf 11812544678) (lf 1157518572655034388) (lf 11812544678) (lf 11812544678)) (node (lf 131405532684431) (lf 135247849619464) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654890217658) (lf 765696601867190298) (lf 139654890217658) (lf 139654890217658)) (lf 8855256902879259574312))) (node (node (node (lf 112710479093899) (lf 7822338320538517733428) (lf 112710479093899) (lf 112710479093899)) (node (lf 103366442524820) (lf 93469293445162) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564384921) (lf 76973599129612) (lf 14564384921) (lf 14564384921)) (node (lf 3473761) (lf 7785185316) (lf 3473761) (lf 3473761))) (node (node (lf 117108525670533) (lf 9298122896727891165262) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 1157560358258262098) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 765690006542303246) (lf 14967038159) (lf 14967038159)) (node (lf 8043492068447412797464) (lf 1071947978564812838) (lf 8043492068447412797464) (lf 8043492068447412797464))) (node (node (lf 121508719730837) (lf 141296639819788) (lf 121508719730837) (lf 121508719730837)) (node (lf 118761216090310) (lf 1125984577425457160) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129856913457) (lf 8781397857995132813332) (lf 62129856913457) (lf 62129856913457)) (node (lf 9150566931048665137180) (lf 130849266532402) (lf 9150566931048665137180) (lf 9150566931048665137180))) (node (node (lf 1417261) (lf 88520619098132) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 1126015363751493640) (lf 14027448521) (lf 14027448521)) (node (lf 115457138711704186097745982) (lf 9224119719063502241818) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 8855364989270316662824))) (node (node (node (lf 25840603766799) (lf 9371846809433940754486) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 10805084210) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 1071933684913651724) (lf 121510733439131) (lf 121510733439131)) (node (lf 3506557) (lf 115455700910116) (lf 3506557) (lf 3506557))) (node (node (lf 14429905055) (lf 9372026973210245202010) (lf 14429905055) (lf 14429905055)) (node (lf 12819292319) (lf 747674506507681800) (lf 12819292319) (lf 12819292319)) (node (lf 1827025) (lf 909805195021025294) (lf 1827025) (lf 1827025)) (node (lf 7822338305145354944536) (lf 93466273546282) (lf 7822338305145354944536) (lf 7822338305145354944536))) (node (node (lf 8191210140627843104910) (lf 725160913396727822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119860593516682) (lf 909818389160312840) (lf 119860593516682) (lf 119860593516682)) (node (lf 69827109511223) (lf 945837291111596052) (lf 69827109511223) (lf 69827109511223)) (node (lf 8043600158137004769310) (lf 115456506216516) (lf 8043600158137004769310) (lf 8043600158137004769310))) (node (node (lf 61026049777679) (lf 1157533966220705818) (lf 61026049777679) (lf 61026049777679)) (node (lf 117661972979858) (lf 9224011624975863758860) (lf 117661972979858) (lf 117661972979858)) (node (lf 2105585) (lf 1071941381092048922) (lf 2105585) (lf 2105585)) (lf 7600842279266732589100)))) (node (node (node (node (lf 1677860873) (lf 9150485876150976970798) (lf 1677860873) (lf 1677860873)) (node (lf 3288719377) (lf 141301337702436) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 6272640659568023879692) (lf 1761367) (lf 1761367)) (node (lf 3490077) (lf 909818389160312868) (lf 3490077) (lf 3490077))) (node (node (lf 82209907429036952849072136) (lf 9150566947541339553850) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 17247830084) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369947) (lf 693632414920163342) (lf 8389369947) (lf 8389369947)) (node (lf 7822176171160722800656) (lf 1071947978161668134) (lf 7822176171160722800656) (lf 7822176171160722800656))) (node (node (lf 102814874558611) (lf 141298384551944) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515697) (lf 945833992576417800) (lf 1515697) (lf 1515697)) (node (lf 65977744687144) (lf 1107963581578412046) (lf 65977744687144) (lf 65977744687144)) (node (lf 7379454319987958022172) (lf 93466273841194) (lf 7379454319987958022172) (lf 7379454319987958022172))) (node (node (lf 100617059377319) (lf 141296774479886) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 115454224252936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056315) (lf 909808496374530068) (lf 2056315) (lf 2056315)) (node (lf 7379481348182792060968) (lf 111058459885642) (lf 7379481348182792060968) (lf 7379481348182792060968)))) (node (node (node (lf 11476885643) (lf 9150666020136072118318) (lf 11476885643) (lf 11476885643)) (node (lf 3624304691) (lf 945847186716147745) (lf 3624304691) (lf 3624304691)) (node (lf 16577650887) (lf 9224137725765430362124) (lf 16577650887) (lf 16577650887)) (node (lf 3457357) (lf 111055640870948) (lf 3457357) (lf 3457357))) (node (node (lf 46732801155093) (lf 9298239987019668127816) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 1157562556476244038) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 6272640660667535507470) (lf 6376087639) (lf 6376087639)) (node (lf 8855391997673941401616) (lf 9076689888258703278118) (lf 8855391997673941401616) (lf 8855391997673941401616))) (node (node (lf 33537051025421) (lf 17247928328) (lf 33537051025421) (lf 33537051025421)) (node (lf 47284235075655) (lf 1107966880112607240) (lf 47284235075655) (lf 47284235075655)) (node (lf 69826438094895) (lf 891794094777729044) (lf 69826438094895) (lf 69826438094895)) (node (lf 7822257242551085383708) (lf 1107994367903711282) (lf 7822257242551085383708) (lf 7822257242551085383708))) (node (node (lf 32438747504683) (lf 88520618704916) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 108858631045128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072701) (lf 909811792090529818) (lf 2072701) (lf 2072701)) (lf 8855274917277769089064))) (node (node (node (lf 112709673787525) (lf 9150512901047276126260) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 1157533967294447658) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 9076689873965052117004) (lf 16711885001) (lf 16711885001)) (node (lf 3457393) (lf 945864778902454308) (lf 3457393) (lf 3457393))) (node (node (lf 7822230220957885309074) (lf 9150666037728258162766) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228341815) (lf 17247928424) (lf 4228341815) (lf 4228341815)) (node (lf 14966972575) (lf 765690008958222350) (lf 14966972575) (lf 14966972575)) (node (lf 6862999526919656341528) (lf 891806189405749290) (lf 6862999526919656341528) (lf 6862999526919656341528))) (node (node (lf 8117414157133615939724) (lf 909815644810723340) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14497218761) (lf 4563697672) (lf 14497218761) (lf 14497218761)) (node (lf 16175194289) (lf 765693305077186580) (lf 16175194289) (lf 16175194289)) (node (lf 9372062967922403770396) (lf 945864778902454340) (lf 9372062967922403770396) (lf 9372062967922403770396))) (node (node (lf 11068316686594672508940) (lf 88521021095962) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432081) (lf 1126030756914511880) (lf 14027432081) (lf 14027432081)) (node (lf 9445881521099734106334) (lf 7748398207562563272730) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 9150539916047970631720))) (node (node (node (lf 351306061715734543) (lf 9150666024534118629430) (lf 351306061715734543) (lf 351306061715734543)) (node (lf 12416639129) (lf 111061479538738) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 666610812592488462) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473791) (lf 130849266532388) (lf 3473791) (lf 3473791))) (node (node (lf 117659959279768) (lf 9372063014101892137072) (lf 117659959279768) (lf 117659959279768)) (node (lf 516157) (lf 891789696731021320) (lf 516157) (lf 516157)) (node (lf 1810641) (lf 78073110757390) (lf 1810641) (lf 1810641)) (node (lf 6346391615862070296604) (lf 7748524317148222898218) (lf 6346391615862070296604) (lf 6346391615862070296604))) (node (node (lf 270361) (lf 88520215789582) (lf 270361) (lf 270361)) (node (lf 42336231399437) (lf 91267250044936) (lf 42336231399437) (lf 42336231399437)) (node (lf 69277286588470) (lf 1107966880112853012) (lf 69277286588470) (lf 69277286588470)) (node (lf 8043618172535514284062) (lf 1126035154961088580) (lf 8043618172535514284062) (lf 8043618172535514284062))) (node (node (lf 131403519221927) (lf 1157540563290570778) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972369477) (lf 666609715228344332) (lf 48933972369477) (lf 48933972369477)) (node (lf 3514795) (lf 7453376403172240179226) (lf 3514795) (lf 3514795)) (lf 7527172396562072010796))))) (node (node (node (node (node (lf 1204357) (lf 7379508373079091216430) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 1157560354500165658) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 693631311784656908) (lf 64327135043605) (lf 64327135043605)) (node (lf 3457297) (lf 7748542322750639390746) (lf 3457297) (lf 3457297))) (node (node (lf 927828394321764490) (lf 8855337977568157040698) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622825) (lf 141303216980018) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 7453151216593801478158) (lf 138003407855771) (lf 138003407855771)) (node (lf 6862891436130552741904) (lf 765703200681836582) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 12416393365) (lf 76968028635144) (lf 12416393365) (lf 12416393365)) (node (lf 466993) (lf 1107962482066030600) (lf 466993) (lf 466993)) (node (lf 1777825) (lf 891790799330131982) (lf 1777825) (lf 1777825)) (node (lf 7379409283991684235292) (lf 9224263843047671382058) (lf 7379409283991684235292) (lf 7379409283991684235292))) (node (node (lf 1319057) (lf 1157518572252381198) (lf 1319057) (lf 1319057)) (node (lf 121509793849485) (lf 891806189405683720) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654621749462) (lf 1107966880113000468) (lf 139654621749462) (lf 139654621749462)) (node (lf 8043681222930297585694) (lf 8781596043866528170054) (lf 8043681222930297585694) (lf 8043681222930297585694)))) (node (node (node (lf 22541666230281) (lf 8855364992568851546158) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702701) (lf 17247928356) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 747674510937079820) (lf 119311441748167) (lf 119311441748167)) (node (lf 3473695) (lf 1125991174495322148) (lf 3473695) (lf 3473695))) (node (node (lf 936845490254913678) (lf 9372026955618059157562) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 138001528610971) (lf 141303753916484) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241755165) (lf 765690004797423630) (lf 6241755165) (lf 6241755165)) (node (lf 7822257235954015617040) (lf 945847186716393510) (lf 7822257235954015617040) (lf 7822257235954015617040))) (node (node (lf 120409073868947) (lf 17247535112) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105505) (lf 1125977980355592200) (lf 2105505) (lf 2105505)) (node (lf 16980517037) (lf 6272586620770541846548) (lf 16980517037) (lf 16980517037)) (node (lf 9297933718055750565916) (lf 115454224400434) (lf 9297933718055750565916) (lf 9297933718055750565916))) (node (node (lf 22542605918217) (lf 1157560353694859278) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609439695047) (lf 137447141163016) (lf 122609439695047) (lf 122609439695047)) (node (lf 69277555056698) (lf 9224317874148572020756) (lf 69277555056698) (lf 69277555056698)) (lf 9150368779262130241576))) (node (node (node (lf 42333143965709) (lf 7379535397975390371892) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834789) (lf 1157555957258895398) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973385289) (lf 76972793675788) (lf 5973385289) (lf 5973385289)) (node (lf 3539285) (lf 135247849472036) (lf 3539285) (lf 3539285))) (node (node (lf 99516071190675) (lf 9371900864724097204300) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107757) (lf 1157560357721391178) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 7748380186566983991310) (lf 6376054815) (lf 6376054815)) (node (lf 5829873772398985314328) (lf 909818391979180070) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 86322065875085) (lf 725164211797442572) (lf 86322065875085) (lf 86322065875085)) (node (lf 14362984647) (lf 84665750994952) (lf 14362984647) (lf 14362984647)) (node (lf 132507191861423) (lf 81371645378580) (lf 132507191861423) (lf 132507191861423)) (node (lf 9371783744745506291740) (lf 1107996566926999602) (lf 9371783744745506291740) (lf 9371783744745506291740))) (node (node (lf 96218878664843) (lf 1157536164841340948) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436465169) (lf 111057654333448) (lf 5436465169) (lf 5436465169)) (node (lf 16980599005) (lf 747682203894595610) (lf 16980599005) (lf 16980599005)) (lf 8855337967672552390696))) (node (node (node (lf 7526974222789667537028) (lf 9372026952319524274228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639143) (lf 141298653528106) (lf 12416639143) (lf 12416639143)) (node (lf 67626072694859) (lf 9076707888363561631756) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 1126008766681628708) (lf 3449251) (lf 3449251))) (node (node (lf 12282175635) (lf 9372026969911710318676) (lf 12282175635) (lf 12282175635)) (node (lf 8523341879) (lf 1157562559160598638) (lf 8523341879) (lf 8523341879)) (node (lf 761937) (lf 945833992576712718) (lf 761937) (lf 761937)) (node (lf 8043618169236979400728) (lf 1107978974740758570) (lf 8043618169236979400728) (lf 8043618169236979400728))) (node (node (lf 52231030431771) (lf 76973598842892) (lf 52231030431771) (lf 52231030431771)) (node (lf 6040436811) (lf 7784923144) (lf 6040436811) (lf 6040436811)) (node (lf 68727329169461) (lf 8781415872393642328084) (lf 68727329169461) (lf 68727329169461)) (node (lf 8043555122140730982430) (lf 945866977925742660) (lf 8043555122140730982430) (lf 8043555122140730982430))) (node (node (lf 11879686285) (lf 765700457674129434) (lf 11879686285) (lf 11879686285)) (node (lf 50033618231379) (lf 6124958620587021942796) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056895) (lf 945840589646479386) (lf 1056895) (lf 1056895)) (lf 9371927866530652176424)))) (node (node (node (node (lf 9933258885) (lf 9150404811357684154414) (lf 9933258885) (lf 9933258885)) (node (lf 7010555477762724118670) (lf 141298653020196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510330785941) (lf 9224065668171392303116) (lf 121510330785941) (lf 121510330785941)) (node (lf 3424537) (lf 84670180818970) (lf 3424537) (lf 3424537))) (node (node (lf 1187857) (lf 9298086856935755857978) (lf 1187857) (lf 1187857)) (node (lf 33539064487963) (lf 141304022384690) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675162) (lf 9224038647673139658766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 6862900443329807499280) (lf 765703203903062054) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 32437673631771) (lf 88520215609352) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 78067741605896) (lf 1564849) (lf 1564849)) (node (lf 66528037642313) (lf 909805197034340366) (lf 66528037642313) (lf 66528037642313)) (node (lf 8043492070646436053020) (lf 909820591002435626) (lf 8043492070646436053020) (lf 8043492070646436053020))) (node (node (lf 3490021413) (lf 141296774184974) (lf 3490021413) (lf 3490021413)) (node (lf 1695823) (lf 1071950177184858120) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 891794097059708948) (lf 2039929) (lf 2039929)) (node (lf 8043744273325080887326) (lf 108859436630086) (lf 8043744273325080887326) (lf 8043744273325080887326)))) (node (node (node (lf 9597722763) (lf 8855392014166615818286) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 765703206922960934) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631495) (lf 765688905822715916) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522871) (lf 909820588183601188) (lf 3522871) (lf 3522871))) (node (node (lf 14161191059) (lf 8855365006862502707272) (lf 14161191059) (lf 14161191059)) (node (lf 1126004373065261210) (lf 1157540566243360838) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353243) (lf 909805195020763150) (lf 16980353243) (lf 16980353243)) (node (lf 7527172381168909221904) (lf 1107976775717650470) (lf 7527172381168909221904) (lf 7527172381168909221904))) (node (node (lf 8043618172539944263818) (lf 115459526115336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5100863557) (lf 81367216062472) (lf 5100863557) (lf 5100863557)) (node (lf 1679533) (lf 693635713455046676) (lf 1679533) (lf 1679533)) (node (lf 7379508363183486566428) (lf 135247849619506) (lf 7379508363183486566428) (lf 7379508363183486566428))) (node (node (lf 57727112224777) (lf 747686058761961492) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 6979878920) (lf 131405532717199) (lf 131405532717199)) (node (lf 139105067032763) (lf 1107966880113393684) (lf 139105067032763) (lf 139105067032763)) (lf 7822230227550390878248))) (node (node (node (lf 41784394874893) (lf 7822320306140008218676) (lf 41784394874893) (lf 41784394874893)) (node (lf 64324987297813) (lf 1157562554328760358) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 1125976880844259340) (lf 14564384981) (lf 14564384981)) (node (lf 3375457) (lf 115454224400420) (lf 3375457) (lf 3375457))) (node (node (lf 99516071190661) (lf 8043744299713359953998) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685107357) (lf 115456506216481) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 9076545759876487626766) (lf 14967070927) (lf 14967070927)) (node (lf 8043483061248158040088) (lf 9224317884044176670758) (lf 8043483061248158040088) (lf 8043483061248158040088))) (node (node (lf 121506572230797) (lf 1157516373094875148) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 945840589646282760) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436039342) (lf 7305658332095684329492) (lf 131957436039342) (lf 131957436039342)) (node (lf 8043708243428550230044) (lf 115456506216498) (lf 8043708243428550230044) (lf 8043708243428550230044))) (node (node (lf 95669055742090) (lf 88520618999828) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436416017) (lf 115455700910088) (lf 5436416017) (lf 5436416017)) (node (lf 69827243663455) (lf 747682207518474266) (lf 69827243663455) (lf 69827243663455)) (lf 7822338313941447966760))) (node (node (node (lf 7527046286980976582788) (lf 9297996782744185028662) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825655833) (lf 1157560355573907498) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 945832895347048460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 111058459639844) (lf 3416479) (lf 3416479))) (node (node (lf 14429905049) (lf 9372026971011221946454) (lf 14429905049) (lf 14429905049)) (node (lf 12819325103) (lf 639588113840177160) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 1107963581577969678) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 8855337958876459368472) (lf 945849385739649066) (lf 8855337958876459368472) (lf 8855337958876459368472))) (node (node (lf 10551960982613844549646) (lf 1157560353560641548) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 981897982156300426) (lf 91262820859912) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68177573347380) (lf 81368424267796) (lf 68177573347380) (lf 68177573347380)) (node (lf 7527082316872943042590) (lf 1126010965704917060) (lf 7527082316872943042590) (lf 7527082316872943042590))) (node (node (lf 25841409253391) (lf 88521021358106) (lf 25841409253391) (lf 25841409253391)) (node (lf 6040502355) (lf 7305550241306580729868) (lf 6040502355) (lf 6040502355)) (node (lf 2105599) (lf 909811792090791962) (lf 2105599) (lf 2105599)) (lf 9298275998224501112872)))) (node (node (node (node (lf 319503) (lf 9371783754641110941742) (lf 319503) (lf 319503)) (node (lf 8781505959783715618958) (lf 108862456250404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118761551708308) (lf 945832893064970252) (lf 118761551708308) (lf 118761551708308)) (node (lf 3391773) (lf 91262820859940) (lf 3391773) (lf 3391773))) (node (node (lf 26939175854089) (lf 9298122885732774887482) (lf 26939175854089) (lf 26939175854089)) (node (lf 67624193450011) (lf 115454224400417) (lf 67624193450011) (lf 67624193450011)) (node (lf 1810525) (lf 693632412504244238) (lf 1810525) (lf 1810525)) (node (lf 6641584550441164013584) (lf 909818389160411174) (lf 6641584550441164013584) (lf 6641584550441164013584))) (node (node (lf 49481915793435) (lf 88521021014024) (lf 49481915793435) (lf 49481915793435)) (node (lf 1548465) (lf 78069889089544) (lf 1548465) (lf 1548465)) (node (lf 65978214719560) (lf 945833994858676238) (lf 65978214719560) (lf 65978214719560)) (node (lf 9371657643955939688476) (lf 8781596028473365381162) (lf 9371657643955939688476) (lf 9371657643955939688476))) (node (node (lf 3691323431) (lf 945844441963970574) (lf 3691323431) (lf 3691323431)) (node (lf 61028197556239) (lf 4563812360) (lf 61028197556239) (lf 61028197556239)) (node (lf 140754200477912) (lf 9224263830953043476500) (lf 140754200477912) (lf 140754200477912)) (node (lf 9371927861033094037534) (lf 8781596046065551425610) (lf 9371927861033094037534) (lf 9371927861033094037534)))) (node (node (node (lf 10403045515) (lf 8855401021365870575662) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 141298384797734) (lf 16174686353) (lf 16174686353)) (node (lf 16577650899) (lf 8781415867995595816972) (lf 16577650899) (lf 16577650899)) (node (lf 3506497) (lf 1125993373518610468) (lf 3506497) (lf 3506497))) (node (node (lf 1220629) (lf 9150539933640156676168) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 108860309143622) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 78073110495246) (lf 14832803997) (lf 14832803997)) (node (lf 7822338300747308433424) (lf 891803992664358950) (lf 7822338300747308433424) (lf 7822338300747308433424))) (node (node (lf 15944730714125) (lf 130852689133576) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302198343) (lf 945837291111350280) (lf 5302198343) (lf 5302198343)) (node (lf 69826572574799) (lf 765693303332306964) (lf 69826572574799) (lf 69826572574799)) (node (lf 8043600157037493141532) (lf 108858631045170) (lf 8043600157037493141532) (lf 8043600157037493141532))) (node (node (lf 12349415590) (lf 88520618557460) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125297862) (lf 137447141310472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144052860663316666) (lf 84665751076890) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9150404808059149271080))) (node (node (node (lf 112711552835723) (lf 8855355988668131672116) (lf 112711552835723) (lf 112711552835723)) (node (lf 12349513876) (lf 141298653233194) (lf 12349513876) (lf 12349513876)) (node (lf 14564368585) (lf 7748524300655548481548) (lf 14564368585) (lf 14564368585)) (node (lf 3490145) (lf 135247849619492) (lf 3490145) (lf 3490145))) (node (node (lf 117110136348821) (lf 9371909873022863589454) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 1157562557281550418) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 7305676343195658960910) (lf 17114587351) (lf 17114587351)) (node (lf 6641584554839210524696) (lf 9224443984833743274022) (lf 6641584554839210524696) (lf 6641584554839210524696))) (node (node (lf 6936696433977169445004) (lf 88520081833996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13960290502) (lf 91262015537160) (lf 13960290502) (lf 13960290502)) (node (lf 13577380161132323012656) (lf 747678909788897300) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 9298140883638609985564) (lf 7785480242) (lf 9298140883638609985564) (lf 9298140883638609985564))) (node (node (lf 26941055131685) (lf 141297177231380) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 7785480200) (lf 16174948559) (lf 16174948559)) (node (lf 140204578889967) (lf 765696602404110362) (lf 140204578889967) (lf 140204578889967)) (lf 9150512894450206359592))) (node (node (node (lf 43432789811215) (lf 7896134305132256542774) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 17247535154) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 9224443970540092112908) (lf 138003542139083) (lf 138003542139083)) (node (lf 3539325) (lf 1071972167417741348) (lf 3539325) (lf 3539325))) (node (node (lf 100066162573458) (lf 9298276025712291807322) (lf 100066162573458) (lf 100066162573458)) (node (lf 17114325175) (lf 765688905285599240) (lf 17114325175) (lf 17114325175)) (node (lf 2105567) (lf 945833992576860174) (lf 2105567) (lf 2105567)) (node (lf 9372026936926361485336) (lf 1107978974740906026) (lf 9372026936926361485336) (lf 9372026936926361485336))) (node (node (lf 1318945) (lf 1157506477624295438) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 945847186716147720) (lf 1679437) (lf 1679437)) (node (lf 66528440148023) (lf 81370840186900) (lf 66528440148023) (lf 66528440148023)) (node (lf 7527109338470707314718) (lf 7785480260) (lf 7527109338470707314718) (lf 7527109338470707314718))) (node (node (lf 97318524510375) (lf 909815645750247450) (lf 97318524510375) (lf 97318524510375)) (node (lf 119860996235410) (lf 666609713080860684) (lf 119860996235410) (lf 119860996235410)) (node (lf 3416479) (lf 84670180524058) (lf 3416479) (lf 3416479)) (lf 8855220876281263800364)))) (node (node (node (node (lf 2751602697) (lf 9371846805035894243374) (lf 2751602697) (lf 2751602697)) (node (lf 3288702993) (lf 10805379108) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907539) (lf 747674507313201164) (lf 65427317907539) (lf 65427317907539)) (node (lf 3522845) (lf 945847186716147748) (lf 3522845) (lf 3522845))) (node (node (lf 82209907429036952849055752) (lf 9298140900131284402234) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924883483) (lf 141303216980036) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869853) (lf 8781343811501069385742) (lf 6241869853) (lf 6241869853)) (node (lf 9150341744470226436112) (lf 91267250143270) (lf 9150341744470226436112) (lf 9150341744470226436112))) (node (node (lf 120407060603027) (lf 93461307203592) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515681) (lf 78072305008648) (lf 1515681) (lf 1515681)) (node (lf 2072817) (lf 1071934784425279502) (lf 2072817) (lf 2072817)) (node (lf 7822176177757792567324) (lf 9224443987032766529578) (lf 7822176177757792567324) (lf 7822176177757792567324))) (node (node (lf 11678318759) (lf 1157555955648282638) (lf 11678318759) (lf 11678318759)) (node (lf 114912858300615) (lf 6979731464) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827377979483) (lf 9076707892761608142868) (lf 69827377979483) (lf 69827377979483)) (node (lf 7600842277067709333544) (lf 9224444004624952574026) (lf 7600842277067709333544) (lf 7600842277067709333544)))) (node (node (node (lf 13624369291) (lf 9372026949020989390894) (lf 13624369291) (lf 13624369291)) (node (lf 3892740147) (lf 945847192018108454) (lf 3892740147) (lf 3892740147)) (node (lf 9076798002144061571270) (lf 76970377756684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3539277) (lf 115454224252964) (lf 3539277) (lf 3539277))) (node (node (lf 46732801187861) (lf 9372026963314640552008) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 1157540566511796298) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 747675606824828942) (lf 6376087631) (lf 6376087631)) (node (lf 9150539902853831098384) (lf 9224263840848648126502) (lf 9150539902853831098384) (lf 9150539902853831098384))) (node (node (lf 85837127537679366701088780) (lf 135250735710216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 1125981278890524680) (lf 118211393167559) (lf 118211393167559)) (node (lf 61580100878382) (lf 909808493555646484) (lf 61580100878382) (lf 61580100878382)) (node (lf 8043618171436002656284) (lf 1126008766681628722) (lf 8043618171436002656284) (lf 8043618171436002656284))) (node (node (lf 3087368235) (lf 891794094777704468) (lf 3087368235) (lf 3087368235)) (node (lf 8781650092566125265038) (lf 1071965570347876360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727732084829) (lf 945840589646364698) (lf 68727732084829) (lf 68727732084829)) (lf 9150422822457658785832))) (node (node (node (lf 95118293049477) (lf 8855392017465150701620) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508531) (lf 909820591874850858) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564270233) (lf 9224263826554996965388) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 108858631045156) (lf 3482023) (lf 3482023))) (node (node (lf 7822230218758660702340) (lf 9298239990318203011150) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341807) (lf 141303753916520) (lf 4228341807) (lf 4228341807)) (node (lf 778333) (lf 765690009763528718) (lf 778333) (lf 778333)) (node (lf 7379508360984463310872) (lf 909820588183666730) (lf 7379508360984463310872) (lf 7379508360984463310872))) (node (node (lf 8117414157133615890572) (lf 945844441829752844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 108856349065224) (lf 1663051) (lf 1663051)) (node (lf 1153054011731607728) (lf 7305676346494193844244) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 6862945487022662680606) (lf 108858631045188) (lf 6862945487022662680606) (lf 6862945487022662680606))) (node (node (lf 97318390292621) (lf 747682203089248282) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948553) (lf 137447141703688) (lf 16174948553) (lf 16174948553)) (node (lf 9445881521099733975230) (lf 765696606027989018) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9298113868637915480104))) (node (node (node (lf 113811198713999) (lf 9372026953419035902006) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 141300800766002) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 6124985643284297842702) (lf 138003676356811) (lf 138003676356811)) (node (lf 3539327) (lf 7785480228) (lf 3539327) (lf 3539327))) (node (node (lf 117659959279762) (lf 9372081028500401651824) (lf 117659959279762) (lf 117659959279762)) (node (lf 516153) (lf 945832893064773640) (lf 516153) (lf 516153)) (node (lf 2105565) (lf 1125977980356034574) (lf 2105565) (lf 2105565)) (node (lf 6420178592157042720796) (lf 891806191687614506) (lf 6420178592157042720796) (lf 6420178592157042720796))) (node (node (lf 270353) (lf 141296773922830) (lf 270353) (lf 270353)) (node (lf 12249052440094493458444) (lf 1107976775717404680) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69277219209270) (lf 1125981278890770452) (lf 69277219209270) (lf 69277219209270)) (node (lf 8855274911780210950174) (lf 7748542346939895201862) (lf 8855274911780210950174) (lf 8855274911780210950174))) (node (node (lf 131403519221903) (lf 141297579786266) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995625029) (lf 666609718449569804) (lf 51132995625029) (lf 51132995625029)) (node (lf 3547567) (lf 7748524308352129875994) (lf 3547567) (lf 3547567)) (lf 8043708252224643252268))))) (node (node (node (node (node (lf 1204363) (lf 7822230230848925761582) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1125988427864424474) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 7305604284502109274124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3490065) (lf 909811794909413402) (lf 3490065) (lf 3490065))) (node (node (lf 927837190414786698) (lf 9150485882748046737466) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622809) (lf 17247928370) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 7748299121773691174926) (lf 138003407790235) (lf 138003407790235)) (node (lf 7379400270195359711248) (lf 7305676356389798494246) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 14563877013) (lf 88520081375240) (lf 14563877013) (lf 14563877013)) (node (lf 96718788214909369626001440) (lf 1125976880843948040) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 9076689875064563744782) (lf 2105553) (lf 2105553)) (node (lf 7526983236581629083676) (lf 7748542331546732412970) (lf 7526983236581629083676) (lf 7526983236581629083676))) (node (node (lf 29140078370853) (lf 88520215904270) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 909820588183601160) (lf 13758980237) (lf 13758980237)) (node (lf 139654621749430) (lf 1125981278890917908) (lf 139654621749430) (lf 139654621749430)) (node (lf 8043699237328807100446) (lf 945864781184254022) (lf 8043699237328807100446) (lf 8043699237328807100446)))) (node (node (node (lf 40133852274697) (lf 9150512897748741242926) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702697) (lf 141303753916452) (lf 11879702697) (lf 11879702697)) (node (lf 14564384979) (lf 8781397853597086302220) (lf 14564384979) (lf 14564384979)) (node (lf 3490079) (lf 93461844148260) (lf 3490079) (lf 3490079))) (node (node (lf 936845490254913676) (lf 9298276008120105762874) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 138001260044443) (lf 141304022384708) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 78068681310222) (lf 8389369885) (lf 8389369885)) (node (lf 8043618164838932889616) (lf 91266444984358) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 6862900449933387776138) (lf 108862456250376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445588753034933305504) (lf 81366276538376) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16174915757) (lf 693635709831168020) (lf 16174915757) (lf 16174915757)) (node (lf 7379481341585722294300) (lf 6979878962) (lf 7379481341585722294300) (lf 7379481341585722294300))) (node (node (lf 57727112241189) (lf 1157562552718147598) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 108856349327368) (lf 131405532717255) (lf 131405532717255)) (node (lf 68177976049722) (lf 81371645935636) (lf 68177976049722) (lf 68177976049722)) (lf 9371729708147047514152))) (node (node (node (lf 42334217707533) (lf 7527109350565335220276) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 91270270582822) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385241) (lf 1071933684510507020) (lf 5973385241) (lf 5973385241)) (node (lf 3359063) (lf 137447141163044) (lf 3359063) (lf 3359063))) (node (node (lf 99516339626131) (lf 9372026965513663807564) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 1157562556744679498) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 747675610448707598) (lf 6375989279) (lf 6375989279)) (node (lf 6862891440528599253016) (lf 945847188192903206) (lf 6862891440528599253016) (lf 6862891440528599253016))) (node (node (lf 103914386186389) (lf 88520081571852) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 84666958954504) (lf 1646665) (lf 1646665)) (node (lf 140203773255855) (lf 1125981278890655764) (lf 140203773255855) (lf 140203773255855)) (node (lf 7527172387765978988572) (lf 1126010965704917042) (lf 7527172387765978988572) (lf 7527172387765978988572))) (node (node (lf 102816082649227) (lf 945837291111456788) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436448841) (lf 111058459639816) (lf 5436448841) (lf 5436448841)) (node (lf 1153060609606779068) (lf 747682205102555162) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9150485872852442087464))) (node (node (node (lf 7527046280383705464964) (lf 9372062981116543303732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819292327) (lf 1157555957527330858) (lf 12819292327) (lf 12819292327)) (node (lf 50033349713947) (lf 9224281840953506480140) (lf 50033349713947) (lf 50033349713947)) (node (lf 3539321) (lf 945866977925742628) (lf 3539321) (lf 3539321))) (node (node (lf 14429659283) (lf 9298140915524447191126) (lf 14429659283) (lf 14429659283)) (node (lf 4228243487) (lf 141303753916532) (lf 4228243487) (lf 4228243487)) (node (lf 729169) (lf 78072305303566) (lf 729169) (lf 729169)) (node (lf 7600959361861928157208) (lf 1125993373518676010) (lf 7600959361861928157208) (lf 7600959361861928157208))) (node (node (lf 10551960966121102983182) (lf 88520082227212) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 120410416455883) (lf 135247849357320) (lf 120410416455883) (lf 120410416455883)) (node (lf 68177774944340) (lf 765693308298412052) (lf 68177774944340) (lf 68177774944340)) (node (lf 7600842271570151194654) (lf 111057654333508) (lf 7600842271570151194654) (lf 7600842271570151194654))) (node (node (lf 12684992653) (lf 1157518573057687578) (lf 12684992653) (lf 12684992653)) (node (lf 49483795300435) (lf 6272532573176966791180) (lf 49483795300435) (lf 49483795300435)) (node (lf 1056893) (lf 84669375070234) (lf 1056893) (lf 1056893)) (lf 9150666016837537234984)))) (node (node (node (node (lf 122889) (lf 7600896323561772761134) (lf 122889) (lf 122889)) (node (lf 8781505959783715651750) (lf 17247387684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120960776315090) (lf 747674506507878412) (lf 120960776315090) (lf 120960776315090)) (node (lf 3490073) (lf 1071941381495046170) (lf 3490073) (lf 3490073))) (node (node (lf 9346855575561) (lf 9371873833230728282170) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232283) (lf 108862456250436) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029609626) (lf 693632410356760590) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7379409277394614468624) (lf 9224137740059081523238) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 50029859676187) (lf 141296773742600) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 747675606019325960) (lf 1564833) (lf 1564833)) (node (lf 66528037642281) (lf 909805197839646734) (lf 66528037642281) (lf 66528037642281)) (node (lf 8855148809891132719132) (lf 9076707904856236048426) (lf 8855148809891132719132) (lf 8855148809891132719132))) (node (node (lf 1368103) (lf 891801246435426318) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 93466273333256) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440393833) (lf 8781541973183208931348) (lf 66528440393833) (lf 66528440393833)) (node (lf 8855419026968287068190) (lf 1126008766681907270) (lf 8855419026968287068190) (lf 8855419026968287068190)))) (node (node (node (lf 10403029131) (lf 9150539919346505515054) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 1157518573862993958) (lf 11879686289) (lf 11879686289)) (node (lf 14967038163) (lf 765688907030675468) (lf 14967038163) (lf 14967038163)) (node (lf 3408193) (lf 945849385739436068) (lf 3408193) (lf 3408193))) (node (node (lf 1269907) (lf 9150512912042392404040) (lf 1269907) (lf 1269907)) (node (lf 9224227824150619963546) (lf 108862456528966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 945833992576598030) (lf 14832853149) (lf 14832853149)) (node (lf 7822320286348798918672) (lf 1125991174495567910) (lf 7822320286348798918672) (lf 7822320286348798918672))) (node (node (lf 8043618171440365453450) (lf 141301337702408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5637734469) (lf 81368424022024) (lf 5637734469) (lf 5637734469)) (node (lf 16980222125) (lf 693635714260353044) (lf 16980222125) (lf 16980222125)) (node (lf 7822230220953321111580) (lf 137447141310514) (lf 7822230220953321111580) (lf 7822230220953321111580))) (node (node (lf 101166882300070) (lf 1157516373631746068) (lf 101166882300070) (lf 101166882300070)) (node (lf 131406606491847) (lf 130849266237448) (lf 131406606491847) (lf 131406606491847)) (node (lf 140204578660539) (lf 1125981278891311124) (lf 140204578660539) (lf 140204578660539)) (lf 9150395800859894513704))) (node (node (node (lf 112709673787531) (lf 8855337974269622157364) (lf 112709673787531) (lf 112709673787531)) (node (lf 103366442524820) (lf 93469293297706) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564384969) (lf 891789696731480076) (lf 14564384969) (lf 14564384969)) (node (lf 3408225) (lf 6979878948) (lf 3408225) (lf 3408225))) (node (node (lf 117108257235077) (lf 8855401038958056620110) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091067) (lf 115459526393938) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 9224119712466432475150) (lf 17114587355) (lf 17114587355)) (node (lf 6862900447727854010392) (lf 1071947978162110502) (lf 6862900447727854010392) (lf 6862900447727854010392))) (node (node (lf 103914386137229) (lf 765700456734605324) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 84670180179976) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017433774) (lf 7748380189865518874644) (lf 139654017433774) (lf 139654017433774)) (node (lf 8043735265026314502172) (lf 1108000964973576242) (lf 8043735265026314502172) (lf 8043735265026314502172))) (node (node (lf 102266125508746) (lf 1157555956050935828) (lf 102266125508746) (lf 102266125508746)) (node (lf 7583965201) (lf 1071972167417741320) (lf 7583965201) (lf 7583965201)) (node (lf 69827243663423) (lf 8781397861293667696666) (lf 69827243663423) (lf 69827243663423)) (lf 9150503887250951602216))) (node (node (node (lf 1171471) (lf 8855337975369133785142) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 1125993376136511530) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 9224317869750525509644) (lf 121510733439179) (lf 121510733439179)) (node (lf 3441021) (lf 1107996566926999588) (lf 3441021) (lf 3441021))) (node (node (lf 12282224787) (lf 9372062999808240975958) (lf 12282224787) (lf 12282224787)) (node (lf 17114325179) (lf 693631310173929480) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 1125977980355887118) (lf 1827037) (lf 1827037)) (node (lf 9298059816646293913624) (lf 93465468239914) (lf 9298059816646293913624) (lf 9298059816646293913624))) (node (node (lf 10671579279) (lf 1125988426924900364) (lf 10671579279) (lf 10671579279)) (node (lf 113263389532298) (lf 91264028819464) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023543) (lf 891794094777843732) (lf 2023543) (lf 2023543)) (node (lf 7822230222052832739358) (lf 115455700910148) (lf 7822230222052832739358) (lf 7822230222052832739358))) (node (node (lf 61026049810471) (lf 141297579491354) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953392339) (lf 7748272099076415275020) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105597) (lf 945840589646626842) (lf 2105597) (lf 2105597)) (lf 9372062974519473537064)))) (node (node (node (node (lf 581647) (lf 7600959373956556062766) (lf 581647) (lf 581647)) (node (lf 8781505959233624260750) (lf 141300532297764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960574963860) (lf 76972793561100) (lf 120960574963860) (lf 120960574963860)) (node (lf 3440925) (lf 91264028819492) (lf 3440925) (lf 3440925))) (node (node (lf 44531361898505) (lf 9371909862027747311674) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439015923739) (lf 115459526115396) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 7305604285601620901902) (lf 6241869909) (lf 6241869909)) (node (lf 7379454313390888255504) (lf 945847186716246054) (lf 7379454313390888255504) (lf 7379454313390888255504))) (node (node (lf 49481915809819) (lf 141297579147272) (lf 49481915809819) (lf 49481915809819)) (node (lf 1548449) (lf 891790796242665480) (lf 1548449) (lf 1548449)) (node (lf 65978214719528) (lf 1071934784022577166) (lf 65978214719528) (lf 65978214719528)) (node (lf 6641584557038233780252) (lf 945849388021465130) (lf 6641584557038233780252) (lf 6641584557038233780252))) (node (node (lf 3691372583) (lf 1157540562485264398) (lf 3691372583) (lf 3691372583)) (node (lf 61028197523471) (lf 108856349179912) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153058410315055288) (lf 7748542319452104507412) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 9372026940224896368670) (lf 945866980207509578) (lf 9372026940224896368670) (lf 9372026940224896368670)))) (node (node (node (lf 11476787339) (lf 9150548926545760272430) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 1157533967026012198) (lf 32439284441139) (lf 32439284441139)) (node (lf 14967038151) (lf 765688910251900940) (lf 14967038151) (lf 14967038151)) (node (lf 3522881) (lf 4563812388) (lf 3522881) (lf 3522881))) (node (node (lf 29139004497941) (lf 9371909869724328706120) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 141300532674630) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1107963581577854990) (lf 14832738461) (lf 14832738461)) (node (lf 8043708236831480463376) (lf 8781541983078813581350) (lf 8043708236831480463376) (lf 8043708236831480463376))) (node (node (lf 33537051025429) (lf 141303216979976) (lf 33537051025429) (lf 33537051025429)) (node (lf 5839069255) (lf 81370839941128) (lf 5839069255) (lf 5839069255)) (node (lf 69826572574767) (lf 81367216193556) (lf 69826572574767) (lf 69826572574767)) (node (lf 7527109337371195686940) (lf 1071965570347876402) (lf 7527109337371195686940) (lf 7527109337371195686940))) (node (node (lf 12349472937) (lf 141297176690708) (lf 12349472937) (lf 12349472937)) (node (lf 8191291231262545068174) (lf 909835981346619400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138555311210682) (lf 84666959036442) (lf 138555311210682) (lf 138555311210682)) (lf 7379535391378320605224))) (node (node (node (lf 86321394720901) (lf 9150503893848021368884) (lf 86321394720901) (lf 86321394720901)) (node (lf 12617949332) (lf 891806189405683745) (lf 12617949332) (lf 12617949332)) (node (lf 16711885013) (lf 891789699013197836) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 137447141310500) (lf 3514795) (lf 3514795))) (node (node (lf 6641530511650192507012) (lf 9298140911126400680014) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980091037) (lf 141303216980072) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 7453250295785603809294) (lf 14967038111) (lf 14967038111)) (node (lf 7379454317788934766616) (lf 1125991174495961126) (lf 7379454317788934766616) (lf 7379454317788934766616))) (node (node (lf 8117288054694580748428) (lf 141296639967244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14497161414) (lf 93461307228168) (lf 14497161414) (lf 14497161414)) (node (lf 13577380161131920359472) (lf 9224119715764967358484) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 9371927859933582409756) (lf 130849669234738) (lf 9371927859933582409756) (lf 9371927859933582409756))) (node (node (lf 33538124898341) (lf 1157560354097512468) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448465) (lf 130849669234696) (lf 14027448465) (lf 14027448465)) (node (lf 140204578824415) (lf 765696603612069914) (lf 140204578824415) (lf 140204578824415)) (lf 9371873823335123632168))) (node (node (node (lf 5301854223) (lf 9150512902146787754038) (lf 5301854223) (lf 5301854223)) (node (lf 12416639157) (lf 108862456250418) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 1107962482066882572) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359103) (lf 115456506216484) (lf 3359103) (lf 3359103))) (node (node (lf 117658348617874) (lf 9372063002007264231514) (lf 117658348617874) (lf 117658348617874)) (node (lf 12819226783) (lf 76969169485832) (lf 12819226783) (lf 12819226783)) (node (lf 1826977) (lf 78072305451022) (lf 1826977) (lf 1826977)) (node (lf 9372062965723380514840) (lf 1125993373518823466) (lf 9372062965723380514840) (lf 9372062965723380514840))) (node (node (lf 270367) (lf 725164211931660302) (lf 270367) (lf 270367)) (node (lf 44535388921925) (lf 91266444738568) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826975031351) (lf 1071938082557018132) (lf 69826975031351) (lf 69826975031351)) (node (lf 7600896314765679738910) (lf 130849669234756) (lf 7600896314765679738910) (lf 7600896314765679738910))) (node (node (lf 131403519221931) (lf 1157536165243994138) (lf 131403519221931) (lf 131403519221931)) (node (lf 119861130453138) (lf 6124985642184786214924) (lf 119861130453138) (lf 119861130453138)) (node (lf 3449251) (lf 1107970178647883802) (lf 3449251) (lf 3449251)) (lf 9371729710346070769708)))) (node (node (node (node (lf 2751668233) (lf 7822347324439237607470) (lf 2751668233) (lf 2751668233)) (node (lf 3288670225) (lf 17247830052) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 747674508521160716) (lf 65426781003847) (lf 65426781003847)) (node (lf 3359007) (lf 91266444738596) (lf 3359007) (lf 3359007))) (node (node (lf 97316511015053) (lf 9371927876426256826426) (lf 97316511015053) (lf 97316511015053)) (node (lf 103916399583387) (lf 7785185313) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369941) (lf 693632415725469710) (lf 8389369941) (lf 8389369941)) (node (lf 7379472327789397770256) (lf 1125991174495420454) (lf 7379472327789397770256) (lf 7379472327789397770256))) (node (node (lf 102814874558603) (lf 141298653020168) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105529) (lf 1071934784021839880) (lf 2105529) (lf 2105529)) (node (lf 1974477) (lf 1125977980356427790) (lf 1974477) (lf 1974477)) (node (lf 6862963500321660567580) (lf 1125993373519216682) (lf 6862963500321660567580) (lf 6862963500321660567580))) (node (node (lf 12215189671) (lf 88520216444942) (lf 12215189671) (lf 12215189671)) (node (lf 131405666967755) (lf 130849266089992) (lf 131405666967755) (lf 131405666967755)) (node (lf 69827377979451) (lf 9224281845351552991252) (lf 69827377979451) (lf 69827377979451)) (node (lf 7822203205952626606120) (lf 1126010965705261130) (lf 7822203205952626606120) (lf 7822203205952626606120)))) (node (node (node (lf 13624500363) (lf 9298276001523035996206) (lf 13624500363) (lf 13624500363)) (node (lf 3892756531) (lf 945847189870624806) (lf 3892756531) (lf 3892756531)) (node (lf 5973401685) (lf 891789696731332620) (lf 5973401685) (lf 5973401685)) (node (lf 3457359) (lf 6979731492) (lf 3457359) (lf 3457359))) (node (node (lf 46182978224149) (lf 9298276015816687157320) (lf 46182978224149) (lf 46182978224149)) (node (lf 4094074909) (lf 141300801011786) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 747675608032788494) (lf 8523604059) (lf 8523604059)) (node (lf 9372026932528314974224) (lf 7748542329347709157414) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 85837127663781805736280084) (lf 137449758998536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117661570236615) (lf 84664811470856) (lf 117661570236615) (lf 117661570236615)) (node (lf 69276682272814) (lf 945837291111481364) (lf 69276682272814) (lf 69276682272814)) (node (lf 8855274910680699322396) (lf 945866977925742642) (lf 8855274910680699322396) (lf 8855274910680699322396))) (node (node (lf 3892674603) (lf 891801246838079508) (lf 3892674603) (lf 3892674603)) (node (lf 8781650092016033906830) (lf 108859436351496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 114852675792889672658288700) (lf 84670180261914) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9297996775047603634216))) (node (node (node (lf 112710479093893) (lf 9150539922645040398388) (lf 112710479093893) (lf 112710479093893)) (node (lf 65425170161715) (lf 1157536166317735978) (lf 65425170161715) (lf 65425170161715)) (node (lf 16711884953) (lf 7748542315054057996300) (lf 16711884953) (lf 16711884953)) (node (lf 3506545) (lf 1071965570347876388) (lf 3506545) (lf 3506545))) (node (node (lf 7822230220957683957892) (lf 9372062995410194464846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341791) (lf 141304022384744) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 78069889384462) (lf 778329) (lf 778329)) (node (lf 7822230218754297856024) (lf 945849385739501610) (lf 7822230218754297856024) (lf 7822230218754297856024))) (node (node (lf 1302559) (lf 1157540562351046668) (lf 1302559) (lf 1302559)) (node (lf 50033081294923) (lf 111055640756232) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867093) (lf 7453250299084138692628) (lf 68727597867093) (lf 68727597867093)) (node (lf 8043537107742221467678) (lf 1071965570347876420) (lf 8043537107742221467678) (lf 8043537107742221467678))) (node (node (lf 103915460059277) (lf 747686059164614682) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399313) (lf 1126035154961088520) (lf 14027399313) (lf 14027399313)) (node (lf 9445881521099197104318) (lf 765696606833295386) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 9371909852132142661672))) (node (node (node (lf 113810124955787) (lf 9372062982216054931510) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622761) (lf 115459526115378) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 666610813532012558) (lf 122610245001371) (lf 122610245001371)) (node (lf 7379382255796850196496) (lf 1126030756914511908) (lf 7379382255796850196496) (lf 7379382255796850196496))) (node (node (lf 10330573028833030774804) (lf 9372081032898448162936) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 516145) (lf 76972793364488) (lf 516145) (lf 516145)) (node (lf 1810593) (lf 7453376396575170412558) (lf 1810593) (lf 1810593)) (node (lf 6641539521041959993372) (lf 8781541985277836836906) (lf 6641539521041959993372) (lf 6641539521041959993372))) (node (node (lf 1319071) (lf 747686058359308302) (lf 1319071) (lf 1319071)) (node (lf 14027432139) (lf 1125991174495322120) (lf 14027432139) (lf 14027432139)) (node (lf 140204444672183) (lf 891794094777991188) (lf 140204444672183) (lf 140204444672183)) (node (lf 9150422816960100646942) (lf 909835984165224518) (lf 9150422816960100646942) (lf 9150422816960100646942))) (node (node (lf 105015105904807) (lf 1071945232335880218) (lf 105015105904807) (lf 105015105904807)) (node (lf 64327135158341) (lf 9224038646573628030988) (lf 64327135158341) (lf 64327135158341)) (node (lf 3383707) (lf 891797395594592282) (lf 3383707) (lf 3383707)) (lf 8855364991469339918380))))) (node (node (node (node (node (lf 9799024772) (lf 9150395804158429397038) (lf 9799024772) (lf 9799024772)) (node (lf 131404458746023) (lf 1157562553523453978) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400518164) (lf 7748326142271943819276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3522833) (lf 945840591123136538) (lf 3522833) (lf 3522833))) (node (node (lf 927837191354318991) (lf 8043699252721969889338) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 141303753916466) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 666610817155891214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7822122127965194256400) (lf 7748398214159633039398) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 972878685320454292) (lf 76974471086088) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564861) (lf 666610811518697480) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 9224263827654508593166) (lf 1712289) (lf 1712289)) (node (lf 7600770212876601507868) (lf 909820590197129258) (lf 7600770212876601507868) (lf 7600770212876601507868))) (node (node (lf 2953117733) (lf 141296774037518) (lf 2953117733) (lf 2953117733)) (node (lf 14027432077) (lf 945849385739436040) (lf 14027432077) (lf 14027432077)) (node (lf 136356019486902) (lf 7453376399873705295892) (lf 136356019486902) (lf 136356019486902)) (node (lf 8855364983772758523934) (lf 9224317901636362715206) (lf 8855364983772758523934) (lf 8855364983772758523934)))) (node (node (node (lf 40134926082057) (lf 9298086850338686091310) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 137449758998564) (lf 11879702673) (lf 11879702673)) (node (lf 14564384967) (lf 747674511742386188) (lf 14564384967) (lf 14564384967)) (node (lf 3506477) (lf 93463052107812) (lf 3506477) (lf 3506477))) (node (node (lf 1220755) (lf 9372062984415078187066) (lf 1220755) (lf 1220755)) (node (lf 855787295844155546) (lf 1157536168196784198) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853205) (lf 78069889269774) (lf 14832853205) (lf 14832853205)) (node (lf 9297996761853464100880) (lf 1071947978161815590) (lf 9297996761853464100880) (lf 9297996761853464100880))) (node (node (lf 8043492070650799079562) (lf 141300532297736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 747678904554258440) (lf 46734412161093) (lf 46734412161093)) (node (lf 2072781) (lf 693635711039127572) (lf 2072781) (lf 2072781)) (node (lf 8043564128240474112028) (lf 130849266237490) (lf 8043564128240474112028) (lf 8043564128240474112028))) (node (node (lf 57727112241161) (lf 725164212334313492) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 111055641018376) (lf 113813078204559) (lf 113813078204559)) (node (lf 69277487677498) (lf 1071938082960162836) (lf 69277487677498) (lf 69277487677498)) (lf 7379508369780556333096))) (node (node (node (lf 42334217805837) (lf 7822257255745224917044) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 141298385190950) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973286937) (lf 76973598982156) (lf 5973286937) (lf 5973286937)) (node (lf 3424599) (lf 108856349327396) (lf 3424599) (lf 3424599))) (node (node (lf 86321931657349) (lf 9372062994310682837068) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685107381) (lf 141301337882706) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 8781397854696597929998) (lf 8523603999) (lf 8523603999)) (node (lf 7379400274593406222360) (lf 8781596026274342125606) (lf 7379400274593406222360) (lf 7379400274593406222360))) (node (node (lf 121506572230805) (lf 141296639705100) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 891797393312530440) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654084813006) (lf 747678905359712276) (lf 139654084813006) (lf 139654084813006)) (node (lf 8043681221830785957916) (lf 115455700910130) (lf 8043681221830785957916) (lf 8043681221830785957916))) (node (node (lf 837765199746654346) (lf 945844442366623764) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436448785) (lf 1107996566926999560) (lf 5436448785) (lf 5436448785)) (node (lf 2089087) (lf 7305658335394219212826) (lf 2089087) (lf 2089087)) (lf 9298059825442386935848))) (node (node (node (lf 7527046286980976582794) (lf 9372080995515052818484) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577388711) (lf 93469293838378) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694811) (lf 945832894541742092) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375485) (lf 111057654333476) (lf 3375485) (lf 3375485))) (node (node (lf 12282224793) (lf 9371927891819419615318) (lf 12282224793) (lf 12282224793)) (node (lf 8523341855) (lf 141304022384756) (lf 8523341855) (lf 8523341855)) (node (lf 1056857) (lf 1071934784022134798) (lf 1056857) (lf 1056857)) (node (lf 7822320290746845429784) (lf 891806189405896746) (lf 7822320290746845429784) (lf 7822320290746845429784))) (node (node (lf 10551960982613844549658) (lf 76974471938060) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 120410282221707) (lf 137447141048328) (lf 120410282221707) (lf 120410282221707)) (node (lf 68177774944308) (lf 9076563777573532024852) (lf 68177774944308) (lf 68177774944308)) (node (lf 8043564129339985739806) (lf 1071967769371164740) (lf 8043564129339985739806) (lf 8043564129339985739806))) (node (node (lf 846773498580123788) (lf 88521021210650) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5772050515) (lf 639588116256112652) (lf 5772050515) (lf 5772050515)) (node (lf 1056889) (lf 84670180376602) (lf 1056889) (lf 1056889)) (lf 9298239969427482083368)))) (node (node (node (node (lf 319497) (lf 8043618181331607306286) (lf 319497) (lf 319497)) (node (lf 8781442908838841073806) (lf 10805084196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 990910679573217428) (lf 76970377641996) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3522841) (lf 1107970178648277018) (lf 3522841) (lf 3522841))) (node (node (lf 26939175854093) (lf 8043735281518988918842) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638576115755) (lf 141300532297796) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224362949183415074970) (lf 6125012664882062114830) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7822131135164449013776) (lf 91264028917798) (lf 7822131135164449013776) (lf 7822131135164449013776))) (node (node (lf 50031738724379) (lf 88520618311688) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 765690004797243400) (lf 2105535) (lf 2105535)) (node (lf 62129453998121) (lf 945833994053369870) (lf 62129453998121) (lf 62129453998121)) (node (lf 9150296715071022415900) (lf 9224281857446180896810) (lf 9150296715071022415900) (lf 9150296715071022415900))) (node (node (lf 30239724216359) (lf 1157533965415399438) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435743043599) (lf 1107978974740693000) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445950812216) (lf 891794097865015316) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 9150566932148176764958) (lf 9224444002425929318470) (lf 9150566932148176764958) (lf 9150566932148176764958)))) (node (node (node (lf 11476770955) (lf 9298113871936450363438) (lf 11476770955) (lf 11476770955)) (node (lf 11879653521) (lf 91270270042150) (lf 11879653521) (lf 11879653521)) (node (lf 135804116164807) (lf 7305676342096147333132) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440961) (lf 1071950177184858148) (lf 3440961) (lf 3440961))) (node (node (lf 1728659) (lf 9371873840927309676616) (lf 1728659) (lf 1728659)) (node (lf 1126003273486385306) (lf 141300532576326) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832804045) (lf 78072305188878) (lf 14832804045) (lf 14832804045)) (node (lf 8043681215233716191248) (lf 7453376409769309945894) (lf 8043681215233716191248) (lf 8043681215233716191248))) (node (node (lf 8043618172539877081226) (lf 10805379080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5637767237) (lf 891794094777597960) (lf 5637767237) (lf 5637767237)) (node (lf 138554572898476) (lf 9224065672569438814228) (lf 138554572898476) (lf 138554572898476)) (node (lf 9371756723147742019612) (lf 909835981346619442) (lf 9371756723147742019612) (lf 9371756723147742019612))) (node (node (lf 101166882300070) (lf 765700457271476244) (lf 101166882300070) (lf 101166882300070)) (node (lf 122609439662223) (lf 7785185288) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654890217690) (lf 747682203089272858) (lf 139654890217690) (lf 139654890217690)) (lf 7379517376979811090472))) (node (node (node (lf 95118293049483) (lf 9150485879449511854132) (lf 95118293049483) (lf 95118293049483)) (node (lf 12617973941) (lf 141298653085738) (lf 12617973941) (lf 12617973941)) (node (lf 16711885015) (lf 76972793823244) (lf 16711885015) (lf 16711885015)) (node (lf 3440993) (lf 130849266237476) (lf 3440993) (lf 3440993))) (node (node (lf 117110136316053) (lf 9150548944137946316878) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 141301337981010) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 765690005334343694) (lf 14967070879) (lf 14967070879)) (node (lf 7379409281792660979736) (lf 91267250585638) (lf 7379409281792660979736) (lf 7379409281792660979736))) (node (node (lf 121506572181645) (lf 88520081686540) (lf 121506572181645) (lf 121506572181645)) (node (lf 118761216090310) (lf 1107970178647539720) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129856913489) (lf 747678908983590932) (lf 62129856913489) (lf 62129856913489)) (node (lf 8855419025868775440412) (lf 1126015363751493682) (lf 8855419025868775440412) (lf 8855419025868775440412))) (node (node (lf 102266259726474) (lf 81371645354004) (lf 102266259726474) (lf 102266259726474)) (node (lf 14027448525) (lf 115456506216456) (lf 14027448525) (lf 14027448525)) (node (lf 115457138711704186634616894) (lf 747682208323780634) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9298077839840896450600))) (node (node (node (lf 2080514063) (lf 9150485880549023481910) (lf 2080514063) (lf 2080514063)) (node (lf 8120639541) (lf 1157562554597195818) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 76973599424524) (lf 138003542139091) (lf 138003542139091)) (node (lf 3473789) (lf 1126010965704917028) (lf 3473789) (lf 3473789))) (node (node (lf 14429905043) (lf 9298239996915272777818) (lf 14429905043) (lf 14429905043)) (node (lf 12819292335) (lf 76968229961736) (lf 12819292335) (lf 12819292335)) (node (lf 1827033) (lf 891790796243107854) (lf 1827033) (lf 1827033)) (node (lf 9371846792941266337816) (lf 1071950177185071146) (lf 9371846792941266337816) (lf 9371846792941266337816))) (node (node (lf 122606218076303) (lf 1157562552583929868) (lf 122606218076303) (lf 122606218076303)) (node (lf 119860459298954) (lf 891803990382395400) (lf 119860459298954) (lf 119860459298954)) (node (lf 69827109511255) (lf 909808493555761172) (lf 69827109511255) (lf 69827109511255)) (node (lf 6863008537417445982238) (lf 1071972167417741380) (lf 6863008537417445982238) (lf 6863008537417445982238))) (node (node (lf 61026049810447) (lf 891801247240732698) (lf 61026049810447) (lf 61026049810447)) (node (lf 981902380739747986) (lf 639588120685297676) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2105593) (lf 84669375217690) (lf 2105593) (lf 2105593)) (lf 9372080988917983051816)))) (node (node (node (node (lf 581671) (lf 8855337970971087274030) (lf 581671) (lf 581671)) (node (lf 3288719405) (lf 141300800765988) (lf 3288719405) (lf 3288719405)) (node (lf 120960776315028) (lf 76973598867468) (lf 120960776315028) (lf 120960776315028)) (node (lf 3473693) (lf 891803990382395428) (lf 3473693) (lf 3473693))) (node (node (lf 82209907429036952849072140) (lf 8855419042361449857082) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949035) (lf 10805379140) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869901) (lf 7748326143371455447054) (lf 6241869901) (lf 6241869901)) (node (lf 7527028265980833103888) (lf 91266444836902) (lf 7527028265980833103888) (lf 7527028265980833103888))) (node (node (lf 120407194837147) (lf 10804822024) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 909805195020582920) (lf 2105533) (lf 2105533)) (node (lf 61579698176040) (lf 78073111052302) (lf 61579698176040) (lf 61579698176040)) (node (lf 6862945485923151052828) (lf 9224317886243199926314) (lf 6862945485923151052828) (lf 6862945485923151052828))) (node (node (lf 29689901285415) (lf 88520216346638) (lf 29689901285415) (lf 29689901285415)) (node (lf 100948774286038799349235726) (lf 111055640870920) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140754200232120) (lf 8781559987581718446100) (lf 140754200232120) (lf 140754200232120)) (node (lf 9372062969021915398174) (lf 9224317903835385970762) (lf 9372062969021915398174) (lf 9372062969021915398174)))) (node (node (node (lf 13624270987) (lf 9371909855430677545006) (lf 13624270987) (lf 13624270987)) (node (lf 31889461510195) (lf 1157536166049300518) (lf 31889461510195) (lf 31889461510195)) (node (lf 16577716439) (lf 9076563773175485513740) (lf 16577716439) (lf 16577716439)) (node (lf 3547567) (lf 108856349179940) (lf 3547567) (lf 3547567))) (node (node (lf 46731190542357) (lf 9150566955237920948296) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 1157560357452955718) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 1125977980355772430) (lf 16980353181) (lf 16980353181)) (node (lf 9371873810140984098832) (lf 891803993469665318) (lf 9371873810140984098832) (lf 9371873810140984098832))) (node (node (lf 51129237069845) (lf 10805477384) (lf 51129237069845) (lf 51129237069845)) (node (lf 5839118407) (lf 81371645247496) (lf 5839118407) (lf 5839118407)) (node (lf 62129856700463) (lf 81368424153108) (lf 62129856700463) (lf 62129856700463)) (node (lf 7600896313666168111132) (lf 108859436351538) (lf 7600896313666168111132) (lf 7600896313666168111132))) (node (node (lf 1400875) (lf 81368424128532) (lf 1400875) (lf 1400875)) (node (lf 8781587041621250719886) (lf 945864778902454280) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139654822838458) (lf 891797393312612378) (lf 139654822838458) (lf 139654822838458)) (lf 8043618178033072422952))) (node (node (node (lf 95117487743109) (lf 7822347327737772490804) (lf 95117487743109) (lf 95117487743109)) (node (lf 103366442524820) (lf 891806195512819754) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564368537) (lf 891789699818504204) (lf 14564368537) (lf 14564368537)) (node (lf 3539297) (lf 909835981346619428) (lf 3539297) (lf 3539297))) (node (node (lf 7822122132367603810436) (lf 9371927887421373104206) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9298010295745849426076) (lf 10805477480) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17114587343) (lf 7748398200965493506062) (lf 17114587343) (lf 17114587343)) (node (lf 7379481339386699038744) (lf 93463052173354) (lf 7379481339386699038744) (lf 7379481339386699038744))) (node (node (lf 8117414157133615939732) (lf 1157533965281181708) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118761216090310) (lf 3355738120) (lf 118761216090310) (lf 118761216090310)) (node (lf 16175194321) (lf 765693303869227028) (lf 16175194321) (lf 16175194321)) (node (lf 9372026939125384740892) (lf 1126030756914511922) (lf 9372026939125384740892) (lf 9372026939125384740892))) (node (node (lf 24741897609229) (lf 1157562553120800788) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432137) (lf 1108016358136594440) (lf 14027432137) (lf 14027432137)) (node (lf 140204578824383) (lf 7305676349792728727578) (lf 140204578824383) (lf 140204578824383)) (lf 8855392010868080934952))) (node (node (node (lf 43433863667727) (lf 9298140897932261146678) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 141300532297778) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 1125976880844800012) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 1126015363751493668) (lf 3383707) (lf 3383707))) (node (node (lf 117659959230610) (lf 9298276037806919712880) (lf 117659959230610) (lf 117659959230610)) (node (lf 17114325167) (lf 76970377445384) (lf 17114325167) (lf 17114325167)) (node (lf 1810649) (lf 1071934784022282254) (lf 1810649) (lf 1810649)) (node (lf 6198817663272125448220) (lf 7453376411968333201450) (lf 6198817663272125448220) (lf 6198817663272125448220))) (node (node (lf 270365) (lf 1157509776159227918) (lf 270365) (lf 270365)) (node (lf 51132458688581) (lf 1071947978161569800) (lf 51132458688581) (lf 51132458688581)) (node (lf 69277286588502) (lf 81371645493268) (lf 69277286588502) (lf 69277286588502)) (node (lf 7822257243650597011486) (lf 1126030756914511940) (lf 7822257243650597011486) (lf 7822257243650597011486))) (node (node (lf 97318524477583) (lf 945844442769276954) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 666609714020384780) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 1125984577425801242) (lf 3482023) (lf 3482023)) (lf 8043618180232095678508)))) (node (node (node (node (lf 4899151881) (lf 7896134300734210031662) (lf 4899151881) (lf 4899151881)) (node (lf 7583703081) (lf 141303216980004) (lf 7583703081) (lf 7583703081)) (node (lf 12618104422856315822162) (lf 7305658327697637818380) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3408159) (lf 1071947978161569828) (lf 3408159) (lf 3408159))) (node (node (lf 936836693155233932) (lf 9150666026733141884986) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001394393259) (lf 10805477444) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820701) (lf 9224065669270903930894) (lf 6241820701) (lf 6241820701)) (node (lf 7822230214356251344912) (lf 891803990382641190) (lf 7822230214356251344912) (lf 7822230214356251344912))) (node (node (lf 120409073885339) (lf 10804936712) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450145) (lf 78073110315016) (lf 1450145) (lf 1450145)) (node (lf 1974445) (lf 693635708891643924) (lf 1974445) (lf 1974445)) (node (lf 7379472334386467536924) (lf 108856349327410) (lf 7379472334386467536924) (lf 7379472334386467536924))) (node (node (lf 12215238823) (lf 141296774578190) (lf 12215238823) (lf 12215238823)) (node (lf 114912858300559) (lf 7785037832) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727731871803) (lf 8781596016378737475604) (lf 68727731871803) (lf 68727731871803)) (node (lf 7895990182247599030312) (lf 1071972167417921618) (lf 7895990182247599030312) (lf 7895990182247599030312)))) (node (node (node (lf 1155085) (lf 9372062977818008420398) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1157540564095877158) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 909804095509250060) (lf 5973401673) (lf 5973401673)) (node (lf 3375445) (lf 130849266090020) (lf 3375445) (lf 3375445))) (node (node (lf 46182978256917) (lf 9372062992111659581512) (lf 46182978256917) (lf 46182978256917)) (node (lf 8389107765) (lf 1157555959674814538) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 7305658328797149446158) (lf 6376087583) (lf 6376087583)) (node (lf 9372062961325334003728) (lf 909818391173873702) (lf 9372062961325334003728) (lf 9372062961325334003728))) (node (node (lf 85837127663781805736280076) (lf 725157614727577612) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13826064583) (lf 747682203089190920) (lf 13826064583) (lf 13826064583)) (node (lf 140203907735759) (lf 81370840072212) (lf 140203907735759) (lf 140203907735759)) (node (lf 9150422815860589019164) (lf 1071967769371164722) (lf 9150422815860589019164) (lf 9150422815860589019164))) (node (node (lf 3892690987) (lf 891794098737430548) (lf 3892690987) (lf 3892690987)) (node (lf 1712209) (lf 1126008766681628680) (lf 1712209) (lf 1712209)) (node (lf 14020102025499227422780) (lf 1125984577425539098) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9371783751342576058408))) (node (node (node (lf 112711552966797) (lf 9298113875234985246772) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 945849391041364010) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 8781559983183671934988) (lf 1794139) (lf 1794139)) (node (lf 3539313) (lf 108859436351524) (lf 3539313) (lf 3539313))) (node (node (lf 7822230220957885309060) (lf 9372081009808703979598) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523341883) (lf 141303217029230) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 891790796242960398) (lf 778321) (lf 778321)) (node (lf 7379517368183718068248) (lf 93465468092458) (lf 7379517368183718068248) (lf 7379517368183718068248))) (node (node (lf 34636696870927) (lf 141296640262156) (lf 34636696870927) (lf 34636696870927)) (node (lf 5235114059) (lf 115454224138248) (lf 5235114059) (lf 5235114059)) (node (lf 68727597867061) (lf 7748398204264028389396) (lf 68727597867061) (lf 68727597867061)) (node (lf 9150341752166807830558) (lf 108859436351556) (lf 9150341752166807830558) (lf 9150341752166807830558))) (node (node (lf 12684992683) (lf 747682209196195866) (lf 12684992683) (lf 12684992683)) (node (lf 16174948497) (lf 5682236762817187397644) (lf 16174948497) (lf 16174948497)) (node (lf 9445881518900173848766) (lf 84666959151130) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 8855419032465845207080))) (node (node (node (lf 113811198828687) (lf 9372080996614564446262) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 141301337702450) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 666610814739972110) (lf 138003407855819) (lf 138003407855819)) (node (lf 5829873768000938803216) (lf 1126035154961088548) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 10330573028833030774792) (lf 88520082333708) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499769) (lf 1071933684510195720) (lf 499769) (lf 499769)) (node (lf 1777873) (lf 7748524301755060109326) (lf 1777873) (lf 1777873)) (node (lf 6715326497336932417564) (lf 891806192492920874) (lf 6715326497336932417564) (lf 6715326497336932417564))) (node (node (lf 1319069) (lf 747675612126429198) (lf 1319069) (lf 1319069)) (node (lf 114912724082829) (lf 93461844148232) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905775308983) (lf 945837291111743508) (lf 136905775308983) (lf 136905775308983)) (node (lf 9297996769550045495326) (lf 9224281872839343685702) (lf 9297996769550045495326) (lf 9297996769550045495326))) (node (node (lf 96218744414351) (lf 1157555956453589018) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 6125012663782550487052) (lf 46734814781461) (lf 46734814781461)) (node (lf 3375377) (lf 891797396399898650) (lf 3375377) (lf 3375377)) (lf 9371873825534146887724))))))
set_option maxRecDepth 524288 in
private def p26421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f425f8599091a23c27f1c5eb0be20c5c1878fdf82160a9c45149238bd617c42f688fb0bde23e418e83170abe094443140c18a020c8c18e8009020d014627d8323062e03040568156809f17b42f88051009e14ba306c6550c19245601b800692032abc55e838d15a922a613385848f2f0b140a0475981560fc2397c55f20291bd68138922809b01342ae85010a0a0d442f885eb06420c7449c8aa1156a0d2445d903d0a1a2b62029c5f10bd6014c285902a80a717c42f590291175013602680528d7f19dc325460389d6032630586630c9d014e2f585ef0dea1414280832306420d4445f8053014a1afc012872e80a722a4004805300a23f42029c3f72071013606485ef0bd622a424e80b30a0a13ec19189010eb20b1481d856310ca030c06580071fbe1e5c48a838900a601347f1802b1fe117de2fb86029fbf17ac2f785f111f21784282850109f613cc1a888bf08860f2448a8389007e00ac7ef83b5098a237248ac5ef0bd614042828351117e00ec81f89ed13e20d2448a503f821217bc2f5832306ce00dc47a8ff1021a1e5a81dc5ef0bd614142808aa1156a0d4449c8349117d240628284fb06460c5c06080c7000e01441c4803b02b103262f785eb02ee05e43ac86f5019224042b188648cef19dc30e5039814e035a454d03b115217ac282850106420c741a790390aba2a8456c83270a1a40f60da87c8a0731414280834f0bde17ac81c88bf12472a3c54c834b124540ee45485f10bde17ac282850111f21574550832706a222ea81cc5ef0bd614142808327069e22fa81bc1010c26050281ac299047940c62f785eb206140ce0168ff0a06310e42c1502f87ce0cd419650278e5e0d34813502d814a1af2815c5110fd140a628687c8a04f0d2455750258be217bc2f588f90de61fa445d8511004e24c2811c317061e066405682ab039d3f2e2af8fca8c0f17ec303502186420c740da48c9805a21f2463c50506460c8405248c58b620a9403e48c384be2102454c5ed0be217ac2f788c711922314282850109f640842ae88c3081a408c2c6850b11520d3c7d983291545408e1978a98a04317c42f585ef118e231456c8aa10a160caa309c6130cd6182232cc5f70cb1249e2f785eb0b091cbe4938923068e24c205cc0b9016e1cba80fc02f000d40760598416a03702ac43fc009000d21f6056800690e300c400348418bd617bc43e85ed10fe0c7418b887110822b6280cc4691575405e11083cd0aa9405615f85c0935719ac334487b802e26aa438c5eb0be221ec2f7887d0a163ffc438460f8bf6183a809cae714d20a5c542500f9446403c4e948418abe093c420501189f60c8c18b815b01520562807c2451509403630c85f90ce21702805c0b1000d402618b830f00fa0aaa803c033025d4016154812ea00705b4093500186f20d827ffc5050a020d627fec5ed0bd616bc241807c9ff710c41a14ff981623fde01980069feb092c0c5472383a206ea38ec71d05720ad4391471d8e3a0b0c3a04ff387ae0d427efcfdf02813fc618784f302e1047608e8119000d3fbe168817f018a046c0ab4fe982fe12b47f44fed82fe0b2c17483249fd700b40034fe989961422095c453082104a609580050251254e4a9895506493f9e25783889fcb18b41824fe3805a01827f0c5fb0cad3f7e27586130cd61932329c5f90ca613aa33ac6770ce93f7673b84651cdd29365088a0f0649251e14c8ed6928b251c4a28324944f289c5148324935b0b3c12749ab935626b41924a2b949e29341924a0d945628b419249b1935e26c419249838cd6184a46fc3050cb2196c31846458cee191246dc5f10bda17ac46f853511b51ee60f681f113051ed62f885ef0f761ed428587b8916717bc28084fb082e100c459487987160d8a03ec07d0be217bc2f685eb062e0c3c43c85af0b623ec42a4858308be0a9c20c820307d6004c4ca487980fa06342f885ed0bd60c7418b830f04d2151c2a485af0b620a9c10184f3061e0c8c0b8807d09f6283443c8488941b1414279847f015e0ed421880fa90f30e947e347db8be217bc287851110f11f662f885eb0a8d01f62f685eb00fa16ba3e6c247031501f603e87cd14fe29cc0c685ef0bda140427d8321063a0c5c2068a8507fa28341278a81035e06943d587db0abe1f627edc373065d3f661fe83e89faf10641f54fd5883a0faa7e9c55f04753f4605380068f9b01f422f85ef0bda17ac2d88287047a096412f858515a21f341f44fcf8832160a7e6c2471f6f06940c447cd95ca0ff4551407d88be06342f685eb063a0c3c23f85b1050e3edc7d882690f9a01f47e68017154d3f361b18fc512a32b841c68ab68f9b117c53d818d0be217b4190831d062e2a141278a0d150206bc0d287cd03c21f3e7de852e8f9b29cc53d85ef0bda141427d838912a20de43e787cd0abe1ea27e5c0b913a53f2609980be9f8f004c00b898e9f8b097c11e4fc3848e08ea7e0c24904753efe01580849f7b0dcc1b04fbb8aea20fa7dcc57311b93ede18b830f054d3ed650881a515311f962f885ef0bd61fb43f285350f453ece2f785eb085e160a03ec5050a0213cc191831d015e10c41f8834301ee03ec1dc807d000e03340834fb18bde17ac7d7c4330b053eb601580069f5717c42f582010a913ea60f681be9f4f0e341b14fa586420c747d1c199035d) (q (ReplayFast.packedGroup 6 0x27fc14d8ae28d7b17c42f587890f0e14d43b2466988d20d82332c815115e14d44554661804a086c02080e287bf0344169862e86ab202c7dd883484670f7c11980a286a70d4c27f83548cbb0f5c25485088c5f05fc0ad40df858a16fa06cc0df00060362316c175078201dc27586bf02d518ae0bd80430946050230ec177058201040a04619848e092c6b640c984e6112427580c901f9182e1ac833e8c1307fc0e7460583ce17f61c4852e8be7002446445e18012407a2c8c5ed0bd617bc47e804f0b22143481087ee8b232b6450e85ed0bd60c7418b824f1502091c433458f933e26642c689a28aab02dc24f85f48883197415fc6550c0909c611083cd012d09be016900a84db00c47e8421782ee0b1410b425d83fe022210bc4a5201a1e5a0e2c43101e90596338811d8caa186205cc0b90eaa1d0c0888712817302e43c0810d113903a61d3837081a7034c07482990536293a074ca6f052a2a2a073c111140d034e4f28a07052e27a2067c50d04e2032e46f85548187013c2f785eb114e14343df40b9821e042c3c94051853606f2027c04f0bd617c402889691ffe02e445d4051862e013c27d83230bd617c4028875702b617b447d85ef11f215742af80d2817317ac2f8850506420c8c02780a50d7a13ec18b80510eae0564808815b1272009404686f3133e031c7fb409587da103a028c5ed0bd617c447d84a500a217cc2f085ef11f219a439785fb10c5024e01e8006812300d4003408f806621f2028c5eb0be205dc2f788f90c120144431808f0de6112413980fd01661992047c04f0bd617c42828323064240b42f585ef0be223e405c88eb0882193430f85ed11f612940bb804f0bc2023c17d826d1082039c3ca84c309d605ac04a80911211023e33085eb0be2014443185ef11f202e4475844101261934316861f0bda23ec16284a502ee013c2f08317061e0c1404780c3019e032c2c785731082039c3ca800709860b9416e84eb1076228c0e282a7021204740b280951211024e2f885eb012502e62f585f10c5a17b447d82c502ee013c2f788f90bc21414191832101d203ac3ca884104da0b8418280a50d7a024e10e90210fd1023e2808323063a041a028c62d0c3e18242f685eb0be223ec1628177009e17bc47c85e10a0a0c8c190826f00a21bcc05c84dd088223ac07480eb0f2a2104170830502d601b405086bd012617c42f582fd011e05ac0748794812717ac2f885ef11f202e422088eb09ba182402886f304de18b430f85ed11f60b140bb804f0bc203a4075879510820b84182816b0126242208ec64d0c3e17b42f585f111f612940bb804f0bde23e42f0850506460c842b9884101ce1e5426184eb02ca01b404880a10d7902e62f585ef0be223e413785ed11f6157c2f086610b2217ac2f785f111f20c8418e8fff036a014a028c26f02ee112405a80fc809f17b42f585f111f617bc47c803f00a21bcc0bc844904e6085c431862b04ba17ac2f880b90f2a0144379817909f60c8c18b804f02ae0424016811d057e001c451866702360b742fe88f10c3a12fc0b3404f84ba013c7e842bf8bda17ac2f888fb0bde23e410b88630abe0afc12e85e1005a047400388a3023623c424c859f0b7917e60bc84a5016a1e5a161c0ef0685085e10b8fff058517d60bc90368587014481242178bd617c405c87950bf217bc47c80510de609cc22481790bda23ec2f0831d0cca02cc4d688010586029c07e80f30c1606642fa883b0c5e0b9410b83048ccb0c7418b824c84c3198c305425d8bd617c402886f3001217b42f585f111f617bc47c850109f60c7418b8260817319942f885eb0bda23ec2f788f9063a0c5c05c80ed000e002412688630abe403a05cc5eb0bde161442086650bd617bc2f888f900a21bcc139844902f200fc2f688fb09f60c8c18e83170172001c004824d10c609740ab862b8eae129405a87970c2603f212ec5ed0bd617c447d83170cca02e40038009063a093443182bf0c5617bc47c80510de609cc22481790bc21414191832102da028c35e88e301fa26d44b989110c16097404985f50c5e0c12471c5f10bd6199405c8007062e002418e824d10c6014437985ed016a1d5c02d805d0a5d1996191802b206518ae54385f10bd60c7418b8009049a28944ea824510c502e62f585f100a21bcc2f685eb0be223ec2f788f90a0213ec191831d062e029c05780ad04a210440ab886311c602e42af89d28bf70c7418b824e8bf30144190831d035a3ffc8124261882e095c4718fcb10c503962f885eb0a91038e0bc81010136038630586630c01034e47180d310c5014601f8051018217c42f585ed11f617840038923009e02cc3ab8177094a0b143cb86190bf219c42e080cf8bda17ac2f888fb0bde23e42ae855f11c6033c43140518be217ac2f688fb0bde23e42f080e100a2039407180ad0f2a1d5c47588410b1211042b9826d05c2280c543810b1fa6228c2c790090cca09842fd862a9247030401f85f10bd60c8c18b830f000e00bc015802d0062013c7f887570f2a248c7f1884101d623ac2618fdf2029409e0f78a42a02b17b42f585f111f60b1425281770bc20c5c187813f0c2218642fe85f90c3a19c40b385bd05ba166415688a29fc717b42f585f111f60b1425281770bc213ec27982e11fc604fc30886190bfa17e430e867102ce) (ReplayFast.packedGroup 6 0xd40ff88b7113e03b419147f3915a1adc28287b109e60ecc3ee8599062e0c3c15588bb0fab1fcc3ea886d802a26623eac7d5105317bc2f585050a02013c46e850b06ae22ba400c1e103991fce1c7838d13211f762f785eb1482292451b85c9071a23742c68a468d6f03042cc88ad0f6214142798317061e290c35b803d0fa71d9415581cf039a07fc1dd852b06d91d9601e87b10a0a13cc190831d11220eec379c1ff0d7f06d40cd46b78f622a0c57085990bde17ac27d84f3062e0c3c55f86b7091a0aac4ff86f3053222743e988988d6f1ec428284f3076622ec46143238646141419081ff010a071c00380570149030643687b10a0a13cc35f803d0eca1f743f980c1039e07fc1dd88731076172420e8053132a06641ca8574818321b43b287dd0fe61afc01e850109e610ec2cc87b10a0a0c5c18782ab018202b41dd8371112621cc09080fb107617ac2e4841d00a626540cc83950d6e20a23eec86d0eca1afc01e850109e610ec3d885050fba073c0ff83bb0faa1fb62f585050a02234c1ca8999069e1fb23eec03d0a0213cc21d85990f62141418b830f050e0aac06083bb06e2117c2d387d58b9220ea060c1ff116e066c811816d0182001a3b2c50109e610ec4568321063a290452488010b9206bc3ee46bf90da1404279843b0b3222b43d885ef0bd6141427d8321063a0c5c18783b3090e21bc3b287f30d7e0aac45d883b0b9210740278abb071a237428681b50fa920ee00a89a28ecb14143d884f30766166418b830f10761d941c7838d0556264445dc03903fe1e1a437c4fb09e6166424385010876200451b838d107521b628084f30876166445687b114862b2443788bb007a21b40e781ff118700544cd486d807a1ec428284f3062e0c3c15583eb015a117c0038371077607fc43648bb95922afc45cc46307d522de0ff819e915b17b42f588ad002e231455c487590ea01f2456c5ef0bd6005c45685850b06096420c8a771f622aac45ac23d0e5e0faa456caaf0f622ac40c685050a020c8418e8ab7115717240d7834f00a5229e15287db8bda17ac2d846bf89f613cc2cc84870a0a1ec41d986bd071e0e3453d8991006a1f6c27d84f30b32121c2f5886713ea218c14c853311391af635e872f0bda17ac35f48a39506097c570489f806a02220adc16d024a03d40ad800690fb05b48034877802a260243ac5ed0bd60a9443e85b290833ec45188a3f13c217bc2f684fb09e60c5c18782ab1496122c14c84671132226c7e98a468f633eac2f585f10a92080c3d8801310ed1e2652c8a63068e294a35bc78900e21ada2bac5ef0bd615d47dc88408aeb15bc2ba8874912b17bc2f688bd0b3622da449c3230a0a0c8405147c18be21f0444985110a1a22aa449c5f10bde236428788ac912312041b8482588fe16ba411c5f10bde1e6c412850d104520a62f785eb105215bc412488d80262902445c5ef0bd614e40f88a411492292c2e4804f11ba14343ea48839482292451f8a371496118c2e487e290fb121403e47e78fce234a437c86f15c121ce2828501069d1e8e2f787a28f8317c42f787c08ae315c4574480190fa29223f9caaf15b61074563438f90e60e3c55847a38fe620043d1850b0f3107ae44181eb03e22992441d027145921f651a841d147d21de00a8a3490e70e4c1ca8aa690df2ac420e8ac8871f0e3c55f486d82da030607a80c10101219e433901913f1219e233846313e91f8e2f785eb009e23d428687e28fe31fc44d247438e861cbc433486b8b92119c44e48678bda21043a1859d10ed218e2f885ed009e23bc2ce8896831f014c0c787ae8ccb17c42f58664907717b42f588d111a6166c46547658bda17ac3b2872f112a166c44948378b92169a41ac46906c51d962f685eb0eca2242419c12510430a1c11e481fa06a27c2060c0c1118d056e060832309f60c5c0ad481988ce0faa3f9c5f10bde1fca40ac1a5030d203646e8825101714d446c47958be217ac3ca881e9013075c0de47ed8bde17ac02788ed0a1622d23f3c8730ae2233a3efc1e9037d1ed602985f10bde1d542ce87b5113e144444147558be217bc2f68754831f17c42f6818f0a6a1f9c2cd87de80a717bc2f5804f00a61fb428788be8f3f17c42f7879e9003143428788188fe720e43d08511102d1fc6187831d04d2266c4c089a3130e172446147ef815a05b407d47dd8bde17ac02788ed0a1a1f723edc0ad02da04ba0adc0c702b51e7e41a879f0a1a20ca3e9c57104791f4612c823c8f5f17c42f787af0fb621b4286886e8f633f1c4c047af8be217bc3d887b30a161eba3e0c7d10fa6142c3e047ed8bde17ac02987ec8fd3172429e43558bde17ac1aa47bf8be217bc41288230a1620523cac8d30a6a23321aac3550f2a15c42b788088f2b17ac2f78355108215cc41b478782da02223b2c8e50b3a239a3abc5750b4d1d5647b87e70a2222e23a1c5ed108221a42cd886a8e5f16842cf85908d7f1af446b859d11a91af62f685eb111222342cd888a81cf1fcc29987f080ef0c84036830f04220d6c27d84f3062e0ab424680e700ee203444481ef0de501de1ad84fb09e61234191806d1fe20e4c379877900ee203a073c35b09f613cc246832300da3fc42f685eb0d7e07bc1c986bd1052209c410859d01cd1c4e1a3832a8a7314e429b804e8de727fc2348ae28d7f))) (q (ReplayFast.packedGroup 6 0x3f3e4d58fe49f970fdc22f83f29f8f09640ce4fbb801e2eea7dccf351f5f00445ce4b77890602c41fa4b47801e2ef257ec00f15f92ae61678223064925764ae895b064927e64fc89f706492ade2c68518955f003c5ca4aab84be065a553c25f0471159e2c68566951f10ec07a4a8197d6003457c4a7797d2003457b4a5987fa354a527c01116ed28d60798451087528c60088b6c945b003c5cc4a0383a206f24ffc00f176d27d60078b469153119445449f1801e2c724f4c3f713cb117c1f449e1801a2dba4eac3e713a70d1420c8340938309a407949b5802230424d6c015161523d600888f4934710c41f8499588620fd2035c06b0002019a4c7c01116bd261e0088b9892e700445e7493584b215e2491c0171cb124462188340921b003c5b048b3868a22ca484c01116e523f605583f291f7003459248f980222d6247bc149024923d60068ca891df3974476c01116c1052e093817f02961422475c46507d123a60078b5891cf09cc31a48e583de06ea471c01115e1237e1c683388c4b189418248dd801e2d6a46dc00f1625236670b801116a5234e5b5824716f1234612c88cf83420672466c58d0ad1232e0c0817d01e923160b68080854711941b042a185420a8a461c249047122ee1ec80a285470a8c19248b58baa151a459c66b067d22be0d58186915b09640cf48ab8342061a454c6570f130d8c20c8788913f119443c833e912708240cd489187620cfa43ec40107cd21de12c886f833e21b60f481ba908309640df883b83d2067a414c247047120960c381bb034207a40cd481f87fa0f9a316c2e50c59202e1a2833e8f2f0a1c0df478987160d0a335c38b06bd198e2b1823a8cc300b405481430259196e23283628caf11941f545c7844e028a10fc57b07d6171c22f85b6819f087c06741798796198203bc1b700ed03260bc80c88cab02cc4594555888a1552328c04d0f11193e01d889081bf179406f463782ee1e5a09fc177027d04f60bb813c827705dc09d414182ee05022e7c5e30b9d17462f185d0813705ec04d409782f6025a080c179020103f60bc80fc81ff05e407f45bd8bca16f22e0c5e50b8116fe2f285be8aa717a42a946298c6e18a230dc6370c35189632a86248c7b196c31e46398cb618e2323c6630c8d190633186408c9319ac32444eb8cae13aa326c65109d5192e32784ea8c67193427546318c9613aa182c63306090f7e318830482cf05d40b3416982ea05a204cc17b013105ae0ba816a80b7016c1ef427182f609c2400c5e9202d1fce2298ff28fdb0f5c7f347e78a72236a052c1830149027e0c1809e8147060c051415782fe055a050c183014105560bf815482a705fc0a9415982fe05622adc5f10ab5041e0c081068b2f17bc2cb45df8bd6177a2cac5ef0b29164e2f7859282e305f40b845dd8bd617722edc5eb0bb517662f585d88b8b17b42e247dd805e2002119c18304651f4e2568fee8f7f00f41b847b1809a296231ac30509d63f8431a4795860a18dc31a4787801e2d7a3b2c16d01051d5e056887c8d6f0ec41a143bd837606440c343b7847a1d5c1f5430b80661e1a10ac3bd09e20eda107c20f06160852304c87f04ad0e3e13487ee8647004449a404f8fa21612026c04f009a17ac2f68a770b620a1c4568a35047a09643ca404d8f62013c55c804d0bde17ac28284f30d6e0eec4c7832314ee161412c838f007a224440f438f8c122a9a191c04f0d6e263c27985050f620eec5588ab9155e140455b85c9142a0c8c1c7803d06e2117c1a780530342169c0c386f3850e07440e6432390522aba026c8ad009e28d42f785eb1152013402786b7131e13cc28287b107762aac53b8501156e10ec191803d06e2117c1f48ab507fa2a3a191c5ed0bd62a9c1c7832304b208f414385750b65013602786b7131e13cc28287b107762aac2f785eb15720134379803d06e2117c7e783ea8de72a9c1c7815b88c60d8a026c04f15561ec45588ab90d6e263c279850507762adc2e4859102b600f41b8845f151e01341f446b7915a013c51a88b704b229dc410858e809b0ffc02689c082b72ae455585eb09f613cc5538487071e118c46b404f8bde17ac0278faf02b5097601a825c8c130e3c11e872f06c5163e01a860882b7013c45685ef0bda17ac0ad85af0b0a160c22f841904ce0fac51f415b809e17bc2f588a902b622b443b415b809e030402788ad1082292c5188a3f02b610641cac5ef0bd6161412c88b482b702b401a85ef0bd616240ad835784b22082060c267116d013e2f685eb0d6e013c412804f0d6e00f406088ad062e0c3c52587650556073c0ff87d2809f1bcc43687b10fba1bcc461850109e610ec2f885ef009e0e544ca89a3083a1fb4299858f11d1013e3d887dd0de61efc46184f30a0210ec41d85050a020d5c02747dd8f6213cc28283bb0de71bcc3df47d5a042066a3dfc8ad0022246235bc0c1115a1adc3798011002a24323cac321063a06d40ce404f864617c42f787c1009e06643ca87bf0ade202a3e9c01513491bce190831d0de51ade3d885ed0bd6290c51b8a4b071a16bc2bac45f06c50c8e2ba85ef0bd61f9a060c7b10a0a13cc18b830f0b32030435b8323007a1f4c3ea404f8bde17ac02788dd0a1622ba3eac8ad0a0a1404190831d148222ac52443238d6e22b43d8850509e60ecc3ee87f30faa) (q (ReplayFast.packedGroup 6 0xdbc22f80770a7115762f785ed105d14e656381cb03a2061c0d081a5033628fa1c7c3fd07c9063e02b803d03960744072818e80ef0ff419689d307c9015e07285f10bda141427d805701e20e2429781d100ee063e50f8743030d01de02b80f10faa01da078c1e1005e072a03bc0770a72015c1918321063a06bc07285f10bda141428084fb09e60e2429781d101e20ee440687e7031e0e3c0f8807d134a26444c4897712821234234837911810e3e5048a470abe062a0c7c8e12062222c3f840f18a7217bc2f5831d061e00d40e780f10b060e3c2ae8341068a063c03e8a33146e1624520418f862e0c3c15540f1806a14e4190831d035e17b42f5850509f613cc7ff80a501021e7c21c80f10862157424487990b5e1f94441879b031e014c2b887ae8f3f00d41908505014a23123cdcabd13f6227c56340778646015c0728505064201dc01a81cb03a207843cd838b014a02123cdc321063a06bc3cd8abd153207ac4af479b8bde17ac3d18823068a0cec2c1855d0f362b0c51b8ac10b1a06943f2479b8b1220545194589830e0cac0d2837912951576190831d062e0c3c5268a1703d6251203bc321063a06bc28284f307720cfc1a28077142e25ec50e8393104501de03b880d0bda1624411882715322b642ae832c8b1316240d28a37072626022c4cabd0726266203bc5f10bd61e943d085330f35015e07285050a0213ec2798321063a16243ea879f035a0d64206805707721ee43e0881d10622a6202bc5eb0bda01dc2d885af09f613cc3cf848902421814016808100ae048a3cfc7d50bd617b403b85af08be1624190831d062e0c3c7fe8a370b222832091c1231fd501de03b8a2914de162419185f10bde17ac190831d15ba1f3c52581af03da06943d187a10fca1e9429988230676160c3cf856f15d11f3e2c48077154a28a45628a6f0be217b40cd81a115ce20940e881890a5e0dcc1af832f0ac219922c8c5f10bda0d8c1b085390ff9162603b80e50bda17ac55f8a6515c616c42d7828708be280c2f885ed0f9d01de0728591157e01dc1c58a1f0e86061c0e885888e8703943fa8ad48b1317c42f6852f06e60d7a0f5c37906bd01de30280e50b3216445328abf0b12266c03b832303d60d0c27d84f30e863fec2434743805a067c2cc8317061e03c405690048b130c8c0f58343033e254c463802b01e202220f5c59101ca219c0f5899b0b3213ec2798589061612322c4c59101ca2afc0728a650b320c8c18e8317061e0aa42c4901904d21d0a433c0e50b2229940728abf1027204c2f885ed06c21ff63fe81ba90271cbc0df47fd83a21ff202bc505064202942f885ed00ad20464d5863280af015c02c852e900b0fdc19645918b320c8c072831d062e201440889570b2229a2408c80514ba0c8c2f785eb1f66160c5308419117120162cc8317061e0aa44028811203e249a408ca8715860a5c4e48810900b0c5c19180e5063a17244098591849e1414280859108621af61ac83408b2316442cc8317061e0aa42f785eb0a0a140427d84f3081a121c40285390d7a0ee43ab80d310ce2272409c5c90b320c5c18782a90bd62b04809881290232044403501f84b240643e18a7aa0330c8c49385eb0bde160c20c82591f6622e43e18a7e9027204c4e4c539100d203633285f10bde17ac40648078be217b41af836306e61cbc501852e900b201c402882c900f15742b1880691c300e415281ce9163292c574825f15151f5e2f885ef00a614d447087d70a2222c2418cac707fa2b62415c3fd0806272240ec5f10bd620c4415853310392ac621c8342902317c42f588111025290e21c834092233ffc4884a15806e0e9c46380849233091c2c683fd10b920be416882f100b157c40247b986420c7418b830f0f72246450649cd94d207bc4cf495794de172453548118a662042451c2971f89162652182590bde17ac45184390b11254e07880869263004448e491983de07b44c040e78be217ac073483983da06ea40dc1d710491ff61b9852e8cf3196433c46658a7217c42f785eb107214cc41f43238ffa1404282834f01ca13cc19183b30dea19923fec0e515aa039454d8ab1068e0134191860515be0cb420183fd139a2b2400480ab002a3eb44cd46058be217b428284fb06420c5c30247f5834a06840cd8a4281cf1ff407387f4902f0c8418e8317061e2874526834714291ffe190831d062e0c3c4af8957068e254a3fec5390be217ac3fe85350ffd17ee018838506d90c8e2fd80e506451f063d185390f810c8e2808505069e1bd419186658be217ac3328539102e14cc40d47c9809a06ec52986518ca20caa3e3c1d7030d0c8e1918ab08f870a5c11e45fb89e6141407283bb009a14041a785fb2042066c3cc8a09143a287c50581ed0f451e663cc8931034a24623ccc1a3035629022fdc5010a0a0d3c2f885ed0bde17ac1d590210dea17ec3cc87c90f8a1f1c3e187a70a6a157c56f493995b206ac49c41c38be217b42978321061e1f641b681c30421405e03f9010a02b083c10882250339404617a8170a01f0a04083498b88a6112c19e49899312262c284500d890602c41f9500b9d6e40260088b788a2b163428a4ff781123fce041822701493fc60078ba49fdf003c5a24fe7868a0d027f2cdc700222cfa7f1ce911fc300445b54fdf802e27d27e9c00f15d5) (ReplayFast.packedGroup 6 0x28a4574858d0bde0c8418e8317061e2a2c12782470c0a292c45881af04d206943d946058bde17c443085eb10ca039402b850509e63eac0ff8ae3077214cc42c45778bde0c8418e83170aee2b44567858d1432093c53f8247125a06d40d587ac8bfb015c0f485ed0bd619922bbc5350aee17ac2f685b1062e0c3c2d78483054d15de2f585ed0b5e117c7de83948a6b03945488123158a17b42f58317061e14d455d85b10b5e120c1958373072a0a9a29ac0e51522039419683fd15811456072850509f613cc1ca8323071212240f8c2a50fb9030e0f880c30e5e1f8a194c0e50be217b428284fb0bf9048e7ff812283e317c42f785ed03e21cbc2cd88a1114a14343de41f18bda218c0f8850d0fc216743db41f18bde17b4479859d1131063e190830f033a0832091c51501ca015c2f885ef0bda17ac0f8812315222b0c52e858d117a22fc2ce88850382063c297412383e214542f785eb0246294c551858d117e172454d85191f563ed4519412383e214542cc80e50bde17b42f584fb09e60c8418e8317061e0ca453585770b1a22f445f86550b3a22544d88885091a002409143298a2a015c2f885ef0bda17ac18e83170a6a163445e88bf0b3a22140e0852f049e0dcc4278563065114d62f885ed06560dcc1bc852f03c225aa0f8c1f1036e0cfc1c588070a6915de07286048a6b14542cc80e50bde17ac27d84f315222b0c2c688bf0caa22544e1848d0be618120f8c04d03e229a40728ac106ab015c0f4881283e3013407285f10bd607c45618a6b100e0e2c2a3895083e301342cc85ef0bda17ac18b830f0b1a22f445f859d05522212073c6790aa503960f880e500ae07a42f885ed06aa14bc1b983850ca20cac3ff80e7102d0d56072804d00ae0d5449887b086ab074443641f181ca013402b81e90be217b452981f1142203940268a5300ae07a41b9838512aa039e0eb87c881cb039c1aa8a9b0d7e2a94072805703d215dc2e485348aef2a640738a9b0a7a0e2c1a184190a6a16342bb46bf86aa039450885ed0bd616c41438fc314e50d56391803d0d7e03944888723007a1e5c0e8852b06de117c03b83548f2f039c02b84fb0a020394488840d0be217b4297837306ca0c8c1c581e920620c7418b824f0bde1e5c3cd879915aa2b24570891915051e6e2f78ad315ba2ba448c8a8a8f331fa42ae8ad08f2f287c51287e914511d0e20b83f08e47015c0738321061e084401b83a70d7f0cfc1b68345031d15761fe832e86ab28643e68a7e83870e9c2fd40e78be217ac1d2854681cb039402b81c301ce0e9456f838b03d21fa41aa8ae48a2b288c2f885ed0a2a14bc0e88939030d039e550804d156a039c53441f18e4614ba0e1c7d91542015c190830f03e208440e1804d06e615722c4c1d1030d07c6550803706da0dcc0f8855d867e0d1419541f195422ad43898ad881cb2b9c2f885eb03e229a40728adf0a8e0eac1d2899f002a2ad228ac18f154107c60268323072a0d9419f834503e10e5602b85f10bda17ac29781c10b610c8e2f685eb0b5d07c643a8a4700ae07fc55081c3031f0dcc19540e58a622a8402b8321061e06dc10880e5156a039e56c834700ae07a42f885ed0ffa0caa072c037074e0dc41a1845f08fe10642c440578bda17ac072832300ae063c0f88adf14d20d5457280e7074e0e544e6866515cd039e0f8818f14d2015c51180e515be0c8418b85fb03ce039c4b4439587160e9c4e687e886ab3ecc56785eb0bde160c20c85ed07d6117c2d78ae7072a2a120f8c32301ca17bc2f585150a6a0d545708fb30b0607c4564435586aa0c8c28a85350bde17ac56d8fb30b062b1c418853988320f9a1aac3230a2a063c29a85ef0bd60d545358fb30b0607c4530435586aa0c8c28a85350a72062c0c3823f048e06840d2855d033629222aec50109f63ecc2068a7f07fa157419683450fad14e61aa832300ae145429a85f10bda0c8418e8317061e07440eb852f06e60e14197896b07fa3ecc4ae4535a0622a8a28ac355031e015c07285f10bda14545328743030e07440eb852f070a258228ac18f00ae0c8c29c86bf0b1a20341d387b9033e066c12c81a10af214d428a46bf831e015c1918a6303de26641d385fb142914e61aa8057031e0c8418b853914c61afc2fd81e712be039e0eb80e68d7f17b42f5838b0fd22b74332c7970b6114e61aa856d031e015c2f885ef0bda17ac2c68665101a20fc3f4853912ae06ec0e881d70a5e0e144b745398bda17bc41e835500ae17c42f5850109f616bc23f8365081a14bc41681d10ac6062a1aac32300ae063c07285ed0bd60c8418e8317061e287c5058355144a28742c68665101a0e9c4bd81ef037e1fa414385b1144d0d56191831d062e0c841878a4d0bde17ac7d98583143207c620c881e831f015c19185ef0bd60c8418e8317061e00f40e5852b06de117c0c781f1149a288c1aa8a251f66160c7eb8a1886ab117c01e81cf050e0d5441b8a2886ab117c23f8077143107c60c78057007a0c8c0e5852b06de0db41d385ef0bd60c8418e830f0a72267c3cc858315ca07c435f826883e3067c1aa81f1148d1e6620c843108be16261f58ace8a73015c01e81cb03a214e40c381a11f6a066c519453980ae00f40e5852b06de073c18b830f0a7211fc24082aa8ae30fdc4d1453980ae00f419181cb0a56)))) (q (q (ReplayFast.packedGroup 6 0x5fc18f8181122e008c07987690e061c640d6819901021f8c3924769830205f448b80f300460c6c0c1831f016a1b7c3d38769035a066404088030fc701c44bc46df86360c5412646958dbe000c000818302fa060407987e50fc62414006801d127e1a543f3c19901011f9636f801912091b7e0c1817d030219f436787e30fce1f9436f86d703321b5400d89048fe30b9c37747e7800605f40c087e68fd702dc19647e58002060c0be87e4812b140c27e80948fc71f8c4a447e784b203ca3f2c1e900e2020449f47e3801e24123f0c34d068e24923edc385006214bc2d5836e81430f54050427d84fa09d40ce401f817a007c19647d9869a0cb23ebc1ff040a0a9a3eac03302da1d5c0568125095a18ba070c273089203fc07080988f9f09dc1128fa28f93004c4f047c188ce0fa23dec45308960d023ddc037074e0db23dcc44d06b1164e1d5836c889f113c2c947b584ca067a25bc4b702ad1ece13c819c8143089c03d80a0899b13342d685da8f631e643df87af867e0d0c2f8c4c90be1135626a90108f5b118c1f447a5896a18ba3d1c34d06551e861ed855a8f3f08240cf479b9e660d247924799807a0db23cbc4d70bb91e061ea80a28ecb0a0407944d1899613441fa4763868e0cb23b0c03503fe1d063a0858e8ebf073c16481ca8eab07cc118819a8be311342f8474987260d8a397c1df053f0a7c0e6432383361cbc0e7406783c21f7403383230596047c0048156818700f4061874183361cbe0e582e904ee08ac16482b08e4711a42d3471f88060cb237cc18302fa1bd60ff80808da70aa409246bf8022005c5b8422987a6150c114855a8d3b08040cf469b889619e626883248b07174c2c1432188fe0dba04fc0a5013e089c190427b84f6165a332c0af08660fc20b2c1650b7d117622e8285020d011e3328043008e1a72332c71f008a1a1232ec44d08b603da309c61301f9195622e85968ca31b4c3d580b70e29182e10080f08c0b00bc0e582eb039917f625484af07e501360268ab8829701340a542a1809a0a822f8c04d0cb917be0268fe88a1301347f64325809a1422158c04d06490abe14b829b1a49095615783070561094e12a831104a50d561aa87908bdb04343a045eb852e08ea2c8c45f1fad163620083e88b0b0b9c2e84577898e0b9c31a4515883221f2289c7490f0a042c443450f8162120c09345058df21d8c08787608a030a940e644fb86c60e2c7eb834289e70a6c0df43c980661d921cac43904d10d5644d810b0ea50ca60cc80f2864700bc0324321806a072a18ec02d028601a218bc0091fa10c3e11f82e38012050c05480dc83df00dc04441af83de06fa0c7c03b09020dba072c59b0f01034e01e81cc818700f40e7407d883a0f9a029c56d0b9d013602980e5157a0134548834d1251015e14b81be80a7034c0298373031d014e02680c306420c7403e8fab035e0c5c1a2805300ae17c42f785ed0a5e0e540e085130f6a1674287850b0f75063e0c7866b061d030e0c7830f00fa0ec44cc80c314c63eac44640c3831e0c3c1c5857680fb063c0698505061e039427983b900ae07fc1c580c3064627b4519807d06c611a455240c3831e034c026834506420c74282830f01ca13cc1dc805703fe06bc0618053021201ec03f806d071607a42f78323153628cc7da853b032e0f24285855105c6003c3af869b098e05a404c85f70c450c8e02b818f01a6141418780e509e60ee40ff80c3009a0c8418e81af062e0d14029838b0be217b41af836306e60de42cd852f072a07844b740c3831e0c3c1c58a9901860d7a069c18f061e0e2c069818f009a0c3c1c5857714a60d3448e4317868a17bc2f687550a1e142c3f5430f901601320c7c6f50099048e1258188809b14142808123009a0e2c30540d38aee298a026c04d01a6298c07285771579048e02680d314c6039455e857701ca0e2c3ec890081a7013454c832b0187039455e85f10bda0dcc1bc852f03c2257a026c0e500ae17bc2f5812301a6063c191804d0fba16147d280c3158a2a944b7804f86f20caa026c0d301ca048c0c78323062e0c3c15581230bd617bc2f885ed01a6015c0e0858308320394297850509f60e240268fb30be6013c53f8a73150a20ac1f3404f809e048a0c7c04d1f6613ec2798487114e1222069c123031e034c3e8892681a7048c2f785eb0b0a063c091804f0fb6034c1aa805706420c3c19481990eae082a194c18f0246013c3ed901301a60d541908317018614542c689d70cc2079c194458d8bd617bc2c1841910fa2b4c7d988728a2b17c42f7831d062e093c5148247109e1e9c286884c86ab048c0c7804f0fb6039427d84f31f62121a027c5ef0bd60a1c027418f862e0c3c0c782a906420c7418b830f0bfa28aa0c7c0e506420c7418b830f0fb62a2c53d83551455048e091818f07c214540c781230bfa29a4529853587fa0cb2289c58d00ad048e28987d90716048c29a80570aee29bc2c6cfab0406292c00989a48aef015c0f485f10bda1ff41af4513831e048c27d80e507c213cc243853500ae07a4190830f15c615dc5378513042115de091860515cd144e2c881bf08ca0a1c3ab8a06831f048c2bb8ae7024615dc574853500ae07a42f885ed0b1a194453781bb0a32144c0e881a10a5e0dcc1af838b0fb22b8c0c785331269194609185770c0b) (q (ReplayFast.packedGroup 6 0x1a6e0be817f0252280434d836f007a278c4f389d9048e1a9e0eb818a8d37163c29385b48d270c6c18a831f061a0fdc1fe840313f223f44d346478d26010c38a458f82fa05fc09486ef13c61cac2c78203040225d400989dc8b1f05f40bf81290dde278c27a830d13fa17742c786470d36073435389f30a560dba353c17d02fe04a44fe84f5061a17742c788790c8f05f40bf81290dde278c3ee8943140a060c3df89f30c8e0e4c3744647830605fc35a88d711121d2c2ce8041008623543fd852d1181163e186817d02fe04a437789e3140a0c6c0c18315063e1a9c4ba80350b1e27cc23189f9010613d428380950765163e0be817f02521bbc4f1858f13ba1efc1d386468d4f05f40bf8129140a13d418685dd0dde278c3ee894303060c5427e85c50de61a9a39fc43307e91cae0be817f02521bbc4f18a01039227640e887cd13cd1bbe0be817f025228140be817f0252279c14b86ee8e4b0eac1b84719852e1f7a379c08d12251bbe50089e71f862762376c2210aa51b0622488e68af717242bd46a980620e141b746a78d4e167c2cd86a88d4f1a9c2d086c08dd701bc4ba46e992ea00d404146e78402066a367c46306c1191e00b89ee81cb03942cf859d0f25039607287788b0b183c303864682c7131c2c2413782c60f341108635060a04dc30680fc82c708840b140c98442112413982c50192058e0b18161060a0afc30686ce81930b1425283cd04421124139863509d6057c303827102660322223c17d0ef205fc17382e1017215f443443cb8c1a0afc22383ca8dcb173c2b685948dc305f40bf82d905be1dc42be80b88db7140c18d85948afb140c18d857d0b291b5e27a830d0c9716d42ee43cb804a0f2c323c1010266026a20fc64b0c8e107a36ac17d02fe0444087859f0e211b460be817f0efa043439f45ed82fa05fc2f646cd830605f434583cd07861dec29f87748d8b05f40bf81810d8a043436646cf84e204cc07e428d830605cc0bf81810e761d4c3a886890d961d3c14682930bca09cc11083cd0f2a197c2a946c78ea2042c3c746bd821612943c846b182fa05fc0c086d102161b2a357c26b0c4b18940b546ad82fa05fc2d0859d06a91a860be817f0b3617b62f6877e8d3713d42838035007a0ee234ac41d10f91a3629c83428d0b1a146a183ff1ca11a161fe84011a6d19f630986bc8c8307fc0cd4637895a056213fc27f0b2d08b611680a48c43080c0e7461584ce1e7a309c34107a20d0a1e7c36f079e0dc2308c37d031d16f60018001200516061fe88cc8233000c08c80688ac70914272c18b0de608ea26ec3cf0bfa0fd434d83f2888b0ffc1f44395885e0d0a194c409084a0fba156c00300c509360f487e8838b0c6c0be830d030203cc1ca80f4835b174c2a341698402152a0b3c18302fa020a0b2c18302fa0e9c04140bb848a08ea04ac17d030202bc0e2401b8a06060c0bf84fd03021a54004801b0d0a19f404a80b7082e1ab204ac18302fa006c34681810cfa05fc34286950012000c000830d121e232c05d80950d5a127c22280f302ca06b41268167134e131c09281690d6109360c1817d0d1a05fc342830d02161a840b486b1098e00340b541ad8c3e18844c1826102820bfc07e41698b0213320b2c2f905f604ee30981408177060c0be868d02fe1a1409386af021a269a00dc6950012006c48780190d2a0024001817d02fe060436386cf01760434374813b093e1a54004801b137202ec084818102fa1b3c0bf86c7021a042c37081650dd205a40d685ab049a1bb4338811d0c6d06b634a801b030205fc363817d0d9e02ec08686e90212042c370816500020c5418682ad030613f41c2806682d30c6c18a84fd03020ff412b89c70db611fc2b185c50dd905960c086e902fe1b1c27a84fd091a16642d586ed0c6e0b140b240bb830205fc36386950012006c001800102fa269c093813b093e02ea09dc18102fa1b9c04a80f4817705f40bf800300021a54004801b134e049c05d848306360c5427e81810276095c2e286db0ac61bb209dc01b030205fc363813b0c2e17dc30a86410c2219dc05d83e102fa1b3c20284dd09ca06b40b482fd012d06b60be818100de1b3a05dc001000605fc0be86950012006c4d38125024e060436786c71372140c27a818309fa271c20786e7093e0ff409d811d0ce2093424380bb035a01c403989af0dae1b940e0836500d509362cc85ab0dda0b142de41ad803606040bf86c70d2a002428184fd081e1b9c24f813b0002000c0be89a7024a0a1c36780bb00e206fa05dc17d02fe000c00086950012006c4d38127090a04940c086cf09ea060c1868971010602041d580bb0bba1fc200dc695035a006a05dc18102fa1b3c18686110c2e19dc2fb816904e2131c37586ef0a8616b43cb401b830205f4367817f0d8e000c000818301760494370810b1226006c007806f0daa27744ba87e701e502ee0008003001206040be86cf02fe1b1c05d81270dd204344898001030605f418a800f00de27744ba87d7010102ee0c0817f0d8e0c6c0be831501ea025437380bb049a1b6a0d6c1ad003224820d6c7eb0002000c34a8009035a008c3b4831b02fe0c54395891e835b0c6c0be817f063e06043f58719035a0ca40bf817d0e061da418d8183062a02043928071130a1cae12682450e551da618d818302fa) (ReplayFast.packedGroup 6 0x1a240728099057e0604365802501c21a4a012c02502fe026c39d817d0e160b740b9805300e20c1415a85290e4101c60bf809b0e7604a42f4851b0ddd014e0c0817f01361b2c13587330afa0472012c0e502fe026c39d812902fa1c2c16e81830d1204e426d8087004a02e403880c9013217fc039867500a503260c0817f0d96060c00c868880e705fc04d873b06aa0ae42f2817d0e160b740c086cb0a060c6c0b982bf060a09cc2ca869280e300942d9817d02fe04a405c8139010e026c38581830d120c7c186806d00e21c9c064807304221f744b6808d0d8d01ce04d817f02fa1c2c0c1868900e61d2c03887270252009405c8139010e039439d85310a86058c07386ee819305fc04d817d0e1604a401280b90272021c26d873b06aa0ae42f282dd03021b2c281831b02e615b42e7867b0f2a09cc09a402582fe05f404d870b03061a24012874b019201c439385450dad032604d817f06aa04e40be84db0e760ae42f2870b05ba060436581730d5e1ccc2be869304e61892012c17f01360d5409c849d0e9a05f409484a10a26136c39d82b90bca039438582dd03021b2c0c1868902e601cc35787330afa1a4c13983df0bee18f404c8097004a00fc3a387ed0fe60d6c1988396810f0d540be817f01361c2c0c186890e7604a427a830d0b320a6c2ce85bb019202e43a585dd00e626745338203010d04e60bf809b0e760d5415c85e501ca05f438582dd03021b2c0c18689025205cc09c859d017203243a58073098a1abc36087330afa1a4a064c59909ea0c340be817f02520d5404d873b0b3a02e42ee85310a060c6c0648597051904e60bf809b0e760ae42f2817d0e160b740c086cb0252140c18d81730b7e199c33986750f2a09ac13987330d2615f405c84c70dc903960bf809b0e7605f438582dd03021b2c0c186890252140c0b984e909c60f1c1e683c30a261bbc3a585250a420d5438e80c90b7e19cc3ca826b04e604e439940c9825213d40be817f061a16642ce80b5817214fc2ee409b825205f405a86b1021603940a080c905f60a4c37086930892026c1aa86bd01be19b413080ff025202d4085817d03061a4435880e50282032416d876705b2057c3b8409b825202d4358810b01ca0504064817d02fe0b6c3b382d90ee20a440c18691056e146c377809b02f314a4282409b879a01040ec8627057e026c0afc0230f9e1d720a0c18302fa04a405a810b0d2205fc2f485e50dde1e4429085230f0a01ac02188fe81cb060c0be8129016a042c34884f502fe0c3410d8219044214143b386ef0a46039409bc5410c9503960c1817d025202d4085869104421bbc0bf821b0a0a14943c280430a460d542d980e512da1f745368295151103260be8129016a042c358817f019209ac13987710d2615f405c811d06aa1af435680df0cce19d409b84c10f1615fc36d41378b9e15b436d411d862a13f4071c5b70b8903260c1817d025202d40858691056e1ac428181730a0e0c141e583590f0502d60c086e302761a4c22485e70282038c0c186a502fa1de40948173016a225c11083cd026e057c17282e101c2203c2c780230f9e1eda05ac17d0ef204a40bf8507063e02d417382e50172203c2a0855a816b04ec34985e70282047407181830d4a05cc0bf8507063e156c05a8795019219cc3fb804112ca01ac2908355094a170205ac1810dc604ec34984490bce047407181830d4a05f43bc812902e605fc10d82190fee203c05a85250a820d5444380b9094a17041e384c7102105060c086e304e61a4c135858f0a0609ea08ec1810dc6140c08e826b04e6163c09cc27b0d25047627e81810dc6140c08e80b3016e105c447411d83061a9409c87f70436038c0c086e3025205cc0a084e709c2112430e8693023a111c182414183061a9409c87f703021b8c281850702f20d64440413b8a060c6c2cb413981c6060c35281810dc6140c18d8315016a0d5425280c90606088444b85970a4a1a4c443855f0892010c4248257016604ea064c0b506aa12940c186a502fa1de427a85070192225c2928887078e010c09c85f70c72025c1bd806d00e201cc1ad880f1112150c1dc413983061a9405a83550192225c29288870086038c0c086e306360c5430b862b0bf202cc1288848819317940c186a503021b8c0be87790252140c18d8173019204d62cb8692816b038c0c186a503021b8c291852d112e221c02184a3026a185c0a080b30dbe02d4424413583061a941e6822109ea141c2fb86390cb209c41bd855300da0e4c1ad853107722222071c12905fe0c041608139057a04d416287f71092226c29188970de6060c35283cd03021b8c28180e3089209fc34946f383061a940c080190dc5032e11083cd01951bbe0be817f0e9e042c3c646c7927a24ec2e489328d2704a4349889886ab04a40be817f06a91a6e18f830d039a072401a82128d2705f40bf86c68b1f04a40be817f10d21dbc086873082531a4c2c7817d02fe04a434d89430b6a1bbc1f983f70b72280428184fd0302105c00480d5047e15aa377c18302fe001400180610a5a018a349c69302fa05fc0948a01030203e412c89d91052279a374c17d0302000c07a46b580620dba349c30d062a05f40bf812906360c7c4fc817d02fe04a450089eb0d2614e234dc17d02fe04a434d89f3140227ac1bc8693065d))) (q (q (ReplayFast.packedGroup 6 0xfdc33241b1815617820afc259046d047e13d82710522047c0af816104e633fa0afc15f043217ec1d28d0704d6334a08fc1b1023d057e681815f1a250a46671815f19bd09c613d8291002e32e46508cc91976330c0b082708523005c14842b5830205fc06c8970853f0a1c7e1429387ee100c3ac8c78852309ec6618161023d0a3680d8c7a850b340c6698c9504ff0a547e1427b84c204e41fe82731a0504e6018814a823f00c409c811e84e70e945584271999a09ae12385ea84c3005c13041b18fba17ec07881e10a861f6a08fc3850fba03c435481e103620664175811f0555098666483fd045b2c341a4832c83bb077414f422187060c9210ec48b0049086e14c823a843332a40af8cac8423264c67f81f5874a076e19f834306da17c41b841b3990a100c68941b186260b24165819980620db43c0806a82f3114419e4173874a17ea0b2c9e506e1058e1fe83ff1911058623f86a882bf0e941ca414b87d20506197845f06e60dba09dc40304960cbc1b980bf1fea04c40e880688273076c0fa81ca826f178c2bb4135805a052a067c5e7019d019e017806682530c8c0cf40878442021a08cc0050231027e116809e8187030c0cf411d83660c640d84111802a1f22080c0a7065103fe004831c81cf02bc4ca40e58ec21e7a071c0350df1038601a86f481bf00d431040cb806e0592064c2850ca902e601c8500816b0bb4266409b88b6403a02dc4b300b5026601e836e810f0f3404b84410dd901ce24884ed091d01c6133819e80a7088c10540459a0234541c68d0a804b13d40be817f061a04a40128053021e044404380b9013201cc26d84df09761c1c0228711057216fc33786590c9605fc0c1817d0cfe14c429f86ed0e1901160be817f025200940298111021e0264039846109be136c03881810d8609cc0c1867f0bce05cc29387050a521414035804512b20dec069863b129a0a4404d4099862a13f42cc85c50da901ce0be817f0252021c05c8071004a014c087818102221b0c22481830cfe179c27a8173061a026417c82db0df6032403987110b7e19c432983cd026e1c32039c0710bce04a40128053021e04440be818102fe1b0c224809905f20b6437f82db0df60324065862905220bf40c1867f02e601cc3268659016a1c140bc804503b102d6039817d02fe148429680b50e1903260be817f01bd02d60bf818302fa19fc18f830d0192154c37b853103321a6c106409982fa05fc0948071004a014c087818102221b0c22485e7013202d428282b50196037e24c84970e22149c38240cb8ce605f40b9817f09d616fc0398710816b05fc0c1817d0cfe05cc05a84eb078e0f3438285250e1902d60be817f016902660388129004a014c087817d030205fc08886c304e6060c33f85e702e6026c2828099016b126424b87110a5a1c1204cc12902fe05f40128053022205cc03885e7021e060c33f81810d8609cc04d8505013214a4388409b856a086c3ca409980e204a40128053021e05f40c0817f02221b0c1398449030619fc2f38173057216fc3ca86710442086c329870d0a0a0f1c2928704810f01c4094802500a6043c0be818102fe044436182730892060c33f85e702e6168425e82df010e1c4424c82b90b7e19c433986530f2a0f1c1e6821b0e0a1c342928504810f014c16f8025097a16840388129021e05f40c0817f02221b0c13981830cfe179c28181730a0e021c24b87050a4214b4386850504420ad406587950a1619ec38185d10b9e14cc2b7834f0e0e0cec384408782520094029810f022201cc25e807102fa06040bf86c304e611242f3817309d6183c0be818102fe1b0c0c1867f003203fa039c17f030605f433f83c7079a1c14290870c80a700940948073021a1b1404d8129004a014c039810d02fe125439c81830d06021c39e80710d8a01bc04c409b82fe060c00c86828133060c0bf8683079a088413984490a0613f404c860104c240740804053830605fc012812900e6043434180870e7a0f3411084bf00e21b1413984490bce05cc27586070032014c04c408782fe00940948073021a026c0438716813704a4012810d01be060c0bf8683097e01c436282730892179c27a817d02e60c3404d83c707861cd439b85210bda03842cc859b01690386086817f03061a0c0b986c5097e037c04d83c70e6a14842f685250e3a008c2df866d04c203fa06fc17f0932125c2f685210e69026e011821d00a613ac303809880e701c409480250d8a09cc2248503030605f40bf84fd0d161c0424d80870eb6008c039809b078e0f343b9877b0a4a141416080410aaa17d480e877680e705f4043875b03061a2c0388025025213d41868073078e0f3436687730ef6177429085b480e71b140be81830d16008c10e817f0e02126c13984490bce05cc2c2865f09d612ec3ba80c900e61dea064c50d1001026e094802502fa05fc05c809b097a1c0424d80710d8a11242f38173062a13f4329867101be038c2f6409b862a13f42cc85c50d41021e18d831f036901ce283831f0a7e156a038c129004a01c4087817d021a04ec3be4071804a04a4281831b0b2e05f40bf86d102221c3a012c129030605fc04d873b0d12009410d82210e42147c377405382c2180c07f402582fe060c04d868902fa1c2c037817f0136060436581830d1200640bf81830136) (ReplayFast.packedGroup 6 0x6ce1fb838703660c0c1cc81030eb10e661cc83f703660b8c1bf83b51a263434211cc9d081711941b1833707d50ed61fe801116310e661c380a303650e1e053827286ff340c1fe8cfe85f7338c1fe8ce8836706cc6818403190108861bf8220836700440d94273815e058a0d9cb0708062c7a0b1c1630365011613980450816011413980af05e70bec1794323894a04d2119c2e904650be62d582f8859b14bc03482cd096d0bee21187bd07e10be616685c485e702bc2188448808b09cc08f8045001202ac46485e1022e0a12081c10301d606740cf82d7844a06d208bc32d05ae0d1c08b42d79a2e3364672827f19310a1665281f9994632340f1c2950243210411e4117850a337a051c00910e1021e1b883cf0cf10116139811f08c202bc043804507ea0fc422484a7094a12ec281845701ea03dc132826302e22ddc08b81211fb6028c0f182d70561028e29485c500d60c4c0514045815e0e5c21281f9008a129420b85fd096612c40f1855b05e614ba022c21510ae124402241f988661aa41f683530922114417d884a810f09cc057811f010e0fd41f88449094a12ec22b80f501ee099c132817116ee120408b85db076a15342a385c70935021e08f8273015e11841cb8433084a10b417c8087094a105c1da85fd096607e4051806b05e707440c542b98342062209fc2630eca0672043c60b07e6021c179813f201a11c42ed848f0aae151a09fc3f3010e05c43b6813f016a09542a3846f0aae123a09fc3f3010e215c262884705ba05ac30f86231356260c31e8323092612ac256885f0e5a0ae4085813e8647211c42b83f30a620c8c247859909320efc1c385a90732214442f8377057216fa17cc6a908da0be41f6848e84670bac0cf41e383c601ac119852e85e7081c0cf82f30a9912ee27684ef082d129627c84ff082d12862e985ae85af079416b449b8a3a147c03544998a8e146c2d841f98ab207e42a540878996021a248c35310960d1c1a68b14810f14c41da855707aa216c043869e891f0d3c192884b0fc2265a230cca90ec632ba228cd051a022334681444987e211241fa40d583020352205c0090862102a06ac17f01a9102e05587590686184c1fa840b0f7a132c2f78325030203521cbc397191209146744449894e105a0eec02f03b90c8e24684ef09921d0a17dc349163509ce13982fb05c2344c19185f3192e338c223cfc3050e0a543ee8cd68647344c1918c848883074414380d2882b091c20a442f840204a220ac32f065a0dcc1a2833f082706240c5856b034207442dc819b07cb08a429743df848e0c0217dc2fb19fe1d8c68742fb87ca09b41ef8cfd0be60bea136c00904d90f961f28d030ec6345a1f2c27307be3204125801f16290f7e1968349068e2c6a1e3c189065a14442b44397848e092c63e4395852a08ea180c18903423f1c11c42b5919e0622139c27305c232b2139c2b5195632b4139800904f723244758c8c84e732a46598c7904e232941248caf068e0d4c42541418282163208fc11f04e60fdc13d8301072e332400b83951a050e5e1cb840307ee0f1c1e6c01706390f1e6638cc118f632fc055838d0aea0fca180c27b07ee0f341808cc91a2634340b182e3193a119432b8363002e10641c583431a050c061fb83fd0806330c64282e3192e0f7c0178cd71f520a54671428d99660ff4656427b84f60e5c14683c70062100c007830084f700c41ef827b1a250f7e1fe8403056d0f3668d83fd1a210a360188cc907fa100c1468cc287971f6458a42c5858a32ba1e3c0171a050f0e0078b0a8647092c2b4832d0246144468742b5827232b2108c4a7095e0dba08fc21104e6047c14982b5063a0c8c1cbc3f7072b02bc4d1432385fa0ff417bc00f16310ad615a83f7199232fc1fe8403198631ec00480ab0eb203741f9842b0846050c0a78325091a0e841c385570a96151c17b80b50b521f74029852e84e70a4c1918273071f10c41bdc0af062f0fc43de867c84e70c5c20c8272862f0f9c68787d916310846149803104220c5c1d2837106da1ebc15ac3f7133a100c15a43178062340c1fe840319fe406c640421185260c5c1088419063a0d561d283428653091c553431d801e2c52108c21106460c661d28ffa842300c41088031063a0c64681431d80620c74191cb150fb2340218ec3a506e2117c1c74319874a0dc422f83e4862f00c44be81f5197d0c0e00480da860302bc43f8b0685f300c41ce837f06d90b6e21283f0857b0d1c55b4293802e0a460088b0c84c31ebc1b8422d88fe0c8426e8370823f047c116829305f20b6c1fb829104c20c0418181a508720af40c485610a320d14193866b06790c0e1fb8d0f1a2e10bc2018759190d09861fb8cc90806098216dc2db05be0c066818d01034a0b2466f42db85f232fc16d8cc285f30be41fe82ff99920bf60078b1e85f30be416f8cfd1a0634040d2832f06e6048c0c38c8103a203fc17dc8eb19290be665f82e18a7209ca16fc43904e50b261238188852732a465982c9195a10bc149827285b710bc13942c9995e0ff4162c7d916150b061c58ab0857b199468942b7862e3212130ccbf1986098463d429187ee33f46868d09080610bc3ac8c8284f70c5c0b142739fce0cb2138c41509ee104a130c42f0eb108b61308017045909ae0c485610a3108b6661822d0433)) (q (ReplayFast.packedGroup 6 0x29c00a844689d7029c00a801709d515360538da48a8b029c6cc4543815e3c422a0c3fd11d514fe0538d3a8a7323442604525815e3c12291c0af1cc90436057853880cb02bc0088065021a2d7a163c0150a450196057810d00ca261a139c0a71ae1019605782c7048e09cc08680650d4e02b413f8c06858f02bc0868f4b04e6043416380af03ae14940c54533815a3822292c245014e3682163c0af00ca04346354273815e04341398edd002a005c74a82c719c509ce299810d0a82091c13980a7015a357c6ec8fc908063baa139c541048e14cc08680a704e6005400b85251f92100c29f4541821a005400b85228a7f3a8c1638cf28a73029c0568d2884e7043400a8017015a09ca299c0af00ca0434618801517da0b1c00b8c208a53357c292cc85058e3532291cd131d920b1c78a4273992e0b1c6e4410d87c204341398e3504e60f8408680651876029c0568d6b1bbe3ca412584011f9114860d287c684e7029c29183e1021a148408d82731ea602b46f28e3d04963f22291c3e1021a35cc27081e48a4301941f0810d17ee0ffc3b18c428283099c437410d8282148408680a71a6e39443428249015a3f246da4141814e04343428763000a0f0c0a08e7a8a4304340328c0f00ca146c0538bf28a370ffc817451382661cb20a9c15305960b4c0e644df87fe137a286c015002e32bc1638e1c823f0ffc1fe8bfa821b029c086811f002e13fe0eb818b0f8e06f40dd824503420a540f4819b09c702b4690411f80ca001408f8bf917f60ff40a5411f80ca001412284c10472068412c819d002e307461383ff02810436053801700ca138c27f850d048a005428984010d2a094c1388fc9017e0fa461b8c1917ca30b40868071023e01fc3b64513848a30d47e483ff1de114366ac8d650a170ff48174505848e09146b244ff89fe140612380bc89ff001400a8563088f3224163844689d7353c1638c8689d331fc1638d4889c7029c27184e9093602b46ea44e9800a0ffc2b180ad0ec6376a271c4e309cf02b469344e3815a0bcc69684e187fa1d8a26fc3fd1ac9136e0578eea899f029c6af4383852a08f400b8259037e20ec764422980222da208cc3850bf61aa40f087dd01e20464265822907061f6c24542cd800600141c285fb03c21f740788229059913362428370898309140c444bf802e242225ec0af1ce112de0578f468937091405e44998b6a161c7bc4493801e2eba248c015002e32f21c1c003000a0e0c35a84ad00d1123e00b8dc4858f001416344718112133c245446f8756037c10183710b5a1532230c0171c29115e0088b8088a33bd46fb82951e5909de0cf8277033511261178162888f005c6a94065866200540324423814e34d21e1c0a71a7d0e860568d2486a70a540de4321814e02b468f4317814e350a17dc0a7015a34b2179c0a7015a34aa032c38500c90b1e07182c583fe1d0445b41638336067c13181b481ff38f40d38e1280cb058c07f82c5002201940558ba880cb00141b6806500f62ebc5ac8b9301e22ea45c080b11f860a545a242c580220b12135c1ab04d50b161a980a7058e00141b6806504a601ec07882f3058a2f3c5e98b37171a02c41908347048a2d3412a829510850bce0578b98858f00440578b5e858b000c002813b015e2cca146c3ff1649058e1468011175e029c0b18b2c851b0b1419683ff07fa0a32162c349068e029c35a845f088a2cd215bc2b704e60cb215bc349068e2e6a146c011050b029c59b427387fe0ff40f2c0a71aed03fe0f2803f01fe33ba0f2c03f01fe004458940c584ce067205ec00509c901960018005017a019403182d30189046e1ff8762817b000c00286b50236018a00ec123003a02f20d9c3490e3d066627684f90765058e20089e50d69055e1fe83ff1b1d047e1ff800502c903160ab805f095a1ad2022c04501fe047c06281b308620c5a062c28d033203140168163050a0bec0f28d13088e325a0f2c3fd115232720b1c28d047e0b8468983c71a1d031616380c502c617cc15b40c58006094c13980c503ca3f6c034419984fa00c416281990c110b1635483850062000c3e9827303ca01a2146c28d05890b46459832a823f03fc022811f036615c4168411f808a08fc08f82d1808a08fc1c382d1047e0bca1c3c3c31941047e146811f05e706240d281a316350b4666483c7198908860188221064a0e6c1b642859a1a0ff4684411f99920ff4661411787460882030c061117601a207fc045023e03fc0d9811707ee0fc4129800904fa040c12782d101ad045e179802f005a045c017802d05090dfe0bf818300c106661c2831305a207940cc42f381fe06cc163c87f04a509ee225841681ff08fc13d828d02c60dfc00480ff1a2623241c340ff87fa345c1368d0d03160744389837301fe108a149c36d0996122a13dc29304a609ec00480a71192178408b427b801232b413d8caa852709b4129427384fa093a0bac2cf058e034a08fc045047e0a4c08f413782ea04da0d9c0ab04a5047e6548cbf1f6e3402022c11f008a0fdc0d9827305e602ac3ac810306050e661d085570a8e16a429742f387ee06cc13982e304da0e6417943b588b60d621ccc1b304e60fdc171828d07fa0e1e64b844705f50ade1368005056e0bce6898d0d193a11943c486571a250ade05983fd056d09ce0b1827305e5) (ReplayFast.packedGroup 6 0xd622dbc0a7136516b60068b7e8b1300345e84585848a0e522bfc013194515de2a785510b9a172c31a4553996e00345b34543994600345aa441587fa105229fc013192114e61fe87d88a5312240124525852e21043e14523848a08e2289c50309fa10342bb4423848e108a286c39b07460c941c0847506dd13fe1fe82e08843191421044eb88c61e2445c44e3801a2df210ec30d09fa0c54155821c8137029c056809a899f092410d4441801a2e620e3c589038d03e61ff83e901f20cba211c18b088208ea209c29b106d0dae2c8836a87870e9c1a140d982b203621d0c3fb07f218d207cc45f01f10d761ff868c864332b4176c00d16bd07960078b86809b09f4026415785da177a086c0131a21026e04d8071021a2ac426c9010817f0a5414c8e3280ef019403b80bf03ca029c6b68d8f02ae362c2a28d3885f732040068b2e83cb029c0578d88817f01dc03280bf03ca0ffc0568dff1bc209246fe83c71b6d0a160098c9483cb02b40578dfa817f01dc03280bf1e66019405f8077015e3cc41ff8f370b5a38da087c01319bd02fe03b8065015e07947c58f810492100c22280bf021e3f020f2c0af00ee01940f2824509360a141ff83c7072a3bfa142c2451f0a100c1e341e580ca01dc0578e5907fe01dc03281e51c520e54139c2491cbd079603b80651cbe09247e482cd182102865de800d1a0501de03b80a1074201dc0508003000a3f440f285bb001a2caa0f2c0a100ee09cc2a081e482a700345cb410d9562026c03f8070814315340508077015e14e45cc824b0806007a050c077084601dc2a6810c80ef000c002807701423f4405683211a5634b412383df031206941e140a18a9a028403b81530b6e0d720a9c0770a5103e61b980988143153427f80778142054c07c846500ed03e6142815301f209fc28084ce850b054c050854101f214320a9c0f9014222a40a940f981f20a547e080f9052a02ec27580a107fe1a341c5865a81f30a1412280f90806153417d83c70a8503e617d854d01f1103e0d284c085f7126c142c285080609242a68fc90bda0b340578c12859b09843ee4285814222a42754261850e08ea050c2cd04c20ff42718261014214fc2808247072a154a130c0a1000600147e8828504c10b36050857f02a6143400983df0825054e05382fa8143028414a8fc10a9a028414a80bb09d502862a68523014215c4057812999ae04660068b8681f302bc78a40a18a460284124840301660424002849b059a094c0a980af081e144c60940a18a4602cc27582450a4a004c12980af000a042405982cd02a62b3476481190f6204a407c813301421a0403786fc8a4b02bc2c245238a4a126c29145e3852a178a2f6c0af1c59178e11e8195037d0a1600682848137099c21c809b148515fe05780a70afd17760068b6081f315c4002817d0f6204a41d190108137067404d80f88ba3078c6db426184c236622e7c24b08063f222ddcc7d0ae235ba2dbc4030b5b092c1e345a18806357a2cec1ab0981166e30d8642875f0ebc1a14595890a1aa2270c24509c1163e64e800d169904667ca8f15023231aa2c2cf950ae2344a2bfcd950ae232122bec48506dd15de0c0831502fe0c6c12780d88ae300142ab4261800a27441308c888adf045c23d84730441112635b83b104121e7c449844912a5156e14a8fa8822f0dc408b836e8aaf032c1304555874e032c3d8454d87fe275409d44e3800a052a25bc2991e05103e00282110f7a103a130c7bb074e098215bc0a71ad504360578e3a80cb01940868539096e0adc223c0af1e450ade223827280cb043403282b709c63c8215bc10d056d0e8605383a08a7302bc7a544e980222e5a271c317015e102c7914317815a377a139c0af04e504362718317021a13a227fc0af015a36ea274c0af1c95138e18b810d00ca392426dc335014e119434283e8866b02b46da4317866a0c5c08684db015a0e0c247c0af04fe3dc218bc31709c6100427488eb021a0c5c12280ad09c2123a274c10d00ca00445d344e3821a01940568df308163da219ac49b062f0c5c053810d066a138c13f8d58862f043400b831689c7029c6c044e18a7208e2267c0af099d12f605780a71afd104e05780a71a990f0e05384e2866b02b419a4383815e37b219ac0a71a4d0c5e00a80a709d10b1e1c58088821b04341638347062e1c7c270850c862f0b1c1a3810d09d604ec18b42c7821a39ec1e18403097a0f9c19a813b87fe0cb2086c0af058e04ec086827f0705043609d810d048a14a420183c706bb02bc0568e06821b04ec16380a7021a0a547e182fb815e3682179c333065504ee17983ff0ec60b1c179824507fe0f84059827104a6000c002855505f6005c27f858d065e04ec1b9835d1846104c42b42fb80ca00445e142f3858e019417982fb07fa151612383c685f7151420582fa85e71534123839505e515561ca80ad1c1514ce19b86568a1b029c0578d3c89d702bc73a444788061d8a163c50d068e13ac223871f002e02bc1634529815e14ca286c4eb097a13ac223849b0a8513ae22383ff0ec613ac22385290a1a02b42a08dda8a1b126c2864529888e001473d85631e3113ae22383ff0ec6111c0328f070936399a223c0a7088e005400b80af0a51111e22384eb014e13846b24553814e3572275c447014e3582223c4eb09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x9e0138a79129e117c800402788be060c0be817f062a0c340168125055212140138a791f7a01aa031c0cb0cb1010600d804114e2035400d8a7500ee018c0e08017145d035600d804101ae032c030c985001a247a023c1d700a1010600d809514ea004448f401b8036018404a80af02fa060402080f304b2011c0068924808f060c0be898d01c2295c023862313dd011e01980d480830184057831b02fa0c340c0810b01e9006e03080af003605f40c080f50866001c2838503012a0d3c02382ad09fa004428885130056009c1c480411209011e03080af00362454288401b8a0e140c0308095069e105c27a818302fa0c5418f8001043a144407086490106035423f8365055a006c023803f03cd011e00d8041830605fc02387450d5601043fc4417862a00941868417054e018405783f508661444289c061015e0c6c0c1817d061a060407089c0882f05f403080af02fe049c019851088230c54186803b007a0a9a128c17d02fe00e4093421d80c202bc18d817d061a0604374810b81e610cc134406180c2087408581c1082d0876030806504a2042c030817d0302087407982670a260c6c18a831f061a21ea128c0610216070400b8a44838305f40c0826700ca03ca085c0610662019403140b783820092031c50309ea05f40c08a8e80c3144c030850309fa104405b89bd0216269c4e88315063609444d4824700c60ff44dc410b93a202b40e289a9082a26e205bc0b7021602b40be818101e6096411c421d82fa060428a80f4816f0c5418d825109fa140c208806109ea060c0be80b713de280412484010d3e1db410e89d9084612241308024843b035c06586ea816f018405b810b848a092451040b7862a0c6c12884fd0a06104403183ff08022a7a031c17d02fe1cb43b6810b04750186281831b030605f40bf831509fa0c7c0c08aa90c96087412c80f3000a000c05680a713ee271c566841104a224ac12480b701c2264c2b0895b00c214ac0314561830605fc04681330d0102de4fb817f062a0c340c08a5f054e0a5436c8847016e1ca210ec64b043a19344c980cb1042158210eca9500ee001c32a818302fa032c01980e101ad04d610e817d02fe0c541868135055200ec092421d89ea0872325c92b001e28ea2b0c003000213d40be817f09fa009409284888a5300cc09342ad855a192c5464511802a0044485450f802e29d220bc01714750ab63258a970696248212bc0ad024d01be057806e826b13d418a84fd061a0aa4243802481af13d418a84fd061a14a206ac17d02fe0c5418680b10a1e1b4a037c4f5062a13f418680ad0a51009e18a831f03ce14ac0138063830605fc00282ac804f19ac295831f062a079c01f85030636060c0bf850709fa06042cb806f00c600240da8359082e095c00d80d514362b5c49789cb0496100c36e80270ca1035618d831504ae05fc0c0834d122e24dc487856104962174288865080df074418f831503ce19ac000802d005619b40bf8181026a265c03780d501ad01be56b85030636060c0be831509fa105c12b89cb0496100c3b6806f0d3d04d618f831503ce19ac000802d005619b4281817f0a0e060409a83f701ae19bc1ac831b062a095c2818597063e06d42b0800d126d1586201890f03560d343d385610f8919be4ce840312e104d618f831503ce19ac0168135012a192c196413589ea13f409a466d89ea13f44bc866d026b122409a466d802a0254509466b8a560c7c18a81e703a22944335802d0cd9035628184fd0316035420b466d93d60d4c538466b830605fc0318009137224845078503063605fc18a84fd063e060454f841704ae06d454b824b03561942333c4f502fa05fc27e8127024a0a942434529854e14a232fc01514e91966006898481ab08fc06a4655925600344c9464d801a24aa325c7e1125e0d24556464989ea060c0be85070102020c10483b2826b140c27a817d062a141c1868025026a0a9a112c19d044a067a319c22f014912c614d82971b65112e22584b106490bc617880f6853b18cc6fc829d1ef518ce3198f8708d237ea319c46508c63802235c6330c9211aa322c645152627142018aca8c8b19144db8401153919161fe83ff139d081e10387b48a931d542a4448d891a36fc6dd84631b7112367ee846908ce39921b2c4a906ca1232321c03d039518f627b84868c7718ec7518ea90802352231dc63b14b2353231dc40307fe3b221d6c3ad116906a60d481888c730054742462d85323a32315c2291d0916861fe85a08443088c1104629874e1332022c03f00891796262862c822f00b408b450d807614321c1c0ad070511be01e846e842f179410b457d807615f2266c03b0999077e01c81de85eb0e1403386a8844304bc17a8212822f088423e811682f3116c0bc414382860492110c11708ea0882312c4151e150b160078bb481c7038c1624623852a08f2310c03503990b1601a82c48c3f336c30ec00d1719186e1d3833e8c2f388c0098cb68aaf00dc2ab460f883a182e1c683e711be0c9c1af460999be00345ca46079db2180e0088b7e8c0300445c745ff801a2e0a2fec01116a9039607180e48bf30ffc3d645f780222d9a2fac41d1cfd17be0088b90813f0f5404f45c18c3e26ac2e0429d88ce3dfa0efc1df053a07322f6c4d30bb116b62d68cce8bbf003c58845bb87ba) (q (ReplayFast.packedGroup 6 0x2bc26d80771c95136e2e984db034a029c15b84c10ccd19e6273866c89b715c403b84da866b01dc19a467580ee019433c4571815a0e542b880771bd619ec724867509cd19ee03b83950ae23c821cac07700ca391c03b8065072a19e60568de8872b19b403b8065014e0adc122849b072a3b9a33ac571048a01dc2c280bd1dd112f603b84bc8ce7038c0f18eea8cdf019403b8cef0ce633c43378ca68ce7019403b8cef015e02b464988a919e519be336866f0ce3029c27082b68cdf01dc2b8866f1979139e05384e68cdf174c0d2857100ee33e4164866d80ee199c66e866b801a2e4a333c63300ee019478f85711e4201dc45483168c6701dc223450196b2003465342b780ee0adc273c07709ce360c33386331a6d139e03b866b09ce3524280866d1ab1140603b866b1a6e14046c044e780ee139c6ac80e318fe003459644e780ee19ac0f184e68cdb3f1414a84e68cd701dc15b466780ee34dc2e980651afa3edc1288d488ba701dc3338cf5001a174a333c07700ca3d6c2b88f6500ee199c0568dee8ccf01dc0328f5b015e22a47b64371852a06fa0b3c33f000a0d0c1b8816706d9198e15581cc8cbf11b406b42b1848e12aa156c2b1055a30ac14c8c388a932fb40eb8cac898f099c07d44ab835606221a8c4f106a1107e21e841e80d702b4035406f89e201ba095c4a702550b9e17384c685b702ac16d4257815a095a244c1f30a91114e229848885f312ac17c465d9d423ba4302c0050389089e10782270c0a084a32cc1d71071131e263816a87bb11341ee80d68c67091c6c046198b6210042018f2287db0ffc03e412b87da04aa139c2731e6e186471b463180222f5a20fc495083d134e1d584cc8843005c714427384e609141238d8e84e709cc69c4411884218c20abc4d302ad0dfe1bf86330821195600b8dfa8ca3069c5d581a516d90e6e26584730736035a326c47f06d1192e01b817c85e70de4179835e8c9301dc003405b8072016c0034633834606ac6a7462f83560c32245c36906da00ec245417782f605dc32286868be3005c5a941a796b239340d38e1486ff2cd41bf8b248ba701dc5d545c79c2a38741a38e16863f38845bc81ab1d9d0c6e18f831b1e2916c66b88d7707fa35aa2c3c4630b4d117612588cc819b004c58740038006099c2c380f7019a11721e8c03702fd020e1e883dd010512862dc85d3094216c422f82870cc60fa22dbc4dd0eae1686165862e8b2f165c52a407b87aa01ea2cbc0111235164e10287b48adf03cc214810683cf088c2fd81e68ac3057420c80fa81d300dc07441fb805605b405681fb0196042c47b41fb805607ec04e8080830300c40c0452b806205fa16dc40905b514a626c864e8a3b04bc09382cb0f4901ee03d85c68a2b075c0dd4513874a04ca13ac39303d5093e13a8269060e093a288c34101ea04141ac450f8cba19f2286c081085e0222096c03d02fd016e01c900d090602e4152805b0259141e15280de819310e413380f70192161a181ce59048e3e1205bc433016e199206cc30301b1140e23f83f285570aac12a82eb03950ab660082ad181513f60078bbe875b0e941b4838106fa14741a1833f075a0ebe22680d6846308c43d04351875e0d4227ac0a709bf00247d6441f87c612e420f44dd8b7a023a244c4af08b30f5c06b445580720712225c485054a16d2217c3d50c65105e5b58b79048e2d4a07fc0ff034606ac74b44119a62069c69f4389848a2c9a1bfc1a5164d0d9614c829517210d4e3cd834b069a3c7a178c00f171d05c61788170869f1a147258e75080634f2192c01319b90c7e2d08eeb0802356218dc4df1de10c5669682451bcd0c36186824504963d4a186cda5048e35ca158c2ad18960a5460542ad85360a5c60142a782da0492150c2870b690a0e265834284af05b407a425184ce08b621c83410cfa11642c3421d83ea2d5c5b18249164907d60fa8b9f04962caa0fac247048a2cda0d6c01319a501361e883db0359006600c804c83b7006422540878032021a08bc019022d071600c842e8383006428641838032076a0c0c0190add05fe00c822c82fb00640fa416f80321eba0b3c0190be104d600c84dc826700643d840c38032030a085c0190541035e00c83248197006415840b784ce06742c3828308aa165a04ac0370e4901be019816f1fed01ae0b687ef00c703d413c810680c30e3441a4041806e164a012c1d706a5006e14388368033006c48f8019002229d200cc01b123e018c00d8061004a006c00c894f005e13d40c1817d09fa0384040806f012a071400180ad06fe122405b4019803629e427a818302fe13f40c08041015a02bc2db89e714fa122409984650d121b2c00c891e8083009400d818302fa01044c280e1038a01ba020c01b004a01044f3803900d6199a020c04109ea13f408480cb0911010600d8a79004a05f40c0825113ce03d420c8041012a195c53e40d58726196a020c17d003601045178183004a038406b406f804a13d40c1817d0a0e00d40b3808104060eca020c01b031a0352013c3ff07cd0096020806f004e009418a830d02160a9c0be817f0a51042e00d806081af197c4c240d5838a143a020c027004a05f40bf8315061a0a9c2088256804f006c02080ad01aa009c53840d58902121409a40278036010405680268197006c035c0950cbd) (ReplayFast.packedGroup 6 0x26206bc0331fe60c2a067c035002a2f8a026c29b009902d6579800d17c9023632881a702a206ac752404d88ce169a000c3190001010e23b865e800300041d280eb06d20cfc1aa844d0992122c27c835880470e041be80d6800b1144002829b052e377a002c9471ba900061d2833f06aa11340be851302e6001400084cd0c960eb4064847f08f60d9c095847307ba055406b8177077e0f6c02683990a96151c22781d103ce135411180b505660c441678107036a02340118647043a0bbc1a7871b00861a62011c17700460d3c0ac818a8047033c0218023043a1cb2067c6a30d721a3c06786ba8047010c01186c8811b02340b7821d02b20d3c37880230d6505be429876b10aa2114067c2dd019d056631781f4811b1f2c3d48697069e07d40468396803304fc0654005800a05f2000c3a50c960004075879906d211ec239833f06aa113406b83db0a96151c2eb85a9003214ba029c1e51d0d006600c805282a3068c0d340eb874a0d0c21383810415036e0068b52800300041d28159060e0c4c188840d01b603740bc82d305960b540a880d301d60cfc0b783d70b66175406b420b867e0d0c21a845881d70e940bc864b06d211ec19f835501ae0f6c2a580eb04160b5c0ce415980020564206c3a513160d54215864d06d2129c20644af99a2114e0068b8088570cfc4c58453095e10ac2064001800205f20acc3a5099a036c06e81790302056431b84b506d10bbe0068396839f0bbc17481ce895333540068b8488e300dc0208095075612a418584708a1f003c5c944d18152134215ac4d70bb508b61fb8762819308b415a80c90a1e0e3c620450f988e30ec1fe87d915e909ae1a6826b0fb10a0e21a8282860b0ff403e42b5819230f413ec01115e908b60648c42823f003c57c40c9819215ac62885d3048e06240d58af682072fbc0068b0081930ad406482590ba608b4613819d0342067c0f483050206315c00a8bef01c616e461a410384b2067411280a9071e0cfc1a18c6b089a10641f383f7023e040c0798b01036a0d64006831104fa13e45f7816d01b10c1615a80c9045a309c12c819f01520c142f88c570a1e0d022f8c01517de01fc07d4305856a03241168c2708320e2c12c8305033e02a419c8c57071e31ac1f3811f020603cc580807f001a2fba2dcc1bf046a0622182c56b069a2c02116c25904be31d4116801718ad032615a80c9184e003c58040c9856a0324182838f18ad0c1615a85b881930ad406485b918ad032615a8c6b0ba615ac58081ab0312090412182e107f20fec0d5834d12c6259c054800d17de11240718557019231c461a8c6118ea08f43e182d1050e0a3c63b83750a2e0c1410f841b0ca50ad62e9856b056a091c0c481ab034a2bc215ac5d31052174c12382590569174e2b58c0f15de174c1c789b48ba70d3460b8535182516e60088b008b3f107440c4573807602c40bf456b8ad2313c2b58c55071e13fc633451f806a080c0e5851f0a9515ae00b856918460f7c60a45698ad2345c0068bd28ad32f4c2b48f991cf63dcc054857306f231bc0158007001236947a98245003e00441ff856b1f1515ce5e985691f323dcc168832b06923e2a2b8c37905a115ae1c78fa08ad32f4c00680111a2e155c7c544db8066022224cc00d176d050e5db800d19fd00b60168142879f0f3c1b7838101ad111e00885f0881f0ea406b4395801a32921c1ce1106e3003c5aa43099c46003c5b342c3997600345b5428185021eca15bc46508ce3d12077c309036902a605785d3015203bc24c40a981de02a433780770ad103be33680ef081e01dc05382b7058618142708e4e858701dc05382b709c2389a077c39500ee03bc1c180ad014e094426d40ef8cf20a541ca80ef081e01dc1b888a905850dc603b85851c950c5e0068ba685870b0c1d280bb1c910b0e7ba8fc31c9d059e0068ba481df01dc03280ef03d2066c0d08167014e0adc33684c11c8d059e07781e90586067a077c371031a103c03b80ef062e0d0c0b38419088e15ac30280ad0cae37c22b5c077015a195c6ea4447881e01dc32e8f66862f103c03b80651eba181477340ef80ee111c33a8317067e0d0c1a280ad014e094407782b71bea06740d084c1156e36f2223c1e30cd90dc620780771ede1814775838306e2111a2b4c0131d45103e03b840f015e02a4337800d1751136e15b8df51be6092420088cc881f174c26d8499081e0f8403b8e510cda029c12882b7069e394c273c2491199136e33c849909c219b225ec72f01950c162f485510609126e0078bb0893319b433c80a90cde01dc24c80131d511266461807704b21004124858d07ce117c20c823b0ad615a414385b90b3e162c2b98498881f01dc032866d081e3b9c24d8e9f0ab619d224dc07700ca103c773866d03c619d2207c07700ca19b405382b7000a158c72340a9881e01dc03280a91c8d103e056840f015215c403b80af0cce36d44548672881f103c03b8e15015319b4207807700ca12f40548ee701c63a7a054c4bd093602a4071857100ee02b44548dd48153103c03b84bd1d06126c2b88005115237140548563056d12f620780770ce212f40568dc4897b161433c449b80ee0e0c24d85850979126e207807709b602ac15b824509360c04741449b8156126c15b44db9dd6038c751440f89b618cc27385d3081e))) (q (q (ReplayFast.packedGroup 6 0x2ca20b2c45f1f4d04d60b28095026a05c41d280130376003c0c985f3160d0e061c08238832709142608193047106ee0078aeb0323075c3e38191037505960098095026a05c419480b903a220540b243818326062209ec32f065a0f9c09e83e885c70b8c4f48660827b12e424b843f078a11aa025c1d706f240040c5804b065e0cac24a8247048604f4221859b0809088601c82a511c2088405c4329801e2c3a18cc38d0cb504d600b800f002604d41c78b1485fb0c642c141ad84b215820d1c00f170105560c681a302a904d60f68135035a11947ec828580260bf209ac09501cf004c0078b16819b005c46e4095819a0ad400b8095019a11fc00980e71951033604a8285002632b42ab8922812b033404a813505af121402e857c826b0b5c04a8485099a15f409a80cd074e134c142801718a619647c142d7812a1214266857d026a03341d383a3050a005c77c4095819a025415ac0af07a1025604a8285019a155c32a40cd819a058414281ac826b02c409a405d811e017426e4285856a165400b828505ad0ad600b8381056a0ca426683a711b90ca61c082b5073236dc6da87bb06e60ca4197438187020ad600b82b50afa0dcc06684cd074e0ebc626832f07fa315a1d7c0cd056a13341d383a3075e3fc426683a709a60efc0eb800f10722eea1dfc037099a0e9c2428fd109ba031c12b8419103e3bfa1d7c0cd056a12142be8037015a05b428e42b587323f7c2ab80cc850b0e642ab89f4819b005c066417d8bfe334a066c399019a00ec01e82850a7d0336066817d00263f4a0bec1d71072003c15a817d00262c721d6c3ff065d033616b83a301990b5e1cc82d6874b004c2ef42d780260b5a1d1c57d017214b42254285850a00040098bdf03ae20e464d439f99520004658439d80222d5a1ccc01707310e6e0078b5687330e642ab809511b90e6604a8381801e083e0098b0a8303004457d40f5815604b204ac017012a0d5407a4165801e2c6a07ac1650aae059404a82b301ea0266011809881eb07b40b280950566042403b8093084e002c08280f4812b05942ab838102ca0e640008095031a083c08e818103db004c46d41818002004c4f88031002601dc0c081ed001e001c3de8b1b0012069458383ff0f390e661c081650aae00040078013163a1964575438182ca155c066c00f019905960b28b4708462aba1aac6a9070a17ec3ee80f103c216ac1f24165812a0594354845f168e3f647f84165856a02545a3831506aa06941648037187a075c41c816486ab09fc79941659fe23eec02083ab06e605941fe8f8b0f462ef218ac00f17050bde05385e0856b004c18e42b3874611ec3df4223801e2f2a086c0af0259025604a810d041727fc2ab81ad80260bda086c38f015204b429583d1035a004c32c8bea812b02540008557071e043204ac09504163e0c1118ef9002611bc67f4223802633fc1d585210bf6314a105c0a90a060f441fb8013079633ba04ac20b1f123e0423f809500263402105c001071e3e7a0b4c0350406072a0a8c201040e058c3aa8489056a05a204dc07104ce026c558815109b2405a0f3c4e11a4505c615981eb04460c540b8820b03ce004400a8b0883cf18541bd850b1c1905c61058223062a079c0b8835486cf118c1b18337117105c61b3817086f70e34305902f07c60d8a1b3c41d0022207c5a641e783ce0c561b383150416378418082471bfd0c56105831506a9071e0d081c686d30e4c0ad41c7906e0a1c0e343158446082c0f584ff05a20de403b8de718120c0418a80091f5a163a1b3c2231b6a36dc19482e08447082c1118dbb1c120f7c6f142b985721b9a111c20b044636d41aacdf307be377a111c20b071e088c1aa836704d60f7c5a143679bfe0d660088b4c86ab382c1ef8de4843337741ef8dd2841b38040088b508417083410583551b9e37141fe8daf0a8a370a106c20b1b92082c6d78355041a37146e78dc3048e08641e343558416372a159cdb51bde377c6f982b11689088e0f38db684173fbc106820b0566088c1aa835907fa0b7a1accde71c16069403b84c11a5a061c00981d1193a2ac421c8613006a144403f81ca86ab01dc27f8e0b1bba379c0d284c10f8e004c6968c0909be3272194c3fd1b790c662c5856486230e340ad430b80222d0a177c41d1171082e105838f1fbd0b761bc832e85af003c58442d59bae00445a042d38762147a167c37906c23f2c197420d841a3f7c7f24223802e37f46ff8fcd1bc10836111820d1bea13fc707420d841a372c6d78dc51b86373c1238580841b3fbc15982cf034a0b4c0c4824704190b4e6f383fd0fb22d0a167cde50652382a159c00f1679065e0dc81968447088c1c78dc88447088c15982cf048e06240d2838f1c0d0b3e1c78de285670e3c7044223871e36ea106c00f1699082e0078b4a83d72d246f5820b03d6381206ec0a701b907ae27f8b4903d6082e0088df883d7380c1bd84311c05079e0088b3c834f32340068b3c82f313241d74177871a07aa0b9c4d70bb105c60088b4e82df116c1a040f582e203d20acc2eb041905565b98bcb034a2d7a0a8c43901f504ae1898212820f0e7c20740a586da0dbc1ce804280c7018c07d4059845e0f6402c80a481d703ac76c84b71bad03ae08380eb05363cea083cde1052e3802075c299052a3c0a04cc7990736) (ReplayFast.packedGroup 6 0x3464485e105a20de45f7421f859a074c20a8077004213542f0853e83a7008407182cd03a60d6c4548171001a115467a88af0772074420c80b9117233ea0e9c3df175d0086166852b03a6087c1478289061a0084611430d83560ac43e38c26851f3a0c04687c71839087e10f81d30ae2032210fc1d30a56087c27182b11036314210fc52b1dda0ac477841d38a56074c10f82cd05120a3c186801f848a0ffc00f430d9a9e0ac46a9428f80ee0b341ad84df0be605c414a846500ea0fa41b18361037e25fc1fd83f90bca0452144ce89069a14d4745421f811a13046a4800d09ea32f20e9c2cd0a5a14ac1ad8541115205c42f984150a9a0e3c2928121060236ac1438289051e08d417082d104820fec1fc8375064e0c340d588af0a32074c2f38dad0c8a18d420d821e8a830b341ad88a902e217cc13c452d859a0d6c45481710be60f7c2708d808a570b34295852d16da15c4578452d8a5a105429fc2d106f22c02296cb8110362bda295c2cd06b622a40b885f309aa2db42a68b2689ab13542a68415166d13562708b2c859b0e3c09a8b5f001e0e3c09a8b5f03ca14fc70d4155890e12b40924135859a003c1c7815500262c642608b33175215c409a42cd83ca06dc1c784d5059a3a8a26ac1e509aa038c006838f19e601dc29685710bc22fb226ac38f03ca06dc5d482cd80ee0b32215c50d033507960f284d500a617cc1c781e516be392c738834d069e0cb20f2c1e50856014c2958541001e0e3c7518c2100431f1c010804e8a83014c21581e50a56003c1c785f31a9a0e3c2ce8ec48a570e3c5b9819115f617cc0c98b3283cb0e3c2158e87071e0792215c42b00a614ac1c783df103631aa295c5f3071e123e1ef84e11b4110ae0c6838f08560b32029c38f091e014c70d838f0f0d014e1ad8171091e0e3c029852b04fe003c764452b871e09fc5e7451f83c605c2247c35b02e20e3c28f80770856123c725451f86b605c40c681e30599144e0ff816d0a190b361c785130a3e0b342958571184114ae1c7852b16be14fe006853e8a570e3c295854101c62fb468783790f4515061c780e3163114ae006838f15f60de41c784b9179a0ae41238bce859b0e3c2f0852b1c36353412282cc8a570e3c29582ed0a7f038c65642ed871e0bb2295c5e10a5a0034295452d871e13840718c848a5717841c7852189c22cca28fc38f1d0e2e1c28f85711861147e1c78e2d001a335c26f84e11abd144e1c78ba91d463bac00680e319e5144671a881b1875141643b88288a07075c47244e788c64002271c81b189d13661ef8cf889af39441a784e71a6d13561c78e4b0ae2304a269c3df1f2912e61c9835e896f015c0ca87c280eb0d8c03a811488ff11fc65242798a0a0c02134c2991e1220dc78641cf806a095c3f78279039e09a222cc2b11d510b1e0df836303d20b1a11bc5790abe08da124c459048a09220b9c5ed02e60d0a0abc27b0b86055a25ac5c90e45048e5ab8b2b02462e7a155c287024104ae1bc866881a700f432180d305d604ac15543b987720d0a253c2b11d85125e14d81ae892b00345ae448b801a2f22244c0c3026607a41c587e888ff004c709447b848a086a239c297035d11ae2928ca288bb075c437845b84b21f0a112ccab00263862077c225033a03bc80a42498492388222ccd31048e354a228c2971f51113e12388cc835316fc0d48fce86a313bc1a8441388d2104a1dcc613077213bc33e440f89c633321bbc02d11b9088e0168786834b003c5ae413589ea2bea02dc0b100b500b60168135002e003c111838f177104d600b81a5005a02542078017026a06961c7800f034a0ddc0c48435848e2ef21ecc00f07b106e60d281b8826b10d4054802d026a005c0078bb71666137c57d8571175106e67e283bd03722aaa1dac4391486095c30983b4886b06942608377802e0dda1f1c483201a0f6e06883e28733020c06b437786ee0e461c78aae86ef00b451642df9b2e137c62f402d815200b416f800f0702091c5d7402d802e0b7c1cc844f08b204d404a81a5001e116c01684df05a610d4483890307b6061c0e880b90c4205c414384650546196c32b8fc507d20dd41bb8391082310f4208402d88a22be422e8171054a00b222ec5411779116e1cc844f08b2069404a845b030e074405c843088b70b7c0078193165d116609a845909be2bf41cc844f086b0de409a80950869116616f819308b1113e22781a505be02540078189048e2f121ccc39905be04d41c08193001e091c58084df166d11660078b3488870ffc3ec4399802e06440d18191001e2e0c27f8b8c85bf005c16f8459073204d40078b93012a2bd426f8b2b07fe0fa40f8844288b3025409a800f172e2e4c228c379086b0a8c1b0817108be0a943ab42df8a1e10d41ff845105be2aba228c43508a2003c1ff8ba108ba2e7a228c00f1735113e04a800f1785112e1f4844388ca05c221ac00f026a2cac21a843f89be2bd221acb7f0a422e6a218c8a902e110ae03b8eea881f003c5e0440d83be1f52202c5b10c320ffc7a540d1811e034426e42c5802e0b121f1c4dd096616da06bc16d01ad00b60b6802c87bb10e43f743db89ea2bfa1eccb95177a0f5e123838082af16bc0ab85b48797107432b43c7801e2e9a1e2c4df16050efe0078b2e875f005c5574399812a003c5cb41bb801e)) (q (ReplayFast.packedGroup 6 0x39020d3c0e10aae0d0c0d381d396b213fc5b141a78aae0d0c1a783b5034e393427f8e7a834f1f6426b8e528307392427f8e6a80f701ec69d410b806605b409f8757085607dc085415982da099c263813f0add03861138d391cb2391c1ff8b5b0fb2396a033c22700ce0e3c5ad8385044e019c1c78b5b02b223d2047c0b1071e0384047416f871e01520acc0e3044e019c1c7825d1cc5019e0b7839502de074c0338159091a154c23f81710306003415d82f4830705c415d849482b305bc190816f03a6019c1468553034e060c0ac820f08ce00342228ca6830700f4061818303d20e2c3f48479092b026c65a4479801a0bd604d8b64834f019c0b781a6851b05bc0338553034e0bd4146847885eb2d5424b8b0a851b0034235416f83a6019c17a828d1c762d5c24a8e39095a05bc71244ad8962003c70980290136390a24ace3b1b66119c1d385551c4a12c441b8ab11c850a3617a81d300ce0a342aa848d02e20d0c25684c9092a003c69884cf1c41132669d84451c9112b614c87d1116d0d0e1668e64851b074c1a1828d03ca3992146c2f500ce0d0c0e983bb051a0c1a1ddc48d00e60954184434385ea019c1a18e2d09623ea42928e1a8687074c17a806706860f0c20c8818868736d41748d1e861305c414c809b02e622742e488a91cd90bd673b80671b7e074c45485571cdd074e1138e5900ce36dc7318d3908ce111472341599a62004c63c406782b2019c1ca8b5702df038c1a140678776019c0ac82cd03a60c2424a800d02de0bd224ac46316b212067ec8b6282df0eec0ac806703a60c2416688b9083201ac0b7825683a70b340e980e309020da4585448188c60034653844518f1074e5b380e303a50cd6005833488ff083c23cc00d05e90cd619a800685eb003c65041d3801a32da08bc03903a5019e1dd80671a76399403dc54d1c91019e0ac807b0aaa0bd408b84f700cd0bd60ac800b015a024a03dc03901c6030c0c1807b08a2045c27b82f4850302b4140842704c603da228c00b0c921402107c20f16a5106e2658486877705641138b5b11ea089c5ad80e3070b003c70b4159870a0eec0ac835d059a0c24146c7ad0802003c1468b58880334c41ff8e14870b05641c28e3b1a6a39142fc8e34870b0eec0ac82cd070a34cc71985f91c4d0f6e2568486877705641138d39044e396473187ad0802397a0acc159077611fc1ed857f1c210f6e30b829708e63ea465043d5892a32aa1c2c52507090eee2a983bb072b0e545ab43bb8a4a150a1d9cca9062700345ad41598626056418343859cee39542a68d4486bb2d5c1a1c00f1c2505660568343074e00cc003815900150d0e1138e371cc638a42288e1686270c4c7328d3b1c920ffc11382e11cad0c4e18983a706860cfc0568179806605b4079808308ea05e2189c22704ba398c73b8e551a8a0ba61d3835c84bb38dc2928e2880ab00e402a81d2831f0d1c17440e189021aa2047c03d03be193c240818f0c221e940938529077501560b6808f04ba03841ea8055076611e426e42c781620172113c2c706c1019e35481e1070a03c41138066858f111c07182c6860f2d740078e18842700f4183831304261d7a175c4c9090e13dc21d42c7820202bc20d404d9c963954729804d1b69040608088ec810f117c163405d922a017404382ea820304042fe42e99f4e117c1ed410186c223e4080841b05d2111c05b838d00220d7c1bc8aef09ea05940abc3f502ae0fca174c35b0bee0ba4030817085d3126c22340f3811e05b43ab84dd028e0b2c154800b05d2031c079449b871a15d4219c75709ba0fbe165823384660aa21edc80507e50bae01b848102da14740c7410182020f920a3c16d00561d5c26e82cb00aa0aa417580808203106c2238361028e0f6c080805d890201721edc147122a002c0438100828f0f442fb40038866000c3324101896204841ce4087806e12041ed85bd02020fbc0a3808680bb01740c741ad835a045220dc8ed0bfa106c47c801106f62d7a20dc41b00222d5c59e81e3088d106e20d83e488b305b451a87ee88370d8420d844682b3023c0b6803b03de0f2402a809d02b2049220dc08f083600240088b5916be146c592441b82da00ec0088b57085607a40df8287052e1d5c2428b6687cb00445ae43c584ce1fba1dcc41d0af50d8600889ac809b17240264327864e1f72052c02301490c9e2fd838501e21aa40f082f985f20f92083c037020e008c1b6430d84a20b4601082cd05a20c340078077005a2f7423181931672004c80083c516410c36007825f059a148c00984eb00ee00b459d8b2309be15c458242d18042126c01082d1001e008412f802d031a0b341ad8bb308c607b41698bad0af60aec20c81cf02e10b46016800f04be2ecc3e18b80857f0ff416e42bb853220da144c35b0c8207fc45b803504b214340b6903502e107665f481d70a0905563ab816d050605520e9c5130c8103f608580cb028a0492014c463106d00860e9802105120b44166802905a613fc04bc00d199100a603b82cd0052007c6a785e10ae2308a014c1b7069a00a429a8ed080530d3422181ab065a00341fc87a3009e22bc255851706ea0aec120855103b2189c15f860d012e03f401442d18512074c147c4591d490a260e98b6d059a087e27f8b7883a70b340e984150a9a01dc01080e3043e) (ReplayFast.packedGroup 6 0x19e0718066824f075c0a0406780ce05b41078591098d019e00d85f300ce049c7dc820f00de116403381591db238dc40d8c3c82b309641aa4149890e13e406b4127841203ce0b6808680cf038c03340c78332106a037c4cb00dd03161ef8eff1036315a043c03309b60204217819a80cf05b4043801b00ce05b40198593027e02740fb80cb028a04940938287018902760b18081013a10aa062c2eb0fa21fba033c16d00ce021e03880c5027e07dc0da40678066006c079845f02da17cc112891508b209641328067055204940638fd704ad019e0b68033028a20ca029c429020d006e071801a80a3089c033402989d23cba013c4690536172441a81bf071614dc0f4833f11e208c40cd401b80a2112400d80270052021c76e80530aae3c12014cf4900a600a2043c02700a2026c070802700a2006c2ab8171034e0b347a784131e99009e028801b004e38b476e813500c63c12013c02706b60144019816d02aa03cc1438086804f006c0288449004e00a62ab8f92804f006c0708179034d006e028801b0136006c12a81d500e601440b88149089205cc01381591aae35d46bc8d6f1af60abc014415985a235746cd8d971b3a0a54435402784aa05c4224802702b208ce4548eda82b30adc0b988a900d73cfc7a18f450b920a6c44e402782e21534168847b1ed5006e0ac81d502920144013801b1aba0b446ab401b804e01440ea8033089201ac6ba8d791ade35ec231801b02a901ae028844903aa009c0a482d11b36365c6ce8297106e117c079402780a20754119802705ce0d44079863d00d50b9e19d844d0b760f22013c341067e10641c582e702b6009c79042e7804e3cb2119c4e1029107562ab805082f3018c028414980a211240708e7d1c5e149471f4063874e0cfc0bc83c280a3075417381d500a2018c7818d5b1dee118c2228ee680c701440ea8063046615b40a48171053a03ac1f783211b2626fc4dd86570226045441a86690f5a128c26283c108210c86200847b064110062c28f3a87df3dfc6c3847b1e5d0c862fc8f1e8467398c1198e2880c7075403182e79cb23e1c77c8d8906423cc2031c1d505ce3c0c0288d5b1c523b641228063043605c2173c1d500a2018c0b883ef0f3e096417386231ad90fbe02881d507de0b9c6c68d911ada361c2e482970b0d0b9e1f7805103aa0b9c0318171053a0fa41ff847b1e3d0fbe0ea82e71b26138479d42e79cc608ce033879f04b207ae3e18e3683ab01440f5814903aa05c44c7861504660b9c6ca80611b3d0b9e23d89868467368c2708f4e83d7052402881d502e20b9c0f5831b04660d7629988348637102c78742e780a205240ea81eb02e20b9c205831b0a4a35ba18dc47b09d10b9e2058f4509c236720f5c615044d07560f581d5131d07ae028814903d605c415d83cb0c010aee0088b8483d701440a481eb0f3e05c412c840b0c463d0c2cf8f4484cf102c0b841eb83d605c41e583190c6107ae0f5826700222f1a133c41d10320a32119cd5d09c23b6a107c16d0066099c3ab41a79f2e36541908f3c82930564031c16d00660144031820f0eae069c093814904650a360088bc883cf224c104803302c608bc4624051922a0164028806703ce3cc41ef8f8483cf245402c805100ce0a340f38d5b09c23b620f3c0eb024235b479d8de108ce0d72028c051122a016411381d5891e0aea028c91500b2089c146805103aa079c18d87c083ab35a42708ee480a30a3448a8059044e01b41f785250236119c14d87c100a2169c08981150b4a18640ea82e7093e170208dcde51a4a046c6ef43ef866a13840f18d2e87733d5c2708da883cf079c6e943a99036301a1c2c011170d0e0e0088bd0860f0044594406780ce3972146c91500b20c1c1468e5d1e6a3e3c77e8d8d06430a5c05d428d82b20c1c1468f491aea3c9c08d8f50851b089c183828d09c2367a146c227051a1aa422f832080b300dc1d5820900b20102183c159051a038448a814708be11f422c8259060e0e0c79884e11b110e0e1c1835d1ad90e0e270823d1b260a5c6ad4307860e03821aec4451e3d0c1e1ae8307130d0d761908355810a0ee419ac01117450c8627083eb083a004459c430789c2368c3e18d5e85773d1c79184050ec50a360058914810b00445d04059810a01640cd426787de049a12ec12f0a12049a112c03709e20ea47fb420f85d6121c277806a834f05b401987570b42049a031c4ed09ee10ec03140e18a62019a03dc0af0e7d019e033838f044e391c1c78b5b1a72396c3ec84031cbd019e03d839500f6038403381a7041e0b341ad82250726196c0b8803903e21142112c2251615083e0d3807b00ce0f5401e835508a1069e07081a700f6083a112cc79194e110c657420f859a07e40e9c00d03a507e665384ff1965069e03d80e100ce069c12e8225012a2d4c70e8e1508021f620d3c07b00ce0f540d3803b0b2a11420d3c1a7167a078c5aa41a7801a07e203dc07b01c60d74070807b00ce069c1ad80e304ba10c401a810903e20cd20d3c0e30aae0c1a03dc20f06ba083c1c1806701c2083c12e81a700f60d6c0b882950ab6092411d425d8686025470d407b8aae01ea107c1a701c2083c71d855702e238e42328d350b1a3902107c0e10aae069c0b88343041e22a4715420f81c2155c28f81a781c2069c71d8e3509fe)))) (q (q (ReplayFast.packedGroup 6 0x82413b8893036a079c2ac81710a960e2c32d83e480b3082413b820703f5011e0238125008e01bc181891500b2045c7c084ab176d01be48a8059008e014e08b805309be0e144b982470316075c63384ab15f5014e0088520808f014c48a804700de3b6478f881b187a2e540048d6d07fe1f64799406f922a031400482730601011e023806d0a160132036c0111725011e023805307be019e0f1815c808f014c023800500ce245400482d70235019e0338dd300d7206c601404780a624540358009000a1654023406b800a014c1ef835900cf12140854053922a016400282271c5238dc2e88e29006e1214266891500b2397407084df1c6e03cc03f82ab025d01360088b9e808f13841ef8d2c804f0384739402181c2393a002c0a90009006e104879f075603b40f740058036014c002802109be1124023804d01c605c403980670136009a033cedd059a3c12013c17300ce01ac1668f49004e3d32035c0c71e79019e7cb82cd1e9d01360028047013a0082023c5570043038c0268053000a00840b8801b008e137c44981a10f3e0964033806b206a3b72035c25905361f1c11e8c4080cf3c5c3e38c6c808f137c03380471ef6314c14e9000808f019c043804718623c4c0bb8f0480cf021c0378f59008f011c62e806118d101360298005004205c408b80e50f3e096473b8e2d053608f471d4021800a014c00d891500b2045c07184df010e0084037829b009a2024629404d90360602010c3a91bb10016002806d00a6013403380730036137c071817104aa008404d8467089205cc03582d109ce31146248027185501ae03582691db501ae0b9852500d500860c68141013600840ac406d81c6014c026844900ce05c4246807304aa052407d809b00d903ee0b881491c5e0eec712406d82e212c40aa40678aae01360298067000a006c02680e50f3e05c412c806d02560a7407584df01f6049c11e8ed8824f049c0b58c3c825701b40338053009a05c444981a101ca006c095861509be0d740a2859f1e1905162cf87c718c504ae0338053009a05c43cf825901ca102c7a286231e1d01b6026879f04b203940368e6303d638a2036c06700a601343cf825902e20394036861502e2051481a8e2480db39bc32b86150be90136071805300ce001400d804d00da0a740b880fb09be05e477b812b185d05e609381e31879049e22e90011e5d03ee7bf900109ea316a036c04d00ce014c00d806d02e203ec093835d1e11049e18882ba81f7137c07d80470816317a07dc3110a4a206c61f406d800a019c0298171063601b41bd81e31e8901b62058f9a809b014c0264067922a016400d800900a6038c026806700da245400480e301f6049c0bc80eb1db23f0c77f417981c6180c14c8fc302bb00445c6412781f60a6c0ae8127187a3f0c62b415d9036149413e40fb8432206c60182ad1f863022036c91500b2019c036812718960ab4090406780ce03ec2338179033203ac0ae41998b3e18020bcc467053605e40cc8f39004a31620ccc837076e3cd20bcc29b0b3e20240088b0281f70b5407d80eb1012301207dc01116862bb4038c2971011019e033806d8bde3c0a033c20d00ce03ac4048c5a80cf00445d18b0506ca2022026c2271c6e36dc0f18e28800b014c00d804d000a155c03380e302e2137c0368233053622a44048c3e80db05c40368ee901360b42033c053000a01342ab80671ed63cb406082d080cf05c403388a91e89019e0f18ef4800b038c03380530036013400284df01f608243cf817104b205e481a8ed91db601c41e58ee282f300140b8889303421e7c12c816b02f21f1c61e4179808e18542cf8c4882d70a6c11e40fb8036014c026800509be019c07d81711dd20d74773415d9dfa20dc78040fb82e201b47908f1f008e0184622406d90320a6c23381150832057422d80fa800b02cc48a80e300b2001422b8ee6800b019c002817900da119c08a881902ba1064263406d88ce01b40cc8115022620643e08fc3093e10f426184070c7e19dc0b582e509e506662338fb9106e3caa0bccb45002237a2033cf6100222eca026c0530036013426f806700e612340bc8e351caa0a247244179889209540bc8e251c660c247174179889205c40a484b1013605560a48173113a22a473685c91cd105264548e6e80cf0f0c20c8db510323952026c149009a1854033414981ca019e1138e46809b014c72a804d1c6238a42cf8db0809b014c72a84b1009a1234033879f02e209640f581458b3e1f0c7214067844e397441b8e60809b014c48a8059009a393a031c0591229014e07180670036014c26f8063013a051479e8f230ae231020a2c2cd1e0a3e5c063c45d18b902761a18e3a80c7018c029406f870a3be2029c03302da014c104809c80a7006c1078053018e17cc037814880a7019c0298125930e3cc2043c3831f0d014e00d8033041e11d42f9816d044a04fc2c9808703ee032c0a28125050e055402984c682ab1f4422c4117844e3962033c01b09be045c0334141989615c47a24067803600cc033844909be02cc128816d041e10ac031845f050607a40aa8487050e13e406b838b028205e41b18f3f0fd23d0a0bcc3631e890506224818d028200840ac8179106e0b7c22e8f0882f3318c22e8f0c82b33c3c40d8c64828305040ad8e690fd239b20a0c3631cdd) (q (ReplayFast.packedGroup 6 0x38a4031851e8097012c44981a100360d6c0f38171009a06241238066809b078c2fe404b803a006c025835b005205c40808011171609fc5ea404b80360d6c002801d005205c4080838d00220d8c22f815709be012c5c4818f1701012e13f8295037a075c580402980c6001200ec01d000a0e3c0148f3b1e7201340728f351c6e006c1ad8055006a07fc1ad817108d2071c320402980960134072801d00360d6c02780290009013600280af003a00141c7804d1db23ccc5ca8053800a0e3c71b81ab09561f1c61e84df04e50136026801d00a6180c449820902c608bc00d835b03ce05c400e833508d20a6c0de81d704fa21e47df404d80360d6c00e805702e2013419a40578036007424d8fae80a7089c44981a1003a38f47218b5706962adc720404f82e201362348fa71f5d012e19a801d81c60072014c0e500360d6c0b7401d800a02bc02580290f3e096400e801b06b6079c0b8823d0532014a025c01b00520d6c0f3851e808f0e3c26f804d1ab500a600d801d06b600141c78029008e3c0c2708d5b09be30bc7738379200219a422f843302e1011e0148005003a14941c7881b09c2316c26f8d928053006c00e835b00961384023817100520a6423480610cd216947e181131dde0de410b404789c200a40238eef1ac6137c6198b8b0692013a023c30709be03cc0f48047186e05dc77940299ad2137c014404b80360d6c28f801b003a001402e804b052e015c26f87df01e5015e14b84e100ae369c0f4824702be067a025cff902120f8402c8f770166137c0258c7280bb126c00d405987720e347d384e106be117c6c28379028e2ff2029c3df1e3901362ce8b82808f0e343f440299e3630e40bb8ef4803b001405780e300360d6c00e879f04b2079c0b880bf0479007600d835b000a0e3c11388ef1cc2398c7148029003a05c2014c2970969007600280e109be0e3c731871901e5006e00d804701c600140578005003600740148053009a05c2029c00500c60072026c38f0b3201347868a5b0b2e3c1c78582471052113c7e1856705b2096c24e828b0351013614a8fc30476091403f84df1b3100a6002801b071e395c73680531cce224c0d08e49057a39aa00ec005015e001400d80290036001400e80e50f3e224c12c81a1009a130411c82471e16366426f8058809b0e3c7358e571cda399c55b83471c9100760718005071e006c02983df003600141c7801d003600141c7805300ba137c1c7804d052e02ec59880111b0d01361c7804c80bb006c002838f00a601667ce807118c101361468f7e8037001415a8005015e013402c8005071e038c02e806f0036021479c401b871e181c1c7801b00e601ac79a80eb103601b441b406b8136092c035829b1012021c26f827c813706240d0819b03d213cc1854087802207d2035cd2509be01aa039c3351e7501be02c83df009b0014057804c80db117c3548c3c809b00141c7806d009a3cda036c0e300b2001402e838f00da057477f406d83c61384696881b09be302202cc01b000a0e3c11380731cba398407080ab07a2398c02c806d01c638a2036c5c9052e015c2d181e9115a08da031cb77201a120c0b683e3085a1094068832280b3089c72f4053844e395a023c00500530e3c014401d85763bda00dc01b00c500160238557000a027400e82cd17323d2c02c826b1e8d00762698f3c800b011c0298005003a011c071806d05a201bc7708b7f07fa1f6476f406f808e001400e806d05a201dc2b8808709be01bc57a83fd0fb2310a043c047000a007403682d1080a0b82036c0e30aae01b43128eda80db155c03684ff1e8101b603b84150a9a366426f881b18c10076023805300da001402380e305a23b5c0368047000a0b442ab8f291726144445481710be635ac30c824b003901be40d8c4680db011c2ab8f21000a011c2ab83df1ed1001600280470aae01b40c18077115205c403784df010d01be023844901c20d3c5b087d91cf101b6023800500da155c4548171006602b4003806f0012021e079820503ee00cc0b6813f01f901be0238449004101b602385571c9101667b182cd1e45014e04d84390789011e07180a900da014c0238f3100b2224c0d08f4d1e463d2c15e8f46808f014c03680471c5a224c0d082c91e29016630a8052808f01bc0298893034201b4023808700b20012043c2c90f8e31aa02cc1e300b205c2037c05300da011c72c8e65000a392c03781e300b236ea037cc1306f21c4c738405380da0494036811700a63e145db82b11f01014e029806d808e01bc0368615010e3cbc79b8f1f07fa031c2254087810e099c063c20904ee224c3cf803302da0204044822f071615d412e40879e423d0c1828f4080db01bc0368f371e3e0ff41968353172901b6037808700da3c9c2858f5480db0dec036408780de011c0144073844e38da037c04700e605c4043846500de031c0768eff1fb23b9a076c465052a044c151865b0cae0fa424f843d052a045413f81bf15661792063c4651cbe3f647234087808e01cc0b8806f1cae3bdc14a8fc31ef901ce0378073010e03161ef8efe810f01cc0908301018a0a1c11f82e304e501ce7238e5f103e3f6420c845f0fde05b41ab900680df011c039826703ce01cc03783df00222ebc1bd8bd480ff3f0c4048c6080e701bc02383df00222f12037c047044e) (ReplayFast.packedGroup 6 0x400c8009014619240144039871e001c00180390002011e025809c8073000c0038039008d012e025800d09d632aa025c4eb16b9011e235800d16aa1f0c12c80468073000c0038039059a012c0068be109ce329a025caef09ce2d6201cc00700720f5406181f303fa04cc0ef81c10502032a01cc003000e0f54061813303d20e2c01c800d073e1fa424a403996c21fa417a40038006154c003c0070c12001c02c800d0096000c0038039009a01b45c1845d0be62be2025c003000e016c01c804d009605c4006846900d62e0a01cc06700b6001c001806300ae01b40d8800d15f2017401c81c500aa2e9202ec17108d202dc0a8805c80db00342708b2e80d70a5c03a406780ae001c033800d0a4a2e0a033c003000e016c026806300d600e40b880670d3a096481a406b838a019e24c846300d5018e02d80070095016e001800700b61494026405b800e17fc003805a80af001c001804d801a2efa003c007009a000c02b806319da33841c784eb19c5018e1c78ce300c601b466e80a318fa0ffc1c782e119c5018e40d8be680af001c1c78003009a333c6768ce300ae33840368cdd00c6001c0268ccf000633b402b8ce1071e33742738ce280c72f9c2f085f918f9015e676800119ce12241288cea809b001c02b806e800f001c292804d000e000c0f184e1193e322c2f9881b17e101360038003009a1494186848a809b001c001804d0a4a0004039404d88e601341c785890a9a003440d8b3b04da2c12026c525001a2eca003c003000e01341c7800100c6019c688406389b20e3c0318cd7082a336a031c38f00c60f7c689406382660e2c06181e900f212241288d191342018a03cc4151a39018614c8467103206b411e400780c2001a039c00d17b101861c780610232018422984150c390186001806080c70c04170824104860fec1fc853b0a7a17a42bb406180e60034000806108462f52030c061084615a2030c1330716030c0f483df06020904121853b0a7a17a42a8854f17b612242e585cd00c20b841fd83f9074204dc0bd807880c309445d8400380c2000c30440618006018c001806100df0e3c22040618006015e33584ff00ad000e001806100b232a2030c0030626000c00683df1779000e054838f000606dc030806f00fe0794684407f83f20136186804c80df0184001806f071e32b4689807f10e200242708c8480ff0e3c65685490a0901be03081f900c2000c037887100120e5c180406f80de105440d8bee80df076467c406799ee105468d4061871e000c0db806700de0794030406f83a6000c0338007861a0034003406780de019c1764073871e0f7c0068bce80df074c033c00d00ce21c4004821d0601019e00081b7008e09644148bd50a062c02023c0ef033d000e023800300ce01b603b8cdc80cf003403b8b92808f000c30480030b5a011c031ccdd19ca2c441a6838f19c614d46744047871e1104033804702e2018c71e8e3516ae14e4720406391c207f405c81d103e6077c06582631156067202bc00d173d011e45481528053029c01040038152000c2a183b30052011c63c85e117c2019c6558ca7071e32b415f8cb2808f0e3c033809d008e11540b8800d16ba2d64027c4650901011e03388fb0bc200345ae8aef16b209d45b04029871e02cc0708029195a329c1cf8cab196211540b884651fb232ca014c02904021a743738259047a0a1c0e4822b02c501160708d40805302cc00cc0e10bb9000e001802904f1000e00180450052030c0f981fd07460acc80880930016077400c40458052000c1c78045008e31fc6428415191101361c78d0d19e210546844047871e0c3458b8cf11a12110c6854045800600a418082450089001e1c78007174d0116006830d1661001e5e084151789000e014800300a60bea001c0570052013c17d800300da0bec022804d05f601141298271000d011667f801f1629001e2018245001a0ae410a80471775000e0368245000601145f54003819200bc00680070572000c02e845f02ad013e17d804f00da0de41d68142809f013c2e780a080a700f42b140478726215a014c04700a600a403780b5001221c4031406f808e014c0be8029805217840378a77082a1784081406f8bc20b340338c5c80db2ed40068cfc80d7003402ec7491775014e023805300ba12bc30f84150251018e12882d1095101760be8053808e014c02e806300ce0c5c678406380c6019e15980c30746404406181f303fa00f409f84bc80c7018c68484151a19018e031800d1789018e20a8061801a2f0202ec05d19fa108c681405d8096016e211804c80a70c34023805300af059c677405386b6014c0b888e10402015c02cc3df1a05015e006805584ea2eea029c05319fe11947ec8d0280a70de400682a3176d013e02d812d02e1011e023838f018a0e3c0968cfd025a0e3c025c00d1769011e0258046809b00345de404b871e0b3c1ef8f5e808f0e3c0be838f00531784540401d800a02dc00dc005015e038c002838f0052006c5ca8005071e00a400d8ed900a63cca00dc0290c0600a41ce801b112606843e380c909be0044091401b800a00a400d801d073a011c26f815702ca3eba023cfaf04fa05dc3e38b9303563c92014c04b000a007400d838f009a00a477382cf185e011c77d402980360d6c00e80290a3d01361ad8005071e))) (q (q (ReplayFast.packedGroup 6 0xb4c00c8e20819b0e3c05ac0111d6d029e1c7900a80f301e475080b51d7e1f645b8407d91ca001a03ccebd071e029a018c019004b089c70b4007819a330c0128cc1197a32ec0188ccd01a603541fe8cbf00fa332c003837b198d00c665e80d5197e0334661802506ce3302012c03117c632ec01c8cbd00f200ec01e8c8f004a32e2018c03100f232f206ac0d3019a13fc6614079819a330c03c8c7b07fe052a03ccb0d00f200041368be30072006465c81d7115e3312069c00305fd0346201836306660cb2066c38f0199033e1c780cb00060332065c02d0071031e14a862c818b0ba401040c39d3e0b4c65e40c187c2001203cc011197d00ae019816d005601e205ec0e11c3d02ee05d84a507e502ee1f983f50976076a014c02d012a00a471540b587fa3b0a056c3fd1d1502160028e108053005c01680bb00522372027c029005a063405a8599015a0d6c72c80771cbe3f6422f8465010a05c2014c02d00720b4c014802d11d200b401c82cd06b60b4c00780bd009e05c205ec02d031a021422f8480805300b403b8028817700b41b840b5805a00e416988dc8167098406f40af80222dd2056ce47005a3d8204fce5b005a3e3204bc20308de11c2047c4b70105021e149836e8033006404380c10005021e0268e8f009a021c74d838f09fe3a52043cfe3009b0134043808f00e6025c124803509c9021e026808f00e6021c04bc09f012e003465e85391989027e039821f16d9021e02680a9011e00d426f80c9013e021c2b8828e813f105c272408f809a023c2aa8423012d023e2118b78810f129c75f4073871e0b3475e404d809a01cc757803d010d01ce0268073002a330401a84e5048e3b0a039c03d09ca0044469404d818600640268073011e3a7a04cc3fd1d6d023e00c804d00e6026425c808e81330de460f80990fb901ce039856d071a0d6c04f817106320d8c1af8ea3147228f47628375068e1d8c20f8338813f02b40b2808481330a7c75b404d809a3ad47538ed30032027c7638015198e00d42b18d5105e61eb42058099184a0fdc1878dcc813f19941168ecc809b0064026809f1d76118c3a4808e813f0c4405b404d81663ac474f80af00f6027c167845f048a307c3a4804d1a9502ce484807382ca01ea00cc01b00e6006474980b3016a3a745b5838f1d1e01dc0068cbb012202ec17b8571183502ee7478e95080a002c47581f11b8502d6747838f1d2a118c2fc8d4705ee400460d40b3803601cc7f140a78d7e3aba039c01900e60b4400d8b71001a330401a84e5048e0b4400d8ec280e7006c03980da8143278465f40998316074411d82870c42032a039c01b003201cc06180991d5e352c1228e9f013f027c272802f183d026604c80a11a9209140c581d104760a1c3108490814305dc00880a1005e0e2427240a197ea091406784e4813300445b840738036006403980991d6a3b047638ea705e606c46124099803602647578e9f1d62027c0d88c1e813f09d4047c08f197d026600d8a310036026400881b116e5026600d809902ee238a04cc01b0d7d01ce00d80c30036006405380731d5e023c65f874906d2035422f8ebb044205c2047c035010f13941238eb680e700445b8860f16d9006600d80191fc202d4748404d89ea32fa00cc01b009a02cc00d8087009a026400c80731a963ac475d808f08f6371a039c0d1011e034c0e8818b048a01ca04cc01b0846021c75b842300360c9c026803d0022026404f817f049202f204fc01b16e5026604c8ed50492086c1638dce81333b2c6a6847b01763724143840c810f013400d842301ae3adc04380f51d91021e0088b7d16e60b1c20b821b167d01ce00a8c7a809b006c026803d0ac6021a026c01b007a01cc39780c50132027c27b83a301d2117c1f483f707d610640538105009a0362039c01b0142030c06380d7064e02fc03b80611fca01cc06dceb900222dea039c07302da0e2c126806e81af0444066c291197d028600d832701420e9c3dd80e906e6117c1f58419067a0d141958ead1d4e3aac2e485a7053201cc6e24019819a0064068c015198503360868eb08197005466340c794623a7a062c4232015030e5278eb4817f3aec05bc01116f902d62ab82c281670e3c055cb73001a155c661404d809a03da04cc2b30131028600d809f8846027604b8b78810f108c6a94083874a0ebc041850f010e01dc174809d001e2bd40518b2a813b06441cd4083874a0e6c2878087005a003c03b8ba3172e17e43678b2b06f210fa015c02b11221adc04187b8810f021c1d7409b81c22432044c037020e11b41e740818aaa0202043c38f14590216152875704410206009800f160d01fe00b83be80f305b444883b1073101d61d3807380760db41be80d680df00d4044809f010101b60098b1080d70de40644067871e033202dc00100b5019600b84fc80c7005c18a405d801e2e4202dc01307990166009800f1645015e05682a680ab0e3c04e404d8036093a025c0e30005011e0028e1a803b0074001401b8036000a002c005000500e601c8003070d00e6009800301b5001e1f384a108320bf2001c00706c2000a003c003008e000c00383df0071011e0038011162100e60088b1e803301940964007802a000e00383b3000e0e541c780070006011c01c8007003200c41cf8ca701c2002432440198062) (ReplayFast.packedGroup 6 0x3acc1c787d916dd01461c78029002219941fb808f013e1f645df404d9c2e398c4518e60802b023c5df4011803a111c00b801d009a034c014803f002217ac00a824500e2001c0528af0809b00740484029871e00740268051009a019c01d8039056a05c4021838f0156010c051802880cf019c0268039003a16641c78e1701260de4035404d803a019c045802d0b320e3c02680930222033a045c043003a00b4741803b1b8a012413f8e8e80cf022c033808b003a02ba052c4f5164d022e01d801d005a02c4064802d003a01241c7808b09ea02a4052408b819e00b400e8049011609fc00a808c816305c40b08bfe815f0e3c46c40ab81061082054c043071e09fc31540a580923a3c6a38e9103662daa04dc297012f3f0c024409380f20ad401f408b8086022a048c04304510236021838f016a3b62028c4611c8d010e00c801700a2023402183d70031010e1c78042811b0e4400c407f91ba0062037c25f0a450146033801880671fbc3ab8033086e0f6a01ec051007a018602a806e807b01142b1803c80a3009c1c7803d003201440078bc1026a2e62028c045007a01442b180538a1e0062028c045004e006401683ff0ac6003c5cb87ad174500f604d8018804f011401e803900a20e3c0628026807b00f4193806080872d1c00c403d808a010c1c7803d00a603e403f8ce280a70c9400c40438032011402a8053021d002e193800b00850206009831d003101fe009801880df012c5ca40618016008a01ec03d0ac6011202ac0170031012e00780188037106400d404580320114016804b001e01540408b33167613ac598405580fe0062025c019001e005c1c78b2e8033012c00c403182da080c078806e8033015400a8007011a00c400c807900c20d9c01f408d8062015400c826700f100c6018890900a901f661285f31aa1018602a83310a0e023202ac01900f2018403e817111520152044c03b007d01f600c805500c201e401d84eb007d018602a801900fa01e2018c38f00aa00445b68011002a001c5ba803102d2006403c871306f207845784031871e00c202cc0a900c1013605482ce808702a404940238152024200cc0190096008c48480ab1d61008e021802305b602a4025804300460164024804d071e02241f883f7065e0cb41b985c7012e07440c38ff506fd025e3cc803d03960be40e64089808610940114059815213dc1f983f5081209ea021c47709a21efa011c0a9009600f40bf83cf01120294011846d008600e4109879907a6171429781d10316061c0258049048e012c07f8416809b012c0248e15007a0164747401981820f8402680190002025c06b404d87c206dc01c8097009a0092046c3e1015d016612384e4807f02dc02c8c291d5a00fc71140599d5a02c405f403f9d763a7401f807906f2023201fcebb1d3a00fc00080191d1a075c02c8dd1018e06f202cc07500b102c61c78ecb05c202a41c78ecb07fe355426f8058815f0014018405980b2103a027c017009d029e0dc808280b3032c02c40a38bc6020a00dc01b039d01360268039014601e4054809105a602f400485711819028e2aa8038809b3a3c5b6804d1c2902860028e16804300e41698020809b0cc4741804d001a030a046c2d105820d7a03ec38f059a3a5203bc07b1d3d015e354845f00ee028c2228d4a803f371c00f8eba80ab012470b8e91048e013405980a0807701541c7803b0446015c03e8629005a02345ac8b5d076a2d947e282870eae117c800844515de17cc592408d801e00ea02bc03b005a0e6a01dc055071e0cc402b803b1d2a3a3c74b8b6b0fb20ff474d407d8196015c02a833100760b0a02ac05700aa0ddc00fc01f1d21015602b80171462005c02b807d00aa02bc2be83730e2501f602b8fe080ab01e402a807d007617cc046809d097e40345bb827b0966005413785bd000d02362f9803b08be120c0248fd9009203446a6407d946200ea03dcfd90091015601d8055183a01ec04e8c2080f700541f1800680ab015403c406b8e26387202ac03b0092015470a8e1d00d61c4a02ac24705e6062c0e881d701723a0a01dc07b014e02c402a8049007601e4039807d16da0ff405d403b80f6029c02484850afa155c293803b0071015603d80a700920154266857d0aae07041b9842700720d04123834503120cac046405580f6029c024807905a2035427f805481ab01ec0538e1481772db416e8af0816317cc03d80a70b2a0e3c31d8073023a094c13882490f560b8404640a7871e001204cc53f178901ee00f8057800a006c241807a803f385c74f801f1d6202c42b9900d090601e41fb82dd183e17cc05380bb00770a847e1401f9d3e007c03c803b0132052a00fceb71d3e0ff416e8c1f0be6352c00f8b6e806700cc02b40d3871e3f8a066c0831db502d60418e90813b142c024408b871e18e203ec00d076a001a024cb79019a2de40248ed100fa01e400080b480fb3aa47648b7900223adc2b888a9184e022c6e74049a0123adc024807916f200342ab8006809301245bc80a71d920034003846500fa309c1f484f50c7501f618f809d1d161f1c71040499b9e388404e8e8b20123adc0458c2703ae012403e408b871e3b2475485f30c760b82024c03301a607a4462808b013a3a2c71081d7037a0a1c024813100ad034e04e8e8b0a2a388204ec09d2016)) (q (ReplayFast.packedGroup 6 0x600e80010007004400280031c2a011c01c8009001601e401b88d88017004400280471b5e119403d4009802200140018e150072002403c800b06e61eec02080248017004402380050aba0122004c0110006001401d8e23008e3854231807a8007000c0088786800723a40018039006e06941ad800902e2102c01f4009801200e400b802b00290026003835b0106002414a8171052e003c01d8b668013001c1ad8009014605c2004c227002a001c0418039047a003c12c825f07ba2d92003c0070032002400683c70042002c00a400d8042005400380190026002402585551625002e00588a90012001c00c800f00a1002e0118007003200242498021002a001c005855502e2007c00c800d005a3f0c414828704b20044019400d800e006400488e88017004400480070032002c0068e4b1b6a394c71a85f3004e39240278e5508c6006c7ea80148037004400380190012394c0138e491c6a013c72a825f00720b4c727801b0af5009e00380190072005c03a8014801b003400fc00900a6001a006c0070032002c011801f001a05c200fc0070032000c2f982d100ea007a011c009000e07b400c402180aa001a005c009000e006400b800f002a002c010801f05a22e4a00fc009000e0f1c00c400d8aaa000a004c011001a001c00c801f004e019c5cc8b9d00522e5c2fc84e708c6011457a87490012008c5884029803201b40088055002a00dc5cc40278022001c00680270072007c113801500462d845af80e100122bbc014855d16c500a601c800d06e60de43dd8b5c804f006400f8029004e00240c98044804f007c014802f007a007c00c8029005a009c2f980350062010c1fe8bc5054605c2021c01102e22f443348bc0806300a42f98019005a0dcc0f0802f006100d600c802d005e0cbc1b981e1006301a402181cc804f00440178019005a009c2f98009006200d406e83f704220cbc1b98086806b0064016823f02ea062c0e88662806300442f9802f029a053c331805f010d00a60088019003e00a45e680170022006457d803104162f02018c2cd02ee0052014c02900aa005400c8031084600dc142403189fe2f12014c01900060d6c27f8098803f006401a802d005200c400f801300aa00541698aeb09ce2c8a00fc019003e013401440318052007c00c8031009b0b340014031806a0064017856306b6004c018801505a622a40308b0680630d6c20581710be600c4583402980520064073805b003100a60148018806b006401c802985a6000a00fc01f00aa005200fc01905a60e92006c04b000f004400383710109001e008800700220014000800f002200d4006801f000a00040168af3170a139c5c8400d8022003400280630001003601a8029006e0032014c011005100de01b83a70c360d14195837306d60f0a01fc8a9002900a600280010652004400280130001007e008801f000a000401481931dad00a60088005000200d400f802902760d145218002803f007c00880050376000200fc03504da00440028001005a017400880050002003c00f8b84806b004401a4029802200a401ac03f170d00a60088005000200b402e800d005200d4008800505e2000201fc011000a003c0004035806a0044002800104da06ea01ac3ff07da01fa014c011000a00040148f0d019a01bc7e28d5d05320182014c0291dc60b442fc80151ace102c03040298022001400082ef0bf2005400982d11aae13d4667400d8022001e00281a30001000e00b80148003000c00a8019000208a2001c0190002000c003803b007e007c03c8e83009a2da400680350f45007e0ad88b9066e13ac00a40018006000400f806509f601e2000c01f00ae00a400f80591836075c00088e51d3101660e182c28053001c0148297011100a600f8001000e202411d824500fa06bc02b40038022001c00c8e871d2a007c01d8073000200fc763829708e6000a003c0110032001c7438e951b92007c14a807300023b1c0d78003837a000c0eb81c31841001e003801900b23a3c7408dc30052119c0de8fd907d2075c1ff8113042e169202cc01f000e006402c81711b8200040148dcd08e6000c40481c317fd016602c800780d601e40388e8f00323a0400f80011d3201247ec83fd08be04e40748007183501c600c807100ee3a0c056809d00ff0b8400a4077852a025a038c06b1b8a277c4ed813d07fa0122035c35b02e222a400f406580f21194231808902e1015e2ab8002800f140c003403586e61eec001401f802a007c04e8a30803f004425f40158022015c00280351d0a02d40088065000a00d402b8e8500fe00540408071052a007a032c011000a0054040803500ae3a14404807e80af0f6446e4015802a237402b8015005a023c032405780d600560088015000a01da00ac011000a005403c8e9f00ae3ac200ac015058902060088005023e307a03bceb100ee118c232801e80ff0044050401580d6003c04a801480d700d403140618be605c201ac0610032020403f803509ca012c21a406796ae00b45d1405180222ea2026c0191d11010e165866280530a5c14d8dc28007000c003401180220074021838f00523a14021838f062900a6008801d00520e3c0268f61011e3a7a026c011003a0234014838f00a20134033808f1f22029c04f406781363aea028c011003a19941fb838f00a2) (ReplayFast.packedGroup 1 0xc0028001000e00241c0800b030a065c11e400b8006000400280070702065411a81be8013000400183bd000d00160008083000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26421 : (runProg 6 (evenMask 217) (s26421,get4 s26421 0) p26421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h75 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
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
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s26421 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1187,(R Z6338 u122 122),Z1187,Z1187⟩,⟨Z2146,Z6934,Z2146,Z2146⟩,⟨Z3394,Z7460,Z3394,Z3394⟩⟩,⟨⟨(R Z347 u67 67),Z5712,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z6512 u89 89) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2339,Z7044,Z2339,Z2339⟩,⟨Z4755,(R Z7567 u89 89),Z4755,Z4755⟩⟩,⟨⟨Z591,(R Z5942 u122 122),Z591,Z591⟩,⟨(R u32 Z1633 32),(R (R Z6728 u68 68) u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2482 112),(R Z7139 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z5062,Z7658,Z5062,Z5062⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6120,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u118 Z1958 118),(R (R Z6819 u68 68) u98 98),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3044,(R (R Z7254 u98 98) u122 122),Z3044,Z3044⟩,⟨Z5267,(R Z7776 u116 116),Z5267,Z5267⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5561,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R u32 Z1221 32),(R (R Z6390 u82 82) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2214 u11 11),Z6964,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3463,(R (R Z7498 u82 82) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z403,Z5748,Z403,Z403⟩,⟨Z1502,(R (R Z6560 u98 98) u122 122),Z1502,Z1502⟩,⟨(R u48 Z2362 48),(R Z7082 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z4849,(R Z7589 u98 98),Z4849,Z4849⟩⟩,⟨⟨Z660,(R (R Z5990 u68 68) u98 98),Z660,Z660⟩,⟨(R u96 Z1656 96),(R Z6746 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2774 118),Z7189,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z5097,(R (R Z7689 u89 89) u98 98),Z5097,Z5097⟩⟩,⟨⟨Z989,Z6161,Z989,Z989⟩,⟨Z2009,(R (R Z6837 u68 68) u89 89),Z2009,Z2009⟩,⟨Z3121,(R Z7275 u122 122),Z3121,Z3121⟩,⟨Z5336,(R (R Z7820 u116 116) u122 122),Z5336,Z5336⟩⟩⟩,⟨⟨⟨Z261,Z5597,Z261,Z261⟩,⟨Z1309,(R Z6428 u116 116),Z1309,Z1309⟩,⟨(R u48 Z2248 48),(R Z6985 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3710,(R (R (R Z7519 u82 82) u89 89) u122 122),Z3710,Z3710⟩⟩,⟨⟨Z486,Z5791,Z486,Z486⟩,⟨(R u32 Z1533 32),(R Z6620 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),Z7099,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z4903,Z7608,Z4903,Z4903⟩⟩,⟨⟨Z697,Z6032,Z697,Z697⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6781 u68 68),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2822,(R Z7211 u82 82),Z2822,Z2822⟩,⟨Z5146,(R (R Z7709 u89 89) u122 122),Z5146,Z5146⟩⟩,⟨⟨Z1070,Z6200,Z1070,Z1070⟩,⟨(R u48 Z2032 48),(R Z6856 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3184 u54 54),Z7411,(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5374⟩⟩,⟨⟨⟨Z294,Z5647,Z294,Z294⟩,⟨(R Z1385 u11 11),Z6468,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2310,(R Z7013 u122 122),Z2310,Z2310⟩,⟨Z3859,(R Z7537 u82 82),Z3859,Z3859⟩⟩,⟨⟨(R u75 Z539 75),Z5847,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1578 32),Z6696,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2461 48),(R Z7120 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z5002,(R (R Z7640 u89 89) u122 122),Z5002,Z5002⟩⟩,⟨⟨Z739,Z6088,Z739,Z739⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6802 u68 68) u82 82),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2962,(R Z7232 u116 116),Z2962,Z2962⟩,⟨Z5211,(R Z7740 u98 98),Z5211,Z5211⟩⟩,⟨⟨(R u118 Z1131 118),Z6300,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2083,(R Z6887 u82 82),Z2083,Z2083⟩,⟨Z3264,(R Z7435 u89 89),Z3264,Z3264⟩,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5526,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,(R Z6352 u82 82),Z1193,Z1193⟩,⟨Z2166,(R Z6943 u122 122),Z2166,Z2166⟩,⟨Z3433,(R Z7471 u122 122),Z3433,Z3433⟩⟩,⟨⟨(R Z352 u67 67),Z5727,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1471,(R Z6530 u89 89),Z1471,Z1471⟩,⟨Z2343,(R Z7050 u122 122),Z2343,Z2343⟩,⟨Z4763,(R Z7572 u116 116),Z4763,Z4763⟩⟩,⟨⟨Z618,(R Z5956 u68 68),Z618,Z618⟩,⟨(R u96 Z1644 96),(R Z6733 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),Z7145,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z5067,Z7663,Z5067,Z5067⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6130 u98 98),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1972 u98 98),(R (R Z6823 u68 68) u116 116),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z3050 u115 115),Z7258,(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z5291,(R Z7783 u116 116),Z5291,Z5291⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z5565,(R (R Z167 u2 2) u132 132),(R (R Z167 u2 2) u132 132)⟩,⟨(R u96 Z1236 96),(R Z6400 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u75 Z2225 75),Z6970,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3534,(R Z7503 u82 82),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z437 65),Z5760,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1514 u89 89),Z6574,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2376 112),(R Z7086 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z4858,(R (R Z7594 u98 98) u122 122),Z4858,Z4858⟩⟩,⟨⟨Z667,(R Z6000 u68 68),Z667,Z667⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6752 u68 68),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u118 (R u114 Z2778 114) 118),Z7195,(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,⟨Z5116,(R (R (R Z7694 u89 89) u98 98) u122 122),Z5116,Z5116⟩⟩,⟨⟨Z1002,(R Z6178 u82 82),Z1002,Z1002⟩,⟨Z2018,(R (R Z6841 u68 68) u98 98),Z2018,Z2018⟩,⟨Z3134,Z7289,Z3134,Z3134⟩,Z5343⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5603,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1317,Z6444,Z1317,Z1317⟩,⟨(R u48 Z2261 48),(R Z6990 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3735,(R (R Z7523 u82 82) u98 98),Z3735,Z3735⟩⟩,⟨⟨Z497,Z5816,Z497,Z497⟩,⟨(R u96 Z1547 96),Z6640,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),(R Z7104 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4914,(R Z7615 u122 122),Z4914,Z4914⟩⟩,⟨⟨Z705,Z6050,Z705,Z705⟩,⟨Z1822,(R Z6785 u68 68),Z1822,Z1822⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7217 u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z5160,(R Z7714 u89 89),Z5160,Z5160⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6208,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u48 Z2047 48),(R Z6862 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3222,Z7416,Z3222,Z3222⟩,Z5381⟩⟩,⟨⟨⟨Z298,Z5658,Z298,Z298⟩,⟨(R Z1408 u89 89),(R Z6484 u122 122),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2315,Z7018,Z2315,Z2315⟩,⟨Z3874,(R Z7542 u82 82),Z3874,Z3874⟩⟩,⟨⟨(R u75 Z545 75),Z5857,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1599 96),Z6712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2468 48),(R (R Z7125 u89 89) u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z5016,(R Z7644 u98 98),Z5016,Z5016⟩⟩,⟨⟨Z748,(R Z6092 u122 122),Z748,Z748⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6806 u68 68),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7237,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z5237,(R (R Z7745 u98 98) u122 122),Z5237,Z5237⟩⟩,⟨⟨Z1148,(R Z6308 u89 89),Z1148,Z1148⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6891 u98 98),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7444 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5538,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1198,(R (R Z6364 u82 82) u98 98),Z1198,Z1198⟩,⟨(R Z2185 u122 122),(R Z6950 u82 82),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3451,(R Z7489 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z357,Z5738,Z357,Z357⟩,⟨Z1480,(R Z6540 u98 98),Z1480,Z1480⟩,⟨Z2347,Z7070,Z2347,Z2347⟩,⟨Z4779,(R Z7579 u89 89),Z4779,Z4779⟩⟩,⟨⟨Z634,(R Z5964 u68 68),Z634,Z634⟩,⟨(R u96 Z1648 96),(R (R Z6737 u68 68) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2648,Z7154,Z2648,Z2648⟩,⟨Z5071,(R Z7667 u116 116),Z5071,Z5071⟩⟩,⟨⟨(R u3 Z942 3),Z6140,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1991,(R Z6828 u68 68),Z1991,Z1991⟩,⟨Z3078,Z7263,Z3078,Z3078⟩,⟨Z5305,Z7796,Z5305,Z5305⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5571,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),(R Z6408 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2230 75),Z6975,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3617,(R Z7510 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z450 65),Z5770,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1518 u89 89),Z6588,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2386 112),(R Z7091 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z4867,Z7598,Z4867,Z4867⟩⟩,⟨⟨Z671,(R (R Z6008 u68 68) u116 116),Z671,Z671⟩,⟨Z1765,(R Z6756 u68 68),Z1765,Z1765⟩,⟨Z2787,(R Z7202 u82 82),Z2787,Z2787⟩,⟨Z5127,(R Z7698 u89 89),Z5127,Z5127⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z6188,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z2022,(R (R Z6846 u68 68) u98 98),Z2022,Z2022⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7399 u82 82),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5359⟩⟩,⟨⟨⟨Z282,Z5618,Z282,Z282⟩,⟨(R (R Z1356 u89 89) u122 122),(R Z6454 u98 98),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2275 112),(R (R Z6998 u98 98) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3761,(R (R (R Z7528 u82 82) u98 98) u122 122),Z3761,Z3761⟩⟩,⟨⟨Z503,Z5826,Z503,Z503⟩,⟨(R u96 Z1557 96),Z6648,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),(R Z7108 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4932,(R Z7627 u122 122),Z4932,Z4932⟩⟩,⟨⟨Z716,(R Z6060 u89 89),Z716,Z716⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6792 u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2847,Z7223,Z2847,Z2847⟩,⟨Z5184,(R (R Z7719 u89 89) u116 116),Z5184,Z5184⟩⟩,⟨⟨Z1095,(R Z6222 u122 122),Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R Z6868 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3235,Z7422,Z3235,Z3235⟩,Z5393⟩⟩,⟨⟨⟨Z308,Z5671,Z308,Z308⟩,⟨(R u32 Z1431 32),(R (R Z6494 u89 89) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2328,(R Z7031 u122 122),Z2328,Z2328⟩,⟨Z3878,(R (R Z7546 u82 82) u116 116),Z3878,Z3878⟩⟩,⟨⟨(R u75 Z557 75),Z5865,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1604 96),(R Z6718 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2474 112),(R Z7129 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z5022,(R (R Z7649 u98 98) u122 122),Z5022,Z5022⟩⟩,⟨⟨Z774,Z6102,Z774,Z774⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6810 u68 68),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3006,(R Z7241 u89 89),Z3006,Z3006⟩,⟨Z5253,(R (R Z7751 u98 98) u122 122),Z5253,Z5253⟩⟩,⟨⟨Z1167,Z6316,Z1167,Z1167⟩,⟨(R (R Z2133 u97 97) u121 121),Z6900,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7449 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5423⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5548,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1209 32),(R Z6376 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,Z6959,Z2189,Z2189⟩,⟨Z3456,(R Z7493 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z378,Z5744,Z378,Z378⟩,⟨Z1485,(R (R Z6548 u98 98) u116 116),Z1485,Z1485⟩,⟨(R u48 Z2351 48),(R Z7076 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z4792,(R Z7584 u89 89),Z4792,Z4792⟩⟩,⟨⟨Z650,(R Z5980 u68 68),Z650,Z650⟩,⟨(R u96 Z1652 96),(R Z6741 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7161 u116 116),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z5078,(R (R Z7675 u116 116) u122 122),Z5078,Z5078⟩⟩,⟨⟨Z967,(R Z6148 u116 116),Z967,Z967⟩,⟨Z2001,(R (R Z6832 u68 68) u89 89),Z2001,Z2001⟩,⟨Z3105,(R Z7269 u122 122),Z3105,Z3105⟩,⟨Z5330,(R (R Z7805 u116 116) u122 122),Z5330,Z5330⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5581,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6421,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u75 Z2235 75),Z6981,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3675,(R (R Z7514 u82 82) u89 89),Z3675,Z3675⟩⟩,⟨⟨Z475,Z5784,Z475,Z475⟩,⟨(R u32 Z1523 32),Z6600,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),Z7095,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z4885,Z7603,Z4885,Z4885⟩⟩,⟨⟨Z679,(R (R Z6020 u68 68) u122 122),Z679,Z679⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6762 u68 68),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2807,(R Z7206 u82 82),Z2807,Z2807⟩,⟨Z5141,(R Z7703 u89 89),Z5141,Z5141⟩⟩,⟨⟨Z1044,(R Z6194 u98 98),Z1044,Z1044⟩,⟨Z2027,(R (R Z6850 u68 68) u116 116),Z2027,Z2027⟩,⟨Z3158,(R Z7403 u82 82),Z3158,Z3158⟩,Z5369⟩⟩,⟨⟨⟨Z286,Z5629,Z286,Z286⟩,⟨Z1360,Z6460,Z1360,Z1360⟩,⟨(R u112 Z2285 112),Z7007,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3829,(R Z7532 u82 82),Z3829,Z3829⟩⟩,⟨⟨Z508,Z5832,Z508,Z508⟩,⟨(R u32 Z1573 32),(R (R Z6664 u116 116) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2436 112),(R Z7112 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4980,(R Z7634 u89 89),Z4980,Z4980⟩⟩,⟨⟨Z721,Z6070,Z721,Z721⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z6796 u68 68) u82 82) u98 98),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨(R u118 Z2870 118),(R Z7228 u98 98),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z5191,(R Z7734 u98 98),Z5191,Z5191⟩⟩,⟨⟨(R Z1119 u54 54),(R Z6294 u82 82),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2071 112),(R Z6880 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3258,Z7427,Z3258,Z3258⟩,Z5400⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u135 135),Z5702,(R (R Z324 u5 5) u135 135),(R (R Z324 u5 5) u135 135)⟩,⟨(R u96 Z1445 96),(R Z6502 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,(R Z7039 u82 82),Z2334,Z2334⟩,⟨Z3884,(R (R Z7553 u82 82) u116 116),Z3884,Z3884⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5870,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1627 32),(R Z6722 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2478 112),(R (R Z7134 u98 98) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z5058,Z7653,Z5058,Z5058⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6114 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1931,(R (R Z6815 u68 68) u122 122),Z1931,Z1931⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7246 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨Z5263,(R Z7768 u98 98),Z5263,Z5263⟩⟩,⟨⟨Z1181,Z6324,Z1181,Z1181⟩,⟨Z2138,(R Z6907 u98 98),Z2138,Z2138⟩,⟨Z3337,Z7453,Z3337,Z3337⟩,Z5464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5511,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1190,Z6344,Z1190,Z1190⟩,⟨Z2156,(R Z6935 u89 89),Z2156,Z2156⟩,⟨Z3395,Z7461,Z3395,Z3395⟩⟩,⟨⟨(R Z348 u67 67),Z5713,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1457 96),(R Z6520 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2340,Z7045,Z2340,Z2340⟩,⟨Z4757,(R Z7568 u98 98),Z4757,Z4757⟩⟩,⟨⟨(R u75 Z594 75),(R Z5953 u68 68),(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1636 32),(R Z6729 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2483 112),(R Z7142 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z5063,Z7659,Z5063,Z5063⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6124,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1959,(R Z6820 u68 68),Z1959,Z1959⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7255 u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z5272,Z7778,Z5272,Z5272⟩⟩⟩,⟨⟨⟨Z158,Z5562,Z158,Z158⟩,⟨(R u96 Z1229 96),(R (R Z6392 u82 82) u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2217,(R Z6965 u116 116),Z2217,Z2217⟩,⟨Z3464,(R Z7500 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z404 u68 68),Z5749,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1508,(R Z6564 u98 98),Z1508,Z1508⟩,⟨(R u48 Z2363 48),(R Z7083 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z4852,(R Z7590 u98 98),Z4852,Z4852⟩⟩,⟨⟨Z663,(R (R Z5992 u68 68) u98 98),Z663,Z663⟩,⟨(R u96 Z1657 96),(R Z6747 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2775 118),Z7190,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z5100,(R (R Z7690 u89 89) u98 98),Z5100,Z5100⟩⟩,⟨⟨Z992,Z6164,Z992,Z992⟩,⟨Z2014,(R (R Z6838 u68 68) u89 89),Z2014,Z2014⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7277,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5337⟩⟩,⟨⟨⟨Z262,Z5598,Z262,Z262⟩,⟨Z1312,Z6436,Z1312,Z1312⟩,⟨(R u48 Z2253 48),(R (R Z6986 u89 89) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3715,(R (R Z7520 u82 82) u89 89),Z3715,Z3715⟩⟩,⟨⟨Z488,Z5801,Z488,Z488⟩,⟨(R u32 Z1534 32),Z6624,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),Z7100,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z4904,(R Z7609 u122 122),Z4904,Z4904⟩⟩,⟨⟨Z702,Z6042,Z702,Z702⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6782 u68 68) u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2823,(R (R Z7212 u82 82) u122 122),Z2823,Z2823⟩,⟨Z5147,(R Z7710 u89 89),Z5147,Z5147⟩⟩,⟨⟨Z1071,Z6204,Z1071,Z1071⟩,⟨(R u48 Z2039 48),(R (R Z6857 u68 68) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z3192 118),(R Z7412 u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z5378⟩⟩,⟨⟨⟨Z295,Z5649,Z295,Z295⟩,⟨(R u75 Z1394 75),(R Z6472 u116 116),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2312,Z7014,Z2312,Z2312⟩,⟨Z3861,(R Z7538 u82 82),Z3861,Z3861⟩⟩,⟨⟨(R u75 Z541 75),Z5849,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1579 32),Z6700,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2462 48),(R Z7121 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z5007,(R Z7641 u89 89),Z5007,Z5007⟩⟩,⟨⟨Z740,(R Z6089 u122 122),Z740,Z740⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6803 u68 68) u82 82) u122 122),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2965,Z7234,Z2965,Z2965⟩,⟨Z5217,(R Z7741 u98 98),Z5217,Z5217⟩⟩,⟨⟨(R u118 Z1137 118),Z6302,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2084,Z6888,Z2084,Z2084⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7437 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5411⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z5529,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1195,(R Z6356 u82 82),Z1195,Z1195⟩,⟨Z2169,Z6945,Z2169,Z2169⟩,⟨Z3434,(R (R Z7476 u116 116) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z353,Z5730,Z353,Z353⟩,⟨Z1472,(R Z6532 u89 89),Z1472,Z1472⟩,⟨Z2344,Z7052,Z2344,Z2344⟩,⟨Z4773,(R Z7575 u122 122),Z4773,Z4773⟩⟩,⟨⟨Z621,(R Z5958 u68 68),Z621,Z621⟩,⟨(R u96 Z1645 96),(R (R Z6734 u68 68) u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2645,(R Z7146 u116 116),Z2645,Z2645⟩,⟨Z5068,(R Z7664 u122 122),Z5068,Z5068⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6132 u98 98),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1977,(R Z6825 u68 68),Z1977,Z1977⟩,⟨Z3052,(R Z7259 u116 116),Z3052,Z3052⟩,⟨Z5298,(R (R Z7784 u116 116) u122 122),Z5298,Z5298⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5568,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z6402,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2226,(R Z6971 u89 89),Z2226,Z2226⟩,⟨Z3579,(R Z7504 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z441 65),Z5764,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1515 u89 89),Z6576,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2377 112),(R Z7087 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z4859,(R Z7595 u98 98),Z4859,Z4859⟩⟩,⟨⟨Z668,(R Z6002 u68 68),Z668,Z668⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6753 u68 68) u89 89),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u118 (R u114 Z2779 114) 118),(R Z7196 u116 116),(R u118 (R u114 Z2779 114) 118),(R u118 (R u114 Z2779 114) 118)⟩,⟨Z5117,(R (R Z7695 u89 89) u98 98),Z5117,Z5117⟩⟩,⟨⟨Z1005,Z6182,Z1005,Z1005⟩,⟨Z2019,(R (R (R Z6842 u68 68) u98 98) u116 116),Z2019,Z2019⟩,⟨Z3141,(R Z7290 u122 122),Z3141,Z3141⟩,Z5345⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5610,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1327,Z6448,Z1327,Z1327⟩,⟨(R u112 Z2269 112),(R Z6991 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3758,(R (R Z7524 u82 82) u98 98),Z3758,Z3758⟩⟩,⟨⟨Z499,Z5823,Z499,Z499⟩,⟨(R u96 Z1548 96),(R Z6641 u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),Z7105,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4916,Z7617,Z4916,Z4916⟩⟩,⟨⟨Z706,Z6052,Z706,Z706⟩,⟨Z1828,(R Z6786 u68 68),Z1828,Z1828⟩,⟨(R (R Z2836 u115 115) u117 117),Z7218,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z5167,(R (R Z7715 u89 89) u122 122),Z5167,Z5167⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6210 u116 116),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u48 Z2048 48),(R (R Z6863 u68 68) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3225,(R Z7417 u116 116),Z3225,Z3225⟩,Z5383⟩⟩,⟨⟨⟨Z299,Z5661,Z299,Z299⟩,⟨(R u32 Z1419 32),Z6488,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2319,(R Z7019 u122 122),Z2319,Z2319⟩,⟨Z3875,(R (R Z7543 u82 82) u122 122),Z3875,Z3875⟩⟩,⟨⟨(R u75 Z548 75),Z5859,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1600 96),(R Z6713 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),(R Z7126 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z5017,(R Z7645 u98 98),Z5017,Z5017⟩⟩,⟨⟨(R Z749 u11 11),Z6096,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1919 u97 97),(R (R Z6807 u68 68) u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7238 u89 89) u98 98),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z5238,(R Z7747 u98 98),Z5238,Z5238⟩⟩,⟨⟨Z1160,(R Z6310 u98 98),Z1160,Z1160⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6892,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7445 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5541,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1199,(R Z6366 u82 82),Z1199,Z1199⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6952 u82 82),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3452,(R (R Z7490 u82 82) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z359,Z5741,Z359,Z359⟩,⟨Z1482,(R Z6541 u98 98),Z1482,Z1482⟩,⟨Z2348,(R Z7072 u98 98),Z2348,Z2348⟩,⟨Z4786,(R Z7580 u89 89),Z4786,Z4786⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z5970 u68 68),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1649 96),(R (R Z6738 u68 68) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7155 u122 122),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z5072,Z7669,Z5072,Z5072⟩⟩,⟨⟨(R u3 Z944 3),Z6142,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1993,(R (R (R Z6829 u68 68) u89 89) u98 98),Z1993,Z1993⟩,⟨(R (R Z3099 u116 116) u122 122),Z7264,(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,⟨Z5306,Z7799,Z5306,Z5306⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5573,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1247 96),(R Z6412 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u75 Z2231 75),Z6978,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3618,(R Z7511 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z459,Z5771,Z459,Z459⟩,⟨Z1519,(R Z6591 u122 122),Z1519,Z1519⟩,⟨(R u112 Z2387 112),(R (R Z7092 u82 82) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z4869,(R Z7599 u116 116),Z4869,Z4869⟩⟩,⟨⟨Z676,(R Z6014 u68 68),Z676,Z676⟩,⟨(R u3 Z1772 3),(R Z6757 u68 68),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2795,(R Z7203 u82 82),Z2795,Z2795⟩,⟨Z5133,(R (R Z7699 u89 89) u116 116),Z5133,Z5133⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),(R Z6190 u89 89),(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z2024,(R (R Z6847 u68 68) u98 98),Z2024,Z2024⟩,⟨(R Z3155 u117 117),(R (R Z7400 u82 82) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5360⟩⟩,⟨⟨⟨Z283,Z5621,Z283,Z283⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R Z6456 u98 98),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2279 112),Z7002,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3762,(R (R Z7529 u82 82) u98 98),Z3762,Z3762⟩⟩,⟨⟨Z504,Z5827,Z504,Z504⟩,⟨(R u96 Z1559 96),Z6652,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),Z7109,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4939,Z7629,Z4939,Z4939⟩⟩,⟨⟨Z718,(R Z6062 u98 98),Z718,Z718⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R Z6793 u68 68) u82 82),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨(R Z2864 u54 54),(R Z7224 u122 122),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z5185,(R (R (R Z7720 u89 89) u116 116) u122 122),Z5185,Z5185⟩⟩,⟨⟨Z1096,(R Z6224 u122 122),Z1096,Z1096⟩,⟨(R u112 Z2064 112),(R (R (R Z6871 u68 68) u116 116) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3248,(R Z7423 u89 89),Z3248,Z3248⟩,Z5394⟩⟩,⟨⟨⟨Z309,Z5681,Z309,Z309⟩,⟨(R u32 Z1432 32),(R (R Z6496 u89 89) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2329,Z7033,Z2329,Z2329⟩,⟨Z3879,(R Z7548 u82 82),Z3879,Z3879⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5866,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1605 96),(R Z6719 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2475 112),(R Z7130 u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z5053,(R Z7650 u98 98),Z5053,Z5053⟩⟩,⟨⟨Z777,Z6104,Z777,Z777⟩,⟨Z1924,(R Z6811 u68 68),Z1924,Z1924⟩,⟨Z3009,(R (R Z7242 u89 89) u116 116),Z3009,Z3009⟩,⟨Z5259,(R (R (R Z7756 u98 98) u116 116) u122 122),Z5259,Z5259⟩⟩,⟨⟨Z1175,Z6318,Z1175,Z1175⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6903 u82 82),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3331,(R (R Z7450 u98 98) u122 122),Z3331,Z3331⟩,Z5427⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5550,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u32 Z1215 32),(R (R Z6378 u82 82) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2201,(R Z6960 u89 89),Z2201,Z2201⟩,⟨Z3458,(R Z7494 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z379,Z5745,Z379,Z379⟩,⟨Z1486,(R Z6556 u98 98),Z1486,Z1486⟩,⟨(R u48 Z2352 48),Z7078,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z4796,(R (R Z7585 u89 89) u122 122),Z4796,Z4796⟩⟩,⟨⟨Z651,(R Z5981 u68 68),Z651,Z651⟩,⟨(R u96 Z1653 96),(R (R Z6742 u68 68) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 (R u114 Z2771 114) 118),(R Z7167 u122 122),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,⟨Z5081,Z7684,Z5081,Z5081⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6156,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2004,(R (R (R Z6833 u68 68) u89 89) u116 116),Z2004,Z2004⟩,⟨Z3108,Z7270,Z3108,Z3108⟩,⟨Z5332,Z7814,Z5332,Z5332⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5583,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6422,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2236,(R (R Z6982 u89 89) u98 98),Z2236,Z2236⟩,⟨Z3679,(R (R Z7515 u82 82) u89 89),Z3679,Z3679⟩⟩,⟨⟨Z478,Z5785,Z478,Z478⟩,⟨(R u32 Z1530 32),Z6604,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),(R Z7096 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z4886,Z7604,Z4886,Z4886⟩⟩,⟨⟨Z693,(R Z6022 u68 68),Z693,Z693⟩,⟨Z1796,(R Z6763 u68 68),Z1796,Z1796⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7207 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z5143,(R Z7704 u89 89),Z5143,Z5143⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6197,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2028,(R Z6852 u68 68),Z2028,Z2028⟩,⟨Z3164,(R Z7404 u82 82),Z3164,Z3164⟩,Z5370⟩⟩,⟨⟨⟨Z290,Z5634,Z290,Z290⟩,⟨Z1364,Z6463,Z1364,Z1364⟩,⟨(R u112 Z2286 112),Z7008,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3830,(R (R Z7533 u82 82) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z509,Z5833,Z509,Z509⟩,⟨(R u32 Z1574 32),(R Z6668 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2456 48),(R Z7115 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z4981,(R Z7635 u89 89),Z4981,Z4981⟩⟩,⟨⟨Z723,Z6074,Z723,Z723⟩,⟨Z1871,(R (R Z6797 u68 68) u82 82),Z1871,Z1871⟩,⟨(R Z2891 u116 116),Z7229,(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z5197,(R (R Z7735 u98 98) u116 116),Z5197,Z5197⟩⟩,⟨⟨Z1124,Z6297,Z1124,Z1124⟩,⟨(R u112 Z2073 112),(R (R Z6882 u68 68) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3260,(R Z7428 u116 116),Z3260,Z3260⟩,Z5401⟩⟩,⟨⟨⟨Z336,Z5704,Z336,Z336⟩,⟨(R u96 Z1446 96),(R Z6504 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,Z7040,Z2335,Z2335⟩,⟨Z3886,(R (R (R Z7554 u82 82) u116 116) u122 122),Z3886,Z3886⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5871,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1628 32),(R Z6724 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2479 112),(R Z7136 u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z5059,(R Z7654 u116 116),Z5059,Z5059⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6116 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1948 u54 54),(R Z6816 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7247 u89 89),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨Z5264,Z7769,Z5264,Z5264⟩⟩,⟨⟨Z1184,(R Z6328 u116 116),Z1184,Z1184⟩,⟨Z2141,(R Z6914 u122 122),Z2141,Z2141⟩,⟨Z3339,Z7454,Z3339,Z3339⟩,Z5483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5514,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,Z6346,Z1191,Z1191⟩,⟨Z2159,Z6937,Z2159,Z2159⟩,⟨Z3397,(R Z7465 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R Z349 u67 67),Z5714,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2341,Z7046,Z2341,Z2341⟩,⟨Z4758,Z7569,Z4758,Z4758⟩⟩,⟨⟨(R u75 Z595 75),(R Z5954 u68 68),(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1642 32),(R Z6730 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),Z7143,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z5064,Z7660,Z5064,Z5064⟩⟩,⟨⟨Z894,(R Z6126 u89 89),Z894,Z894⟩,⟨(R u118 Z1960 118),(R Z6821 u68 68),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7256 u98 98),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z5280,(R Z7779 u122 122),Z5280,Z5280⟩⟩⟩,⟨⟨⟨Z159,Z5563,Z159,Z159⟩,⟨(R u96 Z1232 96),(R Z6396 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2219 75),Z6967,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3465,(R (R Z7501 u82 82) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R Z405 u68 68),Z5750,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1512,(R Z6568 u98 98),Z1512,Z1512⟩,⟨(R u48 Z2364 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z4854,(R (R Z7591 u98 98) u116 116),Z4854,Z4854⟩⟩,⟨⟨Z665,(R Z5994 u68 68),Z665,Z665⟩,⟨(R u96 Z1658 96),(R (R Z6750 u68 68) u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2776 118),(R Z7191 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z5105,(R (R (R Z7691 u89 89) u98 98) u116 116),Z5105,Z5105⟩⟩,⟨⟨Z993,Z6168,Z993,Z993⟩,⟨Z2015,(R (R Z6839 u68 68) u98 98),Z2015,Z2015⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7280 u116 116) u122 122),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5339⟩⟩,⟨⟨⟨Z263,Z5599,Z263,Z263⟩,⟨Z1315,(R Z6438 u122 122),Z1315,Z1315⟩,⟨(R u48 Z2255 48),(R Z6988 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3716,(R (R Z7521 u82 82) u89 89),Z3716,Z3716⟩⟩,⟨⟨Z491,Z5813,Z491,Z491⟩,⟨(R u32 Z1535 32),Z6628,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),(R Z7101 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z4910,(R Z7612 u116 116),Z4910,Z4910⟩⟩,⟨⟨Z703,(R Z6046 u82 82),Z703,Z703⟩,⟨Z1818,(R (R Z6783 u68 68) u98 98),Z1818,Z1818⟩,⟨Z2833,(R Z7214 u82 82),Z2833,Z2833⟩,⟨Z5148,(R Z7711 u89 89),Z5148,Z5148⟩⟩,⟨⟨Z1082,Z6205,Z1082,Z1082⟩,⟨(R u48 Z2041 48),(R (R Z6860 u68 68) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3207 u122 122),(R Z7413 u98 98),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z5379⟩⟩,⟨⟨⟨Z296,Z5651,Z296,Z296⟩,⟨(R u75 Z1403 75),Z6480,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2313,Z7015,Z2313,Z2313⟩,⟨Z3864,(R Z7539 u82 82),Z3864,Z3864⟩⟩,⟨⟨(R u75 Z542 75),Z5855,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1580 32),(R Z6704 u122 122),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2465 48),(R (R Z7122 u89 89) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z5013,(R Z7642 u89 89),Z5013,Z5013⟩⟩,⟨⟨(R Z746 u11 11),(R Z6090 u122 122),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1899,(R (R Z6804 u68 68) u82 82),Z1899,Z1899⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7235 u122 122),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨Z5227,(R (R Z7742 u98 98) u116 116),Z5227,Z5227⟩⟩,⟨⟨(R u118 Z1141 118),Z6304,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6889,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7438 u89 89) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5412⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5534,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1196,(R (R Z6360 u82 82) u89 89),Z1196,Z1196⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z6946 u82 82),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3437,(R Z7483 u122 122),Z3437,Z3437⟩⟩,⟨⟨Z354,Z5731,Z354,Z354⟩,⟨Z1476,(R Z6534 u98 98),Z1476,Z1476⟩,⟨Z2345,(R Z7068 u82 82),Z2345,Z2345⟩,⟨Z4774,Z7577,Z4774,Z4774⟩⟩,⟨⟨Z622,(R Z5960 u68 68),Z622,Z622⟩,⟨(R u96 Z1646 96),(R Z6735 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,(R Z7149 u122 122),Z2646,Z2646⟩,⟨Z5069,Z7665,Z5069,Z5069⟩⟩,⟨⟨Z936,Z6134,Z936,Z936⟩,⟨Z1989,(R (R Z6826 u68 68) u122 122),Z1989,Z1989⟩,⟨Z3054,Z7261,Z3054,Z3054⟩,⟨Z5303,(R Z7786 u116 116),Z5303,Z5303⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5569,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1241 96),Z6404,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u75 Z2228 75),(R Z6972 u98 98),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3615,(R Z7505 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5765,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1516,(R Z6578 u116 116),Z1516,Z1516⟩,⟨(R u112 Z2378 112),(R Z7088 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z4861,(R Z7596 u98 98),Z4861,Z4861⟩⟩,⟨⟨Z669,(R Z6004 u68 68),Z669,Z669⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6754 u68 68) u98 98),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u118 Z2780 118),(R Z7199 u122 122),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z5120,(R (R Z7696 u89 89) u98 98),Z5120,Z5120⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z6184,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2020,(R (R Z6844 u68 68) u98 98),Z2020,Z2020⟩,⟨Z3147,(R Z7291 u122 122),Z3147,Z3147⟩,Z5349⟩⟩,⟨⟨⟨Z277,Z5613,Z277,Z277⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z6450 u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6992 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3759,(R (R (R Z7525 u82 82) u98 98) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z500,Z5824,Z500,Z500⟩,⟨(R u96 Z1549 96),(R Z6642 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),Z7106,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4926,(R Z7619 u116 116),Z4926,Z4926⟩⟩,⟨⟨Z714,Z6054,Z714,Z714⟩,⟨Z1834,(R (R Z6790 u68 68) u122 122),Z1834,Z1834⟩,⟨(R (R Z2839 u115 115) u117 117),Z7220,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z5173,(R Z7716 u89 89),Z5173,Z5173⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6220,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2050 48),(R Z6865 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3226,Z7419,Z3226,Z3226⟩,Z5387⟩⟩,⟨⟨⟨Z300,Z5668,Z300,Z300⟩,⟨(R u32 Z1420 32),Z6490,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2326,Z7021,Z2326,Z2326⟩,⟨Z3876,(R Z7544 u82 82),Z3876,Z3876⟩⟩,⟨⟨(R u75 Z550 75),Z5861,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1602 96),(R Z6716 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2472 112),(R Z7127 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z5019,(R (R Z7646 u98 98) u116 116),Z5019,Z5019⟩⟩,⟨⟨(R u75 Z761 75),Z6098,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6808 u68 68) u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2999,(R Z7239 u89 89),Z2999,Z2999⟩,⟨Z5240,(R (R Z7748 u98 98) u116 116),Z5240,Z5240⟩⟩,⟨⟨Z1161,(R Z6312 u98 98),Z1161,Z1161⟩,⟨Z2110,Z6894,Z2110,Z2110⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7446 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5543,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1200,(R Z6368 u82 82),Z1200,Z1200⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z6953 u82 82) u116 116),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3454,(R (R Z7491 u82 82) u98 98),Z3454,Z3454⟩⟩,⟨⟨Z360,Z5742,Z360,Z360⟩,⟨Z1483,(R Z6542 u98 98),Z1483,Z1483⟩,⟨(R u48 Z2349 48),Z7073,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z4789,(R Z7581 u89 89),Z4789,Z4789⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z5972 u68 68),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1650 96),(R Z6739 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7159 u116 116),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z5075,(R Z7670 u122 122),Z5075,Z5075⟩⟩,⟨⟨(R u3 Z953 3),Z6144,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1996,(R (R Z6830 u68 68) u89 89),Z1996,Z1996⟩,⟨(R Z3101 u122 122),Z7265,(R Z3101 u122 122),(R Z3101 u122 122)⟩,⟨Z5309,(R Z7800 u122 122),Z5309,Z5309⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5574,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1255,Z6416,Z1255,Z1255⟩,⟨(R u75 Z2233 75),(R Z6979 u122 122),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3619,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z471,Z5778,Z471,Z471⟩,⟨(R u32 Z1521 32),(R Z6592 u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R Z7093 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z4878,Z7601,Z4878,Z4878⟩⟩,⟨⟨Z677,(R Z6016 u68 68),Z677,Z677⟩,⟨(R u3 Z1774 3),(R (R Z6758 u68 68) u116 116),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2796,(R (R Z7204 u82 82) u89 89),Z2796,Z2796⟩,⟨Z5139,(R Z7701 u89 89),Z5139,Z5139⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z6192 u89 89),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z2025,(R Z6848 u68 68),Z2025,Z2025⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7401 u82 82) u98 98),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5363⟩⟩,⟨⟨⟨Z284,Z5622,Z284,Z284⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z6457,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2280 112),(R Z7003 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3763,(R (R Z7530 u82 82) u98 98),Z3763,Z3763⟩⟩,⟨⟨Z506,Z5830,Z506,Z506⟩,⟨(R u96 Z1561 96),(R Z6660 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),Z7110,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4942,(R Z7631 u122 122),Z4942,Z4942⟩⟩,⟨⟨Z719,(R Z6064 u98 98),Z719,Z719⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R Z6794 u68 68) u82 82),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R Z2866 u54 54),Z7226,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z5186,(R (R Z7727 u89 89) u122 122),Z5186,Z5186⟩⟩,⟨⟨Z1100,Z6228,Z1100,Z1100⟩,⟨(R u112 Z2065 112),(R (R Z6878 u68 68) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3251,(R Z7424 u98 98),Z3251,Z3251⟩,Z5396⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5684,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1440 96),(R Z6498 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2330,(R Z7034 u122 122),Z2330,Z2330⟩,⟨Z3880,(R (R Z7549 u82 82) u122 122),Z3880,Z3880⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5867,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1606 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2476 112),(R (R Z7131 u98 98) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z5055,(R Z7651 u98 98),Z5055,Z5055⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6110,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1925,(R (R Z6812 u68 68) u116 116),Z1925,Z1925⟩,⟨Z3018,(R Z7244 u89 89),Z3018,Z3018⟩,⟨Z5260,(R (R Z7763 u98 98) u122 122),Z5260,Z5260⟩⟩,⟨⟨Z1178,Z6320,Z1178,Z1178⟩,⟨(R (R Z2135 u97 97) u121 121),Z6904,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3333,(R Z7451 u98 98),Z3333,Z3333⟩,Z5430⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5559,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u32 Z1218 32),(R (R Z6380 u82 82) u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,(R Z6961 u98 98),Z2203,Z2203⟩,⟨Z3460,(R (R Z7495 u82 82) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z382,Z5746,Z382,Z382⟩,⟨Z1500,(R (R Z6557 u98 98) u122 122),Z1500,Z1500⟩,⟨(R u48 Z2360 48),(R Z7079 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z4803,(R Z7587 u89 89),Z4803,Z4803⟩⟩,⟨⟨Z652,(R Z5984 u68 68),Z652,Z652⟩,⟨(R u96 Z1654 96),(R Z6744 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 (R u114 Z2772 114) 118),(R Z7171 u122 122),(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,⟨Z5091,(R Z7686 u122 122),Z5091,Z5091⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6158 u122 122),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2006,(R (R Z6835 u68 68) u89 89),Z2006,Z2006⟩,⟨Z3109,Z7271,Z3109,Z3109⟩,⟨Z5333,(R Z7816 u122 122),Z5333,Z5333⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5584,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6423,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2243 48),(R Z6983 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3684,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5786,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1531 32),(R Z6608 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),(R Z7097 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z4900,Z7605,Z4900,Z4900⟩⟩,⟨⟨Z694,(R Z6026 u68 68),Z694,Z694⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6779 u68 68) u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7208 u82 82),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z5144,(R Z7705 u89 89),Z5144,Z5144⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6198,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2029,(R (R Z6853 u68 68) u122 122),Z2029,Z2029⟩,⟨Z3181,(R (R Z7408 u82 82) u122 122),Z3181,Z3181⟩,Z5371⟩⟩,⟨⟨⟨Z291,Z5635,Z291,Z291⟩,⟨Z1373,Z6464,Z1373,Z1373⟩,⟨(R u112 Z2287 112),Z7009,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3831,(R Z7535 u82 82),Z3831,Z3831⟩⟩,⟨⟨Z510,Z5836,Z510,Z510⟩,⟨(R u32 Z1575 32),(R Z6672 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R (R Z7118 u89 89) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4984,(R Z7636 u89 89),Z4984,Z4984⟩⟩,⟨⟨Z724,Z6076,Z724,Z724⟩,⟨Z1873,(R (R Z6798 u68 68) u82 82),Z1873,Z1873⟩,⟨Z2958,Z7230,Z2958,Z2958⟩,⟨Z5203,(R Z7737 u98 98),Z5203,Z5203⟩⟩,⟨⟨Z1129,Z6298,Z1129,Z1129⟩,⟨(R u112 Z2074 112),(R Z6883 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3261,(R Z7431 u122 122),Z3261,Z3261⟩,Z5407⟩⟩,⟨⟨⟨Z341,Z5706,Z341,Z341⟩,⟨(R u96 Z1450 96),(R Z6506 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2336,(R Z7042 u89 89),Z2336,Z2336⟩,⟨Z4741,(R Z7563 u82 82),Z4741,Z4741⟩⟩,⟨⟨(R Z588 u11 11),Z5872,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1629 32),(R (R Z6725 u68 68) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2480 112),Z7137,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z5060,Z7656,Z5060,Z5060⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6118,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 Z1953 118),(R Z6817 u68 68),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z3032,(R Z7248 u98 98),Z3032,Z3032⟩,⟨Z5265,(R Z7773 u122 122),Z5265,Z5265⟩⟩,⟨⟨Z1185,Z6334,Z1185,Z1185⟩,⟨Z2144,Z6916,Z2144,Z2144⟩,⟨Z3341,(R Z7455 u116 116),Z3341,Z3341⟩,Z5484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5518,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1192,Z6348,Z1192,Z1192⟩,⟨Z2162,Z6939,Z2162,Z2162⟩,⟨Z3399,(R Z7468 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R Z351 u67 67),Z5720,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1466,(R Z6528 u89 89),Z1466,Z1466⟩,⟨Z2342,(R Z7047 u116 116),Z2342,Z2342⟩,⟨Z4761,Z7571,Z4761,Z4761⟩⟩,⟨⟨(R Z617 u68 68),(R Z5955 u68 68),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1643 96),(R Z6731 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),Z7144,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z5065,(R Z7661 u116 116),Z5065,Z5065⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6128 u89 89),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u118 Z1966 118),(R Z6822 u68 68),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7257,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z5288,Z7781,Z5288,Z5288⟩⟩⟩,⟨⟨⟨Z161,Z5564,Z161,Z161⟩,⟨(R u96 Z1235 96),(R Z6398 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u75 Z2224 75),(R Z6968 u122 122),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3533,(R (R Z7502 u82 82) u98 98),Z3533,Z3533⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5751,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R Z1513 u89 89),Z6572,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7085 u82 82) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z4857,(R Z7593 u98 98),Z4857,Z4857⟩⟩,⟨⟨Z666,(R Z5996 u68 68),Z666,Z666⟩,⟨Z1723,(R Z6751 u68 68),Z1723,Z1723⟩,⟨(R u118 (R u114 Z2777 114) 118),(R Z7192 u98 98),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,⟨Z5110,(R (R Z7693 u89 89) u98 98),Z5110,Z5110⟩⟩,⟨⟨Z999,Z6174,Z999,Z999⟩,⟨Z2016,(R (R Z6840 u68 68) u98 98),Z2016,Z2016⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7287 u122 122),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5342⟩⟩,⟨⟨⟨Z267,Z5601,Z267,Z267⟩,⟨Z1316,(R Z6440 u122 122),Z1316,Z1316⟩,⟨(R u48 Z2260 48),(R (R Z6989 u89 89) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3719,(R (R Z7522 u82 82) u98 98),Z3719,Z3719⟩⟩,⟨⟨Z496,Z5815,Z496,Z496⟩,⟨(R u96 Z1546 96),(R Z6632 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),Z7103,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4911,Z7614,Z4911,Z4911⟩⟩,⟨⟨Z704,(R Z6048 u82 82),Z704,Z704⟩,⟨Z1821,(R Z6784 u68 68),Z1821,Z1821⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7216 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z5152,(R (R Z7712 u89 89) u116 116),Z5152,Z5152⟩⟩,⟨⟨(R Z1089 u81 81),Z6206,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u48 Z2045 48),(R Z6861 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3211,Z7414,Z3211,Z3211⟩,Z5380⟩⟩,⟨⟨⟨Z297,Z5652,Z297,Z297⟩,⟨(R u75 Z1406 75),(R Z6482 u122 122),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2314,(R Z7016 u116 116),Z2314,Z2314⟩,⟨Z3873,(R (R Z7540 u82 82) u116 116),Z3873,Z3873⟩⟩,⟨⟨(R u75 Z544 75),Z5856,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1582 32),(R Z6708 u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2466 48),(R Z7124 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z5014,(R Z7643 u98 98),Z5014,Z5014⟩⟩,⟨⟨(R Z747 u11 11),(R Z6091 u122 122),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1906,(R (R Z6805 u68 68) u82 82),Z1906,Z1906⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7236,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z5230,(R Z7744 u98 98),Z5230,Z5230⟩⟩,⟨⟨(R Z1142 u82 82),(R Z6306 u89 89),(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6890 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7441 u89 89) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5537,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1197,(R (R Z6362 u82 82) u98 98),Z1197,Z1197⟩,⟨(R Z2184 u98 98),(R (R Z6949 u82 82) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3439,(R Z7486 u122 122),Z3439,Z3439⟩⟩,⟨⟨Z356,Z5733,Z356,Z356⟩,⟨Z1477,(R Z6536 u98 98),Z1477,Z1477⟩,⟨Z2346,Z7069,Z2346,Z2346⟩,⟨Z4777,(R (R Z7578 u89 89) u98 98),Z4777,Z4777⟩⟩,⟨⟨Z628,(R Z5962 u68 68),Z628,Z628⟩,⟨(R u96 Z1647 96),(R Z6736 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2647,(R Z7152 u116 116),Z2647,Z2647⟩,⟨Z5070,Z7666,Z5070,Z5070⟩⟩,⟨⟨Z941,Z6136,Z941,Z941⟩,⟨Z1990,(R Z6827 u68 68),Z1990,Z1990⟩,⟨Z3075,(R Z7262 u122 122),Z3075,Z3075⟩,⟨Z5304,Z7793,Z5304,Z5304⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5570,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1244 96),(R Z6406 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2229,Z6973,Z2229,Z2229⟩,⟨Z3616,(R Z7508 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5767,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R Z1517 u89 89),(R Z6580 u116 116),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2385 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z4863,Z7597,Z4863,Z4863⟩⟩,⟨⟨Z670,(R (R Z6006 u68 68) u116 116),Z670,Z670⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6755 u68 68),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7201,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z5126,(R Z7697 u89 89),Z5126,Z5126⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z6186,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2021,(R (R (R Z6845 u68 68) u98 98) u122 122),Z2021,Z2021⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7398 u82 82),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5353⟩⟩,⟨⟨⟨Z281,Z5614,Z281,Z281⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z6452 u89 89),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2274 112),(R (R Z6995 u98 98) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3760,(R (R Z7527 u82 82) u98 98),Z3760,Z3760⟩⟩,⟨⟨Z501,Z5825,Z501,Z501⟩,⟨(R u96 Z1556 96),(R Z6644 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),(R Z7107 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4927,(R (R Z7620 u116 116) u122 122),Z4927,Z4927⟩⟩,⟨⟨Z715,(R Z6058 u89 89),Z715,Z715⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6791 u68 68),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2846,(R Z7221 u116 116),Z2846,Z2846⟩,⟨Z5183,(R Z7717 u89 89),Z5183,Z5183⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z6221 u122 122),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u112 Z2058 112),(R (R Z6866 u68 68) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3234,(R Z7420 u122 122),Z3234,Z3234⟩,Z5388⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5669,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1426 32),Z6492,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,(R (R Z7024 u116 116) u122 122),Z2327,Z2327⟩,⟨Z3877,(R Z7545 u82 82),Z3877,Z3877⟩⟩,⟨⟨(R u75 Z554 75),Z5864,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1603 96),(R (R Z6717 u68 68) u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2473 112),(R Z7128 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z5020,(R Z7648 u98 98),Z5020,Z5020⟩⟩,⟨⟨Z765,Z6100,Z765,Z765⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6809 u68 68),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3005,(R Z7240 u89 89),Z3005,Z3005⟩,⟨Z5247,(R Z7750 u98 98),Z5247,Z5247⟩⟩,⟨⟨Z1164,Z6314,Z1164,Z1164⟩,⟨(R Z2131 u97 97),(R Z6898 u122 122),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7447 u98 98) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5547,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1203 32),(R Z6372 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R Z6956 u82 82) u122 122),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3455,(R Z7492 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z377,Z5743,Z377,Z377⟩,⟨Z1484,(R (R Z6546 u98 98) u116 116),Z1484,Z1484⟩,⟨(R u48 Z2350 48),Z7075,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z4790,(R (R Z7582 u89 89) u116 116),Z4790,Z4790⟩⟩,⟨⟨Z648,(R (R Z5974 u68 68) u82 82),Z648,Z648⟩,⟨(R u96 Z1651 96),(R Z6740 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7160 u116 116) u122 122),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z5077,Z7672,Z5077,Z5077⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6146 u116 116),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1999,(R (R Z6831 u68 68) u89 89),Z1999,Z1999⟩,⟨(R (R Z3104 u116 116) u122 122),Z7268,(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,⟨Z5311,Z7802,Z5311,Z5311⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5576,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6420,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u75 Z2234 75),Z6980,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3620,(R (R Z7513 u82 82) u89 89),Z3620,Z3620⟩⟩,⟨⟨Z472,Z5780,Z472,Z472⟩,⟨(R u32 Z1522 32),Z6596,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),(R Z7094 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z4882,(R Z7602 u122 122),Z4882,Z4882⟩⟩,⟨⟨Z678,(R (R Z6018 u68 68) u122 122),Z678,Z678⟩,⟨(R u3 Z1783 3),(R (R Z6761 u68 68) u122 122),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2797,(R (R Z7205 u82 82) u98 98),Z2797,Z2797⟩,⟨Z5140,(R (R Z7702 u89 89) u122 122),Z5140,Z5140⟩⟩,⟨⟨Z1042,(R Z6193 u98 98),Z1042,Z1042⟩,⟨Z2026,(R Z6849 u68 68),Z2026,Z2026⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7402 u82 82),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5368⟩⟩,⟨⟨⟨Z285,Z5625,Z285,Z285⟩,⟨(R (R Z1359 u82 82) u122 122),Z6458,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u112 Z2281 112),(R Z7006 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3764,(R Z7531 u82 82),Z3764,Z3764⟩⟩,⟨⟨Z507,Z5831,Z507,Z507⟩,⟨Z1570,(R (R Z6662 u116 116) u122 122),Z1570,Z1570⟩,⟨(R u112 Z2435 112),Z7111,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4969,(R (R Z7633 u89 89) u98 98),Z4969,Z4969⟩⟩,⟨⟨Z720,Z6068,Z720,Z720⟩,⟨(R (R Z1869 u68 68) u116 116),(R (R (R Z6795 u68 68) u82 82) u89 89),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u118 Z2869 118),(R Z7227 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z5189,(R Z7729 u89 89),Z5189,Z5189⟩⟩,⟨⟨Z1101,Z6232,Z1101,Z1101⟩,⟨(R u112 Z2067 112),(R Z6879 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3252,Z7425,Z3252,Z3252⟩,Z5399⟩⟩,⟨⟨⟨Z320,Z5700,Z320,Z320⟩,⟨(R u96 Z1444 96),(R Z6500 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,(R Z7035 u122 122),Z2332,Z2332⟩,⟨Z3881,(R Z7551 u82 82),Z3881,Z3881⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5869,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1607 96),(R (R Z6721 u68 68) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2477 112),(R Z7133 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z5057,Z7652,Z5057,Z5057⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6112,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1929,(R Z6814 u68 68),Z1929,Z1929⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7245 u89 89) u122 122),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨Z5261,(R Z7765 u98 98),Z5261,Z5261⟩⟩,⟨⟨Z1180,Z6322,Z1180,Z1180⟩,⟨Z2136,(R Z6906 u89 89),Z2136,Z2136⟩,⟨Z3335,(R Z7452 u98 98),Z3335,Z3335⟩,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5560,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u32 Z1219 32),(R Z6388 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2212 u11 11),Z6962,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3462,(R Z7497 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R Z401 u68 68),Z5747,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1501,(R (R Z6558 u98 98) u122 122),Z1501,Z1501⟩,⟨(R u48 Z2361 48),Z7081,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z4831,(R Z7588 u98 98),Z4831,Z4831⟩⟩,⟨⟨Z654,(R (R Z5986 u68 68) u89 89),Z654,Z654⟩,⟨(R u96 Z1655 96),(R (R Z6745 u68 68) u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 (R u114 Z2773 114) 118),(R Z7188 u82 82),(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,⟨Z5092,(R (R Z7688 u89 89) u98 98),Z5092,Z5092⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6160 u122 122),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2007,(R (R (R Z6836 u68 68) u89 89) u122 122),Z2007,Z2007⟩,⟨Z3115,Z7274,Z3115,Z3115⟩,⟨Z5334,(R Z7819 u116 116),Z5334,Z5334⟩⟩⟩,⟨⟨⟨Z247,Z5585,Z247,Z247⟩,⟨Z1307,Z6424,Z1307,Z1307⟩,⟨(R u48 Z2247 48),(R Z6984 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3707,(R (R Z7518 u82 82) u89 89),Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5787,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1532 32),Z6616,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),Z7098,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z4902,(R Z7606 u116 116),Z4902,Z4902⟩⟩,⟨⟨Z695,Z6030,Z695,Z695⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6780 u68 68),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2821,(R (R Z7209 u82 82) u116 116),Z2821,Z2821⟩,⟨Z5145,(R Z7708 u89 89),Z5145,Z5145⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6199,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2030,(R Z6855 u68 68),Z2030,Z2030⟩,⟨(R Z3182 u54 54),(R Z7410 u82 82),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5372⟩⟩,⟨⟨⟨Z293,Z5636,Z293,Z293⟩,⟨Z1375,Z6466,Z1375,Z1375⟩,⟨Z2295,Z7012,Z2295,Z2295⟩,⟨Z3832,(R (R Z7536 u82 82) u122 122),Z3832,Z3832⟩⟩,⟨⟨Z511,Z5837,Z511,Z511⟩,⟨(R u32 Z1576 32),(R Z6692 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),(R Z7119 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z4992,(R (R Z7637 u89 89) u116 116),Z4992,Z4992⟩⟩,⟨⟨Z738,(R Z6080 u116 116),Z738,Z738⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6799 u68 68) u82 82),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2959,Z7231,Z2959,Z2959⟩,⟨Z5205,(R (R Z7738 u98 98) u122 122),Z5205,Z5205⟩⟩,⟨⟨(R u118 Z1130 118),Z6299,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u112 Z2076 112),Z6886,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3262,(R (R Z7434 u89 89) u98 98),Z3262,Z3262⟩,Z5408⟩⟩,⟨⟨⟨Z346,Z5707,Z346,Z346⟩,⟨(R u96 Z1452 96),(R Z6508 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,(R Z7043 u98 98),Z2338,Z2338⟩,⟨Z4751,(R Z7566 u82 82),Z4751,Z4751⟩⟩,⟨⟨(R Z590 u11 11),Z5879,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1632 32),(R Z6727 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2481 112),Z7138,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z5061,(R Z7657 u122 122),Z5061,Z5061⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6119,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1954,(R (R Z6818 u68 68) u89 89),Z1954,Z1954⟩,⟨Z3035,(R Z7250 u98 98),Z3035,Z3035⟩,⟨Z5266,Z7775,Z5266,Z5266⟩⟩,⟨⟨Z1186,Z6336,Z1186,Z1186⟩,⟨Z2145,Z6933,Z2145,Z2145⟩,⟨Z3392,(R Z7458 u122 122),Z3392,Z3392⟩,Z5487⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26421 ok26421)
