import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783715955561054232) (lf 90117) (lf 90117)) (node (lf 15906349229) (lf 1107960283043020808) (lf 15906349229) (lf 15906349229)) (node (lf 43435743043599) (lf 8707755000186771390490) (lf 43435743043599) (lf 43435743043599)) (lf 8389566549)) (node (node (lf 13758603409) (lf 1080958479508570156) (lf 13758603409) (lf 13758603409)) (node (lf 65424633159703) (lf 78073110495246) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 1107976775717503014) (lf 121510330671253) (lf 121510330671253)) (lf 1056889)) (node (node (lf 10256777044238889312262) (lf 963883580894396494) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12684992669) (lf 891794094777729044) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1062958370958917682) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 87421577519247) (lf 639585916695986184) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 891795194289405974) (lf 1646665) (lf 1646665)) (lf 1117020815994978472) (lf 3514795))) (node (node (node (lf 1220741) (lf 783715955829489692) (lf 1220741) (lf 1220741)) (node (lf 1071953480082833550) (lf 8781541966586139164680) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491847) (lf 91262820859940) (lf 131406606491847) (lf 131406606491847)) (lf 139654621749430)) (node (node (lf 43433863536651) (lf 1144009973803499566) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825639465) (lf 78073110544398) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 1062940779310055462) (lf 14430036119) (lf 14430036119)) (lf 3449251)) (node (node (lf 84122774184073) (lf 1144034163059310682) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 882786895388885012) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 1071986461069115442) (lf 6376054863) (lf 6376054863)) (lf 3277107)) (node (node (lf 270353) (lf 666607519426314248) (lf 270353) (lf 270353)) (node (lf 114912455614601) (lf 9076680872263355498518) (lf 114912455614601) (lf 114912455614601)) (lf 9298240007368016167116) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 819744752982736926) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686313) (lf 9076870015751124008968) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 127550328553508) (lf 5436448785) (lf 5436448785)) (lf 69827377979483)) (node (node (lf 10035389090458612408328) (lf 927841589735833654) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 9150418326558640242840) (lf 8781541969884674048014) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 1071964470836232234) (lf 8120901657) (lf 8120901657)) (lf 3195157)) (node (node (lf 10404368998033204142090) (lf 6715425577628246376478) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564861) (lf 1044916485195890708) (lf 1564861) (lf 1564861)) (node (lf 9371950412022486253726) (lf 1062957271984472132) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3342661)) (node (node (lf 100617059377319) (lf 693629112224530440) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486230763086635018) (lf 1107967979893473302) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1144046262788374734) (lf 3473789))) (node (node (node (lf 2885804043) (lf 927833893154439208) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 9076473702282449567758) (lf 64324987412501) (lf 64324987412501)) (node (lf 14631485652) (lf 129750157590564) (lf 14631485652) (lf 14631485652)) (lf 1153060608667254972)) (node (node (lf 10182981059645284720644) (lf 1135009371618508858) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12752216218) (lf 1107963581846962190) (lf 12752216218) (lf 12752216218)) (node (lf 12765696389844770185242) (lf 129750560243754) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3391773)) (node (node (lf 10478164998020239958042) (lf 84671052791834) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1026937276964864197) (lf 909809593067274262) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676933) (lf 1044946172009840714) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 89464347826477860678565896) (lf 747672308289945608) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130306155323595) (lf 1071941381091835930) (lf 130306155323595) (lf 130306155323595)) (lf 132507191877809) (lf 810737552788455440)))) (node (node (node (node (lf 1335435) (lf 900809545872900120) (lf 1335435) (lf 1335435)) (node (lf 34637770743847) (lf 909801896485994504) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 909811795312066586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528305913909)) (node (node (lf 774704907479498884) (lf 810743601377476654) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 135802505322663) (lf 7453232281387094294542) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856315822102) (lf 7453376409769309945894) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 2105593)) (node (node (lf 118209782161559) (lf 1144027565989544014) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 81371645378580) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 108859839004722) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 122606218076303) (lf 7453124191697502322696) (lf 122606218076303) (lf 122606218076303)) (node (lf 57730333745223) (lf 1107967979624415254) (lf 57730333745223) (lf 57730333745223)) (lf 130857723322570) (lf 3309929))) (node (node (node (lf 1543577607) (lf 900809546141335580) (lf 1543577607) (lf 1543577607)) (node (lf 3288719401) (lf 8781559980984648679432) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 1107976775717404708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 113643749955258445950812216)) (node (node (lf 96217938927759) (lf 918833290969448500) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 891790796242960398) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068439) (lf 1107976775718043686) (lf 135804653068439) (lf 135804653068439)) (lf 3178761)) (node (node (lf 119307280490633) (lf 1144050655733727352) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292319) (lf 1062930883168059412) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 130849669234738) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 1319057) (lf 6124994647185017716744) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 891795197779296278) (lf 128107668906181) (lf 128107668906181)) (lf 1957999) (lf 3408249))) (node (node (node (lf 79791760605869319544422404) (lf 927831144039825438) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174686377) (lf 666610813532012558) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 135247849472036) (lf 14027448525) (lf 14027448525)) (lf 68727731871803)) (node (node (lf 114908697059465) (lf 1080963977066709046) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624059232307) (lf 8707908115977032499214) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384921) (lf 108859839004714) (lf 14564384921) (lf 14564384921)) (lf 3211543)) (node (node (lf 120407194837147) (lf 7600869301964008489006) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548465) (lf 81372048687124) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 107760327753796) (lf 1827033) (lf 1827033)) (lf 3260743)) (node (node (lf 100067236438178) (lf 693629117593239560) (lf 100067236438178) (lf 100067236438178)) (node (lf 1053962173398221003) (lf 84670582915098) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1974385) (lf 3383707))) (node (node (node (lf 5033517067) (lf 1080956280485314600) (lf 5033517067) (lf 5033517067)) (node (lf 103366442524820) (lf 693632411296284686) (lf 103366442524820) (lf 103366442524820)) (node (lf 1786070) (lf 91262820892710) (lf 1786070) (lf 1786070)) (lf 115457138711704186097745982)) (node (node (lf 117110136316053) (lf 954873083104755784) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124061) (lf 675621315750838292) (lf 4094124061) (lf 4094124061)) (node (lf 14967070875) (lf 135247850012714) (lf 14967070875) (lf 14967070875)) (lf 3522845)) (node (node (lf 12684861595) (lf 7785037857) (lf 12684861595) (lf 12684861595)) (node (lf 1630279) (lf 1107967979624366102) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 111058862637130) (lf 62129453998121) (lf 62129453998121)) (lf 3391829)) (node (node (lf 828759099802173576) (lf 8560036922513145774088) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130306960629963) (lf 882790193923768346) (lf 130306960629963) (lf 130306960629963)) (lf 9445818464107210014896) (lf 918823943845543952)))) (node (node (node (node (lf 2483101701) (lf 963859940656201752) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 74774575726600) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 1062934182240288794) (lf 131405666967751) (lf 131405666967751)) (lf 69827109511223)) (node (node (lf 918828892453683332) (lf 918829992434565166) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 1107989974287311014) (lf 9076545759876487626766) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384919) (lf 891803993872318502) (lf 14564384919) (lf 14564384919)) (lf 3227907)) (node (node (lf 117659959230615) (lf 1135023665269669972) (lf 117659959230615) (lf 117659959230615)) (node (lf 8523341883) (lf 747678909788897300) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 111058459639858) (lf 16980353229) (lf 16980353229)) (lf 3162411)) (node (node (lf 122608365592727) (lf 639585921662042120) (lf 122608365592727) (lf 122608365592727)) (node (lf 57729259970569) (lf 909809593067388950) (lf 57729259970569) (lf 57729259970569)) (lf 62129722466349) (lf 3285391))) (node (node (node (lf 2617368583) (lf 963859940924637212) (lf 2617368583) (lf 2617368583)) (node (lf 3288702993) (lf 8781695088973470040072) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 127550328487972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905775456441)) (node (node (lf 783713206245908618) (lf 981883685752750132) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639129) (lf 1071934784022134798) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 108856349179946) (lf 5973401673) (lf 5973401673)) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 6715425574329711493144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 81372048146452) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 8188231730) (lf 17114587355) (lf 17114587355)) (lf 3473729)) (node (node (lf 1315079681179164676) (lf 7305586267904576503816) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8560262142083443769540) (lf 1044917584707518486) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69826438094895) (lf 3506553))) (node (node (node (lf 110512261177481) (lf 1116982328389730334) (lf 110512261177481) (lf 110512261177481)) (node (lf 3959857203) (lf 5682272792713718054926) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 1044943972181000228) (lf 14027432137) (lf 14027432137)) (lf 8255135803)) (node (node (lf 7674638256168252850312) (lf 900822190994817082) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624193450027) (lf 8781713106670514438158) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885001) (lf 1107996566926999594) (lf 16711885001) (lf 16711885001)) (lf 3408153)) (node (node (lf 837756402579759242) (lf 74775448141832) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 46734412161093) (lf 693636809342795798) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 8781695123058330501190) (lf 1777873) (lf 1777873)) (lf 3457353)) (node (node (lf 22542605918217) (lf 882780298319003656) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212746) (lf 9076545766473557393434) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 111225898279995991998988336) (lf 3506559))) (node (node (node (lf 10403045515) (lf 783720904101576748) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 9076491716680959082510) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 91267250077734) (lf 64327135043605) (lf 64327135043605)) (lf 140204310257855)) (node (node (lf 954862087519248516) (lf 1135017068199903304) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107741) (lf 693635709294297108) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1044942872669356082) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 8117414157133615939732) (lf 10805526578) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027664488512367419398) (lf 7305658333195195957270) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136905372803301) (lf 9076870068527682142312) (lf 136905372803301) (lf 136905372803301)) (lf 3539287)) (node (node (lf 1044936280432255112) (lf 747672313121783816) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14027432133) (lf 1062934181702942746) (lf 14027432133) (lf 14027432133)) (lf 974965) (lf 1080953530431176720)))) (node (node (node (node (lf 4630814725) (lf 1134996726496591896) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 8781532959386884407304) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 1071941381897699354) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672183)) (node (node (lf 43432789811215) (lf 981880387217866798) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 891790796242894862) (lf 3825655861) (lf 3825655861)) (node (lf 14967038151) (lf 1044926380800540710) (lf 14967038151) (lf 14967038151)) (lf 3293443)) (node (node (lf 84626873552489231146975240) (lf 1144031964036055126) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228243487) (lf 909808493555695636) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 1071984262045827122) (lf 6376087639) (lf 6376087639)) (lf 3326251)) (node (node (lf 8191210140627843072142) (lf 666607514997129224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614661) (lf 82471559774230) (lf 114912455614661) (lf 114912455614661)) (lf 139104396091627) (lf 3408241))) (node (node (node (lf 4765048839) (lf 1134996726765027356) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 8781713103371979554824) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 8187625508) (lf 7583965263) (lf 7583965263)) (lf 1153058410315055288)) (node (node (lf 1187857) (lf 1144013272338382900) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 8781532962685419290638) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 130849266090026) (lf 8120901717) (lf 8120901717)) (lf 3440913)) (node (node (lf 50029859676187) (lf 9372062965723380514840) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 891794097865015316) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 8781695121958818873412) (lf 14967038111) (lf 14967038111)) (lf 3178821)) (node (node (lf 10846928735012546469894) (lf 675614718681071624) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8560262142083443769480) (lf 9076870023447705403414) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735759) (lf 3375485))) (node (node (node (lf 900812294115631236) (lf 819747502097350696) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 33538661834773) (lf 7231799294908138962958) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 1071984262045827108) (lf 14027399313) (lf 14027399313)) (lf 114852675792886373586534460)) (node (node (lf 46732801155093) (lf 963872585778118714) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924883483) (lf 9076870019049658892302) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626206978123) (lf 127551134302250) (lf 67626206978123) (lf 67626206978123)) (lf 3522841)) (node (node (lf 1286173) (lf 81371645354004) (lf 1286173) (lf 1286173)) (node (lf 1459212463588810756) (lf 9076491721079005593622) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1925283) (lf 9076870049835984470086) (lf 1925283) (lf 1925283)) (lf 3293515)) (node (node (lf 57727112224777) (lf 1071931485487136776) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 891797393312661530) (lf 59928551710789) (lf 59928551710789)) (lf 132507192107217) (lf 734173610343907344))) (node (node (node (lf 13758505099) (lf 900814494413422636) (lf 13758505099) (lf 13758505099)) (node (lf 30239992635415) (lf 891790796242845710) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804037) (lf 1044926379994791974) (lf 14832804037) (lf 14832804037)) (lf 1153061708313116862)) (node (node (lf 47832447000599) (lf 1080976071694614604) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 747678904554389524) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 1107993268392067122) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 86441664234464075638292494) (lf 17247977588) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117661570236615) (lf 9076545764274534137878) (lf 117661570236615) (lf 117661570236615)) (node (lf 136904835670185) (lf 129750560309356) (lf 136904835670185) (lf 136904835670185)) (lf 3408225)) (node (node (lf 1342104577880973322) (lf 909801896485928968) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 15906611405) (lf 84670583029786) (lf 15906611405) (lf 15906611405)) (lf 974899) (lf 734172511369134104))))) (node (node (node (node (node (lf 141837671120900) (lf 810737553325326360) (lf 141837671120900) (lf 141837671120900)) (node (lf 129754989985965) (lf 74774978314248) (lf 129754989985965) (lf 129754989985965)) (node (lf 61028197556239) (lf 9076689881661633511450) (lf 61028197556239) (lf 61028197556239)) (lf 8389566517)) (node (node (lf 13758734481) (lf 1116987276527599660) (lf 13758734481) (lf 13758734481)) (node (lf 93696104730989123407855638) (lf 747675606824828942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679573102740) (lf 91267652796454) (lf 990910679573102740) (lf 990910679573102740)) (lf 1056881)) (node (node (lf 10256777044239291965446) (lf 981897979403911246) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 909808493555646484) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 1071965570347876402) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 105014032031895) (lf 639585917232857096) (lf 105014032031895) (lf 105014032031895)) (node (lf 48933166964805) (lf 909809593067323414) (lf 48933166964805) (lf 48933166964805)) (lf 16040960235) (lf 3539297))) (node (node (node (lf 1613957) (lf 810737553593761820) (lf 1613957) (lf 1613957)) (node (lf 1071961176731410574) (lf 891787500795248648) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439662223) (lf 882796790993436708) (lf 122609439662223) (lf 122609439662223)) (lf 136356019486902)) (node (node (lf 43433863667727) (lf 819754099167117364) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 1107963581577904142) (lf 3825639449) (lf 3825639449)) (node (lf 16577650839) (lf 1071947978564812838) (lf 16577650839) (lf 16577650839)) (lf 3482023)) (node (node (lf 119307280507029) (lf 1117024659922944112) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819325087) (lf 891794094777843732) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 129750157590578) (lf 8523604055) (lf 8523604055)) (lf 3309875)) (node (node (lf 1319071) (lf 666607519828967432) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 882787998524538902) (lf 128106595147913) (lf 128106595147913)) (lf 9298240007368016167084) (lf 3539313))) (node (node (node (lf 40134926082057) (lf 837759151492251678) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686289) (lf 1071931486293049352) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 129749620244516) (lf 7583965257) (lf 7583965257)) (lf 69827377979451)) (node (node (lf 9731956873) (lf 954863187500105782) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 9076689875064563744782) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 107759924707370) (lf 14564384981) (lf 14564384981)) (lf 3277077)) (node (node (lf 10404369013426366930954) (lf 7896017198347805163550) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564857) (lf 1062930883705405460) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 1062957272387125316) (lf 729169) (lf 729169)) (lf 3162439)) (node (node (lf 819750800968704162) (lf 693629112761401352) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1486237360156401674) (lf 84665214205978) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1144046262788374702) (lf 3506557))) (node (node (node (lf 5033287691) (lf 954855490918711336) (lf 5033287691) (lf 5033287691)) (node (lf 64325524299813) (lf 675618017618608142) (lf 64325524299813) (lf 64325524299813)) (node (lf 14631485652) (lf 1108016358136594468) (lf 14631485652) (lf 14631485652)) (lf 2089087)) (node (node (lf 99516339658901) (lf 1144016570873266234) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548349) (lf 675621310382129172) (lf 1548349) (lf 1548349)) (node (lf 14832853195) (lf 130849669234730) (lf 14832853195) (lf 14832853195)) (lf 3440925)) (node (node (lf 10478164998020239958036) (lf 84670582890522) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1026932878649892996) (lf 1044917583901655062) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 1062960570519355466) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 128104447402121) (lf 7231871349203642138632) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432139) (lf 84670180311066) (lf 14027432139) (lf 14027432139)) (lf 132507057856721) (lf 819744752043212816)))) (node (node (node (node (lf 10872766596) (lf 918823944382414872) (lf 10872766596) (lf 10872766596)) (node (lf 25841409253391) (lf 1044909887320375304) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 1044919783730774042) (lf 114912858300615) (lf 114912858300615)) (lf 68727329169461)) (node (node (lf 918820095555354756) (lf 819750800632234030) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 135802505322647) (lf 8560036925811680657422) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215052822) (lf 8560181054193896308774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105585)) (node (node (lf 118209782210711) (lf 963886879429279828) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 81372048031764) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1044946171204288562) (lf 14832804045) (lf 14832804045)) (lf 3424553)) (node (node (lf 122608365592731) (lf 8559928836122088685576) (lf 122608365592731) (lf 122608365592731)) (node (lf 48933166964745) (lf 82471559708694) (lf 48933166964745) (lf 48933166964745)) (lf 1941613) (lf 3244397))) (node (node (node (lf 2617319431) (lf 918823944650850332) (lf 2617319431) (lf 2617319431)) (node (lf 3288719377) (lf 909801899304763400) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 91267652698148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113643749955258445145505848)) (node (node (lf 113810124972175) (lf 927840490224205876) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 909805195020877838) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 91267653337126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 6789122479188201341064) (lf 1144052854756982908) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325175) (lf 1071938082557018132) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1108016358136594482) (lf 8523603999) (lf 8523603999)) (lf 3375425)) (node (node (lf 1368227) (lf 675614713715015688) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 909809595886157846) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574799) (lf 3424633))) (node (node (node (lf 92919001325701) (lf 963859941058854942) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686353) (lf 8781316789903305113614) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 8187691044) (lf 14027448521) (lf 14027448521)) (lf 8523833435)) (node (node (lf 114910844559503) (lf 1116992774085738550) (lf 114910844559503) (lf 114910844559503)) (node (lf 67624059232299) (lf 8781695092272004923406) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368585) (lf 1044946171204288554) (lf 14564368585) (lf 14564368585)) (lf 3277079)) (node (node (lf 120409073885339) (lf 7896026217641687826484) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 1107966880381845524) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 1107993268660912196) (lf 1827025) (lf 1827025)) (lf 3293511)) (node (node (lf 1384489) (lf 747672307484622856) (lf 1384489) (lf 1384489)) (node (lf 981897982156300426) (lf 747682203894595610) (lf 981897982156300426) (lf 981897982156300426)) (lf 62129856946281) (lf 3408255))) (node (node (node (lf 1171595) (lf 1116985077504344104) (lf 1171595) (lf 1171595)) (node (lf 12617973941) (lf 7305604285601620901902) (lf 12617973941) (lf 12617973941)) (node (lf 1744981) (lf 882796790993469478) (lf 1744981) (lf 1744981)) (lf 115457138711701987074490430)) (node (node (lf 810733705035423876) (lf 963880282359513160) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4094074925) (lf 9076473705580984451092) (lf 4094074925) (lf 4094074925)) (node (lf 14698504347) (lf 8188231722) (lf 14698504347) (lf 14698504347)) (lf 3359007)) (node (node (lf 14832345243) (lf 10805477426) (lf 14832345243) (lf 14832345243)) (node (lf 47834058006599) (lf 82471559659542) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 1107996567195795530) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)) (node (node (lf 1044936280432255142) (lf 8781397851398063046664) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14832738507) (lf 891797393312727066) (lf 14832738507) (lf 14832738507)) (lf 9445818464107209818288) (lf 927831143100301328)))) (node (node (node (node (lf 4630585349) (lf 981874339165716504) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 1107960283043086344) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 1062934182642941978) (lf 114912858267791) (lf 114912858267791)) (lf 66528440148023)) (node (node (lf 918828892453732484) (lf 927837191689322542) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1107986675685179542) (lf 747675611656667150) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415303) (lf 8781559997477323096102) (lf 135804250415303) (lf 135804250415303)) (lf 3252619)) (node (node (lf 117659959279767) (lf 1080981569252753494) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228309039) (lf 9076545763175022510100) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1107996566926999602) (lf 16980353181) (lf 16980353181)) (lf 3195179)) (node (node (lf 8191075032088930599054) (lf 639585922064695304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135164195684672269221896) (lf 1071939182068645910) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68726792233005) (lf 3309935))) (node (node (node (lf 4764852231) (lf 981874339434151964) (lf 4764852231) (lf 4764852231)) (node (lf 3288670225) (lf 1044909888126124040) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 130849266024484) (lf 1712209) (lf 1712209)) (lf 136905775325369)) (node (node (lf 927828394321764490) (lf 1080962877555081268) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622839) (lf 78073110609934) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 111055640870954) (lf 8120901719) (lf 8120901719)) (lf 3293455)) (node (node (lf 7969822190145161560200) (lf 7600869289869380583448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9371806279240076607646) (lf 8707745989688981749780) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 135248118464562) (lf 14967070879) (lf 14967070879)) (lf 3506497)) (node (node (lf 1315079681447600132) (lf 7453160220494521352200) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7969930299079227113608) (lf 9076843001849941131286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1648379043718479918) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 774711505823563816) (lf 110512261243017) (lf 110512261243017)) (node (lf 3959873587) (lf 6124994650483552600078) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 108859436351524) (lf 16174948557) (lf 16174948557)) (lf 68727732084845)) (node (node (lf 1220629) (lf 918836589504331834) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 1062927585170522126) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564270233) (lf 111058862293034) (lf 14564270233) (lf 14564270233)) (lf 3424537)) (node (node (lf 981871590655615114) (lf 693632416597884942) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 42336097181701) (lf 7231817313704694988822) (lf 42336097181701) (lf 42336097181701)) (node (lf 9445732885817342951584) (lf 1044943972986585158) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539273)) (node (node (lf 57727112241189) (lf 891787497707962376) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 747682208726433818) (lf 1679437) (lf 1679437)) (lf 111225898279995991730552880) (lf 3539327))) (node (node (node (lf 13624270987) (lf 810742501865848876) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 693632416128122894) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 882796790993535014) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153061708850118878)) (node (node (lf 1237015) (lf 1144024267454660680) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 693635709831168020) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 1062957271447273522) (lf 6241869901) (lf 6241869901)) (lf 3522847)) (node (node (lf 1302559) (lf 17247977522) (lf 1302559) (lf 1302559)) (node (lf 1468216364308684806) (lf 7453232285785140805654) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 136905372803273) (lf 127551537053800) (lf 136905372803273) (lf 136905372803273)) (lf 3539291)) (node (node (lf 32438747504683) (lf 74770146476040) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906513101) (lf 1071941381091901466) (lf 15906513101) (lf 15906513101)) (lf 1007733) (lf 1116982327450206224)))) (node (node (node (node (lf 1122437) (lf 1144003925751349272) (lf 1122437) (lf 1122437)) (node (lf 131404458745999) (lf 882780301540491272) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491851) (lf 1107970178648277018) (lf 131406606491851) (lf 131406606491851)) (lf 136905775308983)) (node (node (lf 43433863553039) (lf 1080959579020197934) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655849) (lf 909805195020812302) (lf 3825655849) (lf 3825655849)) (node (lf 16577716439) (lf 9076843010646034153510) (lf 16577716439) (lf 16577716439)) (lf 3318163)) (node (node (lf 84628054252200188107210772) (lf 1080983768276009050) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 81371645427732) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 127551134302258) (lf 6376087631) (lf 6376087631)) (lf 3457327)) (node (node (lf 270367) (lf 7231790284410349322248) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 7305793441184017317910) (lf 119310502125765) (lf 119310502125765)) (lf 139104396091621) (lf 3441009))) (node (node (node (lf 1122313) (lf 756694358199435294) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 1062924286635638792) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 107756703334436) (lf 5436465169) (lf 5436465169)) (lf 9445854497302006923448)) (node (node (lf 10035389081661512728584) (lf 837769597188259894) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416524441) (lf 9076680867865308987406) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 7785037866) (lf 5973385241) (lf 5973385241)) (lf 3457297)) (node (node (lf 50031738724379) (lf 7822338307344378200092) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056825) (lf 9076689878363098628116) (lf 1056825) (lf 1056825)) (node (lf 17114587343) (lf 1044942873474957380) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 1324083581899038726) (lf 9076473698983914684424) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1663051) (lf 1071939182874443798) (lf 1663051) (lf 1663051)) (lf 140203907735727) (lf 3391869))) (node (node (node (lf 900812294652502148) (lf 837761900606865448) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64325524299827) (lf 7305586271203111387150) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948497) (lf 127551134302244) (lf 16174948497) (lf 16174948497)) (lf 139104127525053)) (node (node (lf 29139004465157) (lf 981886984287633466) (lf 29139004465157) (lf 29139004465157)) (node (lf 104466222637210) (lf 1071934784827932686) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398212635) (lf 127551536955434) (lf 51133398212635) (lf 51133398212635)) (lf 3244315)) (node (node (lf 10478020867438799962132) (lf 81372518449172) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1459212463857246212) (lf 693636814174634006) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15705342114) (lf 108859839381574) (lf 15705342114) (lf 15705342114)) (lf 3342667)) (node (node (lf 57727649128457) (lf 74774575611912) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285802504266) (lf 909811792090578970) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507192107185) (lf 756694357259911184))) (node (node (node (lf 11611021445) (lf 927836092177694764) (lf 11611021445) (lf 11611021445)) (node (lf 65424633258023) (lf 909805195020763150) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832803989) (lf 1062940778772709414) (lf 14832803989) (lf 14832803989)) (lf 9445881518900173848766)) (node (node (lf 47832447049751) (lf 1117004868713644108) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 81366679322644) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 107760327360562) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 86441664369572614550798358) (lf 5534662808028219293704) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13826064583) (lf 747680009703178262) (lf 13826064583) (lf 13826064583)) (node (lf 1117024664621449416) (lf 130850071937134) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3440993)) (node (node (lf 1417261) (lf 1044909887320309768) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 882790197145141274) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007667) (lf 734173610880778264))))) (node (node (node (node (node (lf 1138821) (lf 819744752580083736) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 882780298319118344) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 891797396802551834) (lf 61028197523471) (lf 61028197523471)) (lf 68727597867093)) (node (node (lf 13758603397) (lf 1135001675037114412) (lf 13758603397) (lf 13758603397)) (node (lf 135802102669479) (lf 7231871352502177021966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 8560172046994641551398) (lf 1761367) (lf 1761367)) (lf 2105599)) (node (node (lf 100615985504407) (lf 1080977171206242382) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 1044916484390027284) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 108859436351538) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 122606218076311) (lf 7231763262812585050120) (lf 122606218076311) (lf 122606218076311)) (node (lf 57729259987013) (lf 1071939182068580374) (lf 57729259987013) (lf 57729259987013)) (lf 15906726091) (lf 3178857))) (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 9076689871766028861448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532684431) (lf 1071947978161569828) (lf 131405532684431) (lf 131405532684431)) (lf 139654554370230)) (node (node (lf 81605370723237347941498886) (lf 837768497676632116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8120639541) (lf 78073513197582) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 9076870032243798425638) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 101715094462601) (lf 1144046257687216240) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325179) (lf 909808493555761172) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1108015258624950322) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 1319069) (lf 5682272789415183171592) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 8560181045397803286550) (lf 128107132035269) (lf 128107132035269)) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 900809546275553310) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16174686381) (lf 74774978920456) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 130849266090020) (lf 5436416017) (lf 5436416017)) (lf 8389615707)) (node (node (lf 11879456911) (lf 963870386754863158) (lf 11879456911) (lf 11879456911)) (node (lf 33539064487979) (lf 8560199055398266290190) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384969) (lf 107760327360554) (lf 14564384969) (lf 14564384969)) (lf 3293461)) (node (node (lf 10404369013426501148682) (lf 7379481348182792060968) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564849) (lf 9076870022348193775636) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 1071964471239229508) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211591)) (node (node (lf 95668787273890) (lf 7305604282303086018568) (lf 95668787273890) (lf 95668787273890)) (node (lf 1486237360290619402) (lf 84665751076890) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1080995317913600174) (lf 3539325))) (node (node (node (lf 2885902347) (lf 963862690173468712) (lf 2885902347) (lf 2885902347)) (node (lf 64324987297813) (lf 6125012664882062114830) (lf 64324987297813) (lf 64324987297813)) (node (lf 1753300) (lf 8188231716) (lf 1753300) (lf 1753300)) (lf 69827243729007)) (node (node (lf 117108525703317) (lf 918844286085726280) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124085) (lf 6124994653782087483412) (lf 4094124085) (lf 4094124085)) (node (lf 14832853147) (lf 1108016358136594474) (lf 14832853147) (lf 14832853147)) (lf 3473693)) (node (node (lf 10537361557) (lf 84671053381658) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276696404100) (lf 1071939182068531222) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66528037642313) (lf 1071967769774112842) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 128104984289417) (lf 7305658325498614562824) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 1107970178647670810) (lf 130305886871749) (lf 130305886871749)) (lf 132506789224625) (lf 837759150552727568)))) (node (node (node (node (lf 1089541) (lf 927831143637172248) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 1062924286098292744) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 9076843004048964386842) (lf 131405666967755) (lf 131405666967755)) (lf 2023543)) (node (node (lf 918828891648376964) (lf 837765199141748782) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 135801968320663) (lf 8781397854696597929998) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384967) (lf 8781541983078813581350) (lf 14564384967) (lf 14564384967)) (lf 3162371)) (node (node (lf 100066162573463) (lf 1080980469741125716) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341807) (lf 747678905359712276) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 1062960569982206002) (lf 16980353237) (lf 16980353237)) (lf 3457321)) (node (node (lf 105014031999119) (lf 8707502788712033533960) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259986953) (lf 882787994900512790) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930637) (lf 3211631))) (node (node (node (lf 4764803079) (lf 927831143905607708) (lf 4764803079) (lf 4764803079)) (node (lf 7583703087) (lf 909801899707416584) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 3355787300) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 113643749955257345633878072)) (node (node (lf 113811198713999) (lf 954862087988478004) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 1044913185855258638) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1107976775986495526) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 7969714099905612644488) (lf 6641539518842936737816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819226783) (lf 81371645493268) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 130850071887922) (lf 14967070935) (lf 14967070935)) (lf 3408193)) (node (node (lf 29140078370853) (lf 675614714251886600) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 9076707893861119770646) (lf 128107132035209) (lf 128107132035209)) (lf 69826572574767) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 981874339568369694) (lf 92919001391241) (lf 92919001391241)) (node (lf 32439284441139) (lf 666610817961197582) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 1044942872669356068) (lf 16174948559) (lf 16174948559)) (lf 8523833403)) (node (node (lf 14026940553) (lf 1135007172595253302) (lf 14026940553) (lf 14026940553)) (node (lf 34638576115755) (lf 1044913186661007374) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1071967769371164714) (lf 16711885013) (lf 16711885013)) (lf 3326231)) (node (node (lf 120407194820747) (lf 9298113888429124780108) (lf 120407194820747) (lf 120407194820747)) (node (lf 9445588753034933305504) (lf 6125012669280108625942) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 8560199086184591867974) (lf 1810649) (lf 1810649)) (lf 3342663)) (node (node (lf 26940786663461) (lf 74769609555976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576194228362) (lf 7231871359099246788634) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 111225898279995991999184976) (lf 3441023))) (node (node (node (lf 1269899) (lf 1134999476013858856) (lf 1269899) (lf 1269899)) (node (lf 12349513876) (lf 7453178238191565750286) (lf 12349513876) (lf 12349513876)) (node (lf 48933972254741) (lf 909818389160345638) (lf 48933972254741) (lf 48933972254741)) (lf 140204310388959)) (node (node (lf 954848893111279748) (lf 1080973872671359048) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4094074909) (lf 675621316153491476) (lf 4094074909) (lf 4094074909)) (node (lf 999920078253801626) (lf 891820483057057842) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440927)) (node (node (lf 12684861589) (lf 17247928370) (lf 12684861589) (lf 12684861589)) (node (lf 47833655336967) (lf 747680004871340054) (lf 47833655336967) (lf 47833655336967)) (node (lf 1621357445551554600) (lf 1062977063193772136) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3424599)) (node (node (lf 1044931881915957384) (lf 747672312719130632) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15906480331) (lf 909811792090644506) (lf 15906480331) (lf 15906480331)) (lf 9445818464106941382832) (lf 963859940119330832)))) (node (node (node (node (lf 2483200005) (lf 1080953530968047640) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 74774978379784) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 1071941381495046170) (lf 131405666967695) (lf 131405666967695)) (lf 69826975031351)) (node (node (lf 1171471) (lf 954858789453594670) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 78068681359374) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441649815) (lf 8707908129171172032550) (lf 119311441649815) (lf 119311441649815)) (lf 3260675)) (node (node (lf 1253401) (lf 1117010366271782998) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 747678910191550484) (lf 4228309023) (lf 4228309023)) (node (lf 9298154428528259072156) (lf 111058862293042) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3244331)) (node (node (lf 8191210140627843104918) (lf 666607514057605128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 82471157121046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1639378441600868396) (lf 3342703))) (node (node (node (lf 2617434119) (lf 1080953531236483100) (lf 2617434119) (lf 2617434119)) (node (lf 7583703081) (lf 9076842994153359736840) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 7784972324) (lf 5436465229) (lf 5436465229)) (lf 136904835801273)) (node (node (lf 927837190414786698) (lf 1116991674574110772) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622761) (lf 1107963581577969678) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 127550328553514) (lf 5973401625) (lf 5973401625)) (lf 3375377)) (node (node (lf 1269787) (lf 7896017195049270280216) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 882786898610257940) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 909834884653596740) (lf 14967038159) (lf 14967038159)) (lf 3522881)) (node (node (lf 1368103) (lf 8559964864919107715080) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 1062931983217033238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13503584177088541343790) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 783718705078321192) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1378133375436881971) (lf 675618012249899022) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 1107994367903711268) (lf 14027432081) (lf 14027432081)) (lf 114852675792889672658288700)) (node (node (lf 29139004497941) (lf 927843788759089210) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949035) (lf 1062927585573175310) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711884953) (lf 1062977062656868394) (lf 16711884953) (lf 16711884953)) (lf 3473689)) (node (node (lf 981886983818403978) (lf 78068681285646) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734143692805) (lf 7305604289999667413014) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 9076843028238220197958) (lf 1925349) (lf 1925349)) (lf 3195211)) (node (node (lf 57727649128487) (lf 909801896485879816) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 84665751126042) (lf 44535388921925) (lf 44535388921925)) (lf 111225898279994892218925104) (lf 734170311808974864))) (node (node (node (lf 13624369291) (lf 819749701120606252) (lf 13624369291) (lf 13624369291)) (node (lf 34638307680295) (lf 747675606019506190) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368581) (lf 891803990382493734) (lf 14564368581) (lf 14564368581)) (lf 1153061708850118846)) (node (node (lf 30238650343447) (lf 954875282128011340) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 693635714260353044) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 1071964470836232242) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 17044242358287) (lf 1108016358874857582) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762355195910) (lf 8560036930209727168534) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 136905372803241) (lf 1108013059870212200) (lf 136905372803241) (lf 136905372803241)) (lf 3318163)) (node (node (lf 1342097980676988938) (lf 882780298319052808) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14832738501) (lf 84670180376602) (lf 14832738501) (lf 14832738501)) (lf 958515) (lf 1134996725959720976)))) (node (node (node (node (lf 10000343173) (lf 756694358065217564) (lf 10000343173) (lf 10000343173)) (node (lf 855780697969049742) (lf 882780301943144456) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 84670583570458) (lf 122609439694991) (lf 122609439694991)) (lf 140204310192311)) (node (node (lf 25840603750411) (lf 1116988376039227438) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825655833) (lf 1044913185855193102) (lf 3825655833) (lf 3825655833)) (node (lf 14967038103) (lf 1044926381203193894) (lf 14967038103) (lf 14967038103)) (lf 3326211)) (node (node (lf 84628054252200188107210760) (lf 1117012565295038554) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 1107966880112787476) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 1108013059601662002) (lf 8523604059) (lf 8523604059)) (lf 3522863)) (node (node (lf 270365) (lf 7305577260705321746440) (lf 270365) (lf 270365)) (node (lf 110514274869385) (lf 7453367393773962166294) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091565) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 783715955963707422) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702673) (lf 1062924287038291976) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 108856349179940) (lf 5436448841) (lf 5436448841)) (lf 1153058409375531192)) (node (node (lf 10035389090458612408334) (lf 900819991971561526) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16711622825) (lf 882783600478027790) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 135247849472042) (lf 8120901705) (lf 8120901705)) (lf 3490065)) (node (node (lf 32437673615371) (lf 9298077833243826683932) (lf 32437673615371) (lf 32437673615371)) (node (lf 1056817) (lf 909808496374530068) (lf 1056817) (lf 1056817)) (node (lf 14966972575) (lf 9076843027138708570180) (lf 14966972575) (lf 14966972575)) (lf 3227973)) (node (node (lf 1324087979945549830) (lf 675614719083724808) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 50033081294923) (lf 1107967979625021462) (lf 50033081294923) (lf 50033081294923)) (lf 132507191861423) (lf 3416479))) (node (node (node (lf 1138699) (lf 900812295390167080) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 7453160223793056235534) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 1108013059601661988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 140754468831452)) (node (node (lf 46732801187861) (lf 1080966176089964602) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752224443) (lf 1107963581578510350) (lf 12752224443) (lf 12752224443)) (node (lf 52232909840411) (lf 1071986461069115434) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 10478164982626875818004) (lf 82472029470742) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 117111747322053) (lf 747680004066017302) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1107994368172539974) (lf 15906709733) (lf 15906709733)) (lf 3457357)) (node (node (lf 89464347826477860678582308) (lf 1107960283042971656) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12249124504285802504260) (lf 1044919782924959770) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507192074449) (lf 774708755769425936))) (node (node (node (lf 13758505093) (lf 954857689941966892) (lf 13758505093) (lf 13758505093)) (node (lf 65424633258007) (lf 1044913185855143950) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295802005) (lf 1071947978161668134) (lf 14295802005) (lf 14295802005)) (lf 1056895)) (node (node (lf 10256632915856673923078) (lf 1135019267223158860) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685058205) (lf 81367216193556) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 909835981346619442) (lf 8389369933) (lf 8389369933)) (lf 3326245)) (node (node (lf 86441664369572614550798350) (lf 639585916293333000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14362935495) (lf 82466727870486) (lf 14362935495) (lf 14362935495)) (node (lf 1117024664621449384) (lf 1108016358405095534) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3473761)) (node (node (lf 59926403964965) (lf 1071931485487185928) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 882790197547794458) (lf 1695823) (lf 1695823)) (lf 8389599349) (lf 756694357796782104))))) (node (node (node (node (node (lf 1335429) (lf 837759151089598488) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 891787497708077064) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 909811794909413402) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727597867061)) (node (node (lf 13758734469) (lf 1144008874291871788) (lf 13758734469) (lf 13758734469)) (node (lf 135802102669463) (lf 7305658328797149446158) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 8781532975879558823974) (lf 65426780905495) (lf 65426780905495)) (lf 2105597)) (node (node (lf 118208171548823) (lf 1135020366734786638) (lf 118208171548823) (lf 118208171548823)) (node (lf 9298010295745849426076) (lf 1062930883167944724) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353243) (lf 1107994367903711282) (lf 16980353243) (lf 16980353243)) (lf 3309863)) (node (node (lf 105014032031887) (lf 7305550239107557474312) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 82471157055510) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 3211625))) (node (node (node (lf 1006706695) (lf 837759151358033948) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 8560199052099731406856) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 91267250044964) (lf 131406606491791) (lf 131406606491791)) (lf 2039929)) (node (node (lf 81605370723245044522893318) (lf 900818892459933748) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825541145) (lf 882783596854001678) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 1071947978967466022) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 119307280507017) (lf 1135043456478969976) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 1044916484390141972) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 129750560243762) (lf 8523604047) (lf 8523604047)) (lf 3359031)) (node (node (lf 1319065) (lf 675614713312362504) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 9076689879462610255894) (lf 114912455598217) (lf 114912455598217)) (lf 9298226494919463764140) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 918823944785068062) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879653521) (lf 666610812592488462) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 7785037860) (lf 7583965201) (lf 7583965201)) (lf 8389615675)) (node (node (lf 14026940559) (lf 981884785264377910) (lf 14026940559) (lf 14026940559)) (node (lf 33539064487963) (lf 8781559984283183562766) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885015) (lf 1071965570347876394) (lf 16711885015) (lf 16711885015)) (lf 3162391)) (node (node (lf 102815008792731) (lf 7896107275837910876200) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548473) (lf 1107966880113393684) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 1071964471641882692) (lf 1827037) (lf 1827037)) (lf 3227975)) (node (node (lf 100066833784994) (lf 8559982879317617229832) (lf 100066833784994) (lf 100066833784994)) (node (lf 120410416455883) (lf 84670180261914) (lf 120410416455883) (lf 120410416455883)) (lf 1144045712696787118) (lf 3359103))) (node (node (node (lf 5033385995) (lf 981877088682983464) (lf 5033385995) (lf 5033385995)) (node (lf 93091568025198314593222676) (lf 693632410759413774) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1786068) (lf 135248118464548) (lf 1786068) (lf 1786068)) (lf 115457138711704186634616894)) (node (node (lf 117108257235077) (lf 927851485340483656) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124077) (lf 675621311321653268) (lf 4094124077) (lf 4094124077)) (node (lf 14967070923) (lf 130850071887914) (lf 14967070923) (lf 14967070923)) (lf 3490077)) (node (node (lf 103914386186389) (lf 8658042922) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276964839556) (lf 82471157006358) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642281) (lf 9076870052035007725642) (lf 66528037642281) (lf 66528037642281)) (lf 3539279)) (node (node (lf 128105521160329) (lf 7453232278088559411208) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980293) (lf 84670582964250) (lf 13758980293) (lf 13758980293)) (lf 9445818464107210014928) (lf 900809545336029200)))) (node (node (node (node (lf 1409359877) (lf 954852741401444376) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810447) (lf 1071931485487251464) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 1044919784133427226) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511255)) (node (node (lf 918828892453732490) (lf 900815593925050414) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 855785096552431766) (lf 747675611254013966) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16577667287) (lf 9076689888258703278118) (lf 16577667287) (lf 16577667287)) (lf 3195139)) (node (node (lf 117658348617879) (lf 1117009266760155220) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341791) (lf 8560036929110215540756) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 1071967769371164722) (lf 14832803997) (lf 14832803997)) (lf 3522857)) (node (node (lf 122606218043535) (lf 8781289765007005958152) (lf 122606218043535) (lf 122606218043535)) (node (lf 57730333745221) (lf 891795194289471510) (lf 57730333745221) (lf 57730333745221)) (lf 68727060930605) (lf 3244399))) (node (node (node (lf 1543626759) (lf 954852741669879836) (lf 1543626759) (lf 1543626759)) (node (lf 3288703017) (lf 8707908112678497615880) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 111055640805412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775456473)) (node (node (lf 113811198828687) (lf 963869287243235380) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 1062927584633176078) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 107756703334442) (lf 5973401685) (lf 5973401685)) (lf 3211535)) (node (node (lf 7969822190145161576596) (lf 6346436649659320827928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 1107966880112853012) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 135247850012722) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 1315075283132653572) (lf 7231799291609604079624) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128107668906121) (lf 909809596288811030) (lf 128107668906121) (lf 128107668906121)) (lf 62129856700463) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 1080953531370700830) (lf 110511187435657) (lf 110511187435657)) (node (lf 3691421747) (lf 666610818363850766) (lf 3691421747) (lf 3691421747)) (node (lf 14027448465) (lf 107759924707364) (lf 14027448465) (lf 14027448465)) (lf 69827243499579)) (node (node (lf 114910844559497) (lf 1144014371850010678) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638576050203) (lf 1044913187063660558) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368537) (lf 111058459639850) (lf 14564368537) (lf 14564368537)) (lf 3375385)) (node (node (lf 120409073901723) (lf 74769206878216) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 693636808805924886) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 9076707920249398837318) (lf 1810641) (lf 1810641)) (lf 3424585)) (node (node (lf 31338833174565) (lf 74770146426888) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173263995018) (lf 8781397861293667696666) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 111225898279995991999184944) (lf 3473791))) (node (node (node (lf 1663115) (lf 1144006675268616232) (lf 1663115) (lf 1663115)) (node (lf 12617949332) (lf 8781343811501069385742) (lf 12617949332) (lf 12617949332)) (node (lf 51132995510293) (lf 1044926379994726438) (lf 51132995510293) (lf 51132995510293)) (lf 140204310388927)) (node (node (lf 954862087250813060) (lf 1117002669690388552) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8389107765) (lf 693635708891643924) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 909834881834975282) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 14832345237) (lf 8187691041) (lf 14832345237) (lf 14832345237)) (node (lf 47834057990151) (lf 7231871356900223533078) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361843598065704) (lf 1071984262448529512) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473751)) (node (node (lf 1044936279962468488) (lf 9076545756577952743432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323589) (lf 1044919782925025306) (lf 130306155323589) (lf 130306155323589)) (lf 9445818463007429755056) (lf 981874338628845584)))) (node (node (node (node (lf 4630683653) (lf 1116982327987077144) (lf 4630683653) (lf 4630683653)) (node (lf 105015105872015) (lf 8560172030501967134728) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717255) (lf 9076870025646728658970) (lf 131405532717255) (lf 131405532717255)) (lf 140204444672215)) (node (node (lf 25840603766799) (lf 963865988708352046) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 882783596853936142) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 8781695105466144456742) (lf 135804250415255) (lf 135804250415255)) (lf 3285391)) (node (node (lf 13745439023113) (lf 1135024764781297750) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341879) (lf 81367216242708) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1062977062656868402) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 8191210140627843104910) (lf 6124985639985762959368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 1107967979624480790) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1639371844329504812) (lf 3375473))) (node (node (node (lf 4764917767) (lf 1116982328255512604) (lf 4764917767) (lf 4764917767)) (node (lf 7583703057) (lf 1044909888528777224) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 135247849406500) (lf 5436465225) (lf 5436465225)) (lf 1153058410315186392)) (node (node (lf 927837191354310794) (lf 1135006073083625524) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622745) (lf 78073513263118) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 129749620244522) (lf 5973385289) (lf 5973385289)) (lf 3408145)) (node (node (lf 32437673631771) (lf 7896026202248525037592) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 882786899012911124) (lf 499761) (lf 499761)) (node (lf 17114587351) (lf 909834885056249924) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 30239724216359) (lf 8781325793804024987656) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262138234951729288) (lf 1062931983619686422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1648386740299874350) (lf 3219847))) (node (node (node (lf 900803498022609028) (lf 810740302842593320) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538661834789) (lf 675618012786769934) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 111058459639844) (lf 16174948553) (lf 16174948553)) (lf 114852675792889672121417788)) (node (node (lf 46731190542357) (lf 954865386523361338) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949019) (lf 1071934784425279502) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 1071984262045827114) (lf 1794139) (lf 1794139)) (lf 3490073)) (node (node (lf 981886983952621706) (lf 78073983025166) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1459208065542299652) (lf 7453178242589612261398) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1876131) (lf 1062958371496099910) (lf 1876131) (lf 1876131)) (lf 3244363)) (node (node (lf 57727112241161) (lf 1044909887320260616) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688581) (lf 882790193923702810) (lf 51132458688581) (lf 51132458688581)) (lf 132507192107241) (lf 734172510832263184))) (node (node (node (lf 11611021451) (lf 837764099630121004) (lf 11611021451) (lf 11611021451)) (node (lf 34638307680279) (lf 78068144439310) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368533) (lf 909818389160411174) (lf 14564368533) (lf 14564368533)) (lf 1153061708849987774)) (node (node (lf 47830836387863) (lf 981896879892283468) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 693635714663006228) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 107759924707378) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 86440483642843358226989070) (lf 10805526644) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1468220762757849094) (lf 8781397859094644441110) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132506789159081) (lf 1071986461471785068) (lf 132506789159081) (lf 132506789159081)) (lf 3375457)) (node (node (lf 1342104577746755594) (lf 891787497708011528) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 15906480325) (lf 1107970178647736346) (lf 15906480325) (lf 15906480325)) (lf 1007735) (lf 1144003925214478352)))) (node (node (node (node (lf 13221568645) (lf 774708756574732316) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176731410598) (lf 8560181037701221892104) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532717199) (lf 1107970178916728858) (lf 131405532717199) (lf 131405532717199)) (lf 139654621749462)) (node (node (lf 43432789794827) (lf 1135002774548742190) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639543) (lf 1071934784022069262) (lf 8120639543) (lf 8120639543)) (node (lf 16577650887) (lf 8781713119864653971494) (lf 16577650887) (lf 16577650887)) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 1135026963804553306) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 81372048080916) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 127551536955442) (lf 6376087583) (lf 6376087583)) (lf 3195187)) (node (node (lf 270361) (lf 8559955857719852957704) (lf 270361) (lf 270361)) (node (lf 128107132035271) (lf 8560172038198548529174) (lf 128107132035271) (lf 128107132035271)) (lf 132507057627309) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 810737553727979550) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686383) (lf 1071931485890396168) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 111055640870948) (lf 7583965261) (lf 7583965261)) (lf 8523849851)) (node (node (lf 82209907429036952849072136) (lf 918834390481076278) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 8560181040999756775438) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 8187691050) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 50031738740763) (lf 9298113862040845713436) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 909808496777183252) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 1044942873877610564) (lf 17114587295) (lf 17114587295)) (lf 3293509)) (node (node (lf 1324087980348203014) (lf 6125012661583527231496) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 43435877294091) (lf 82471560314902) (lf 43435877294091) (lf 43435877294091)) (lf 140203773255855) (lf 3441021))) (node (node (node (lf 1812062219) (lf 918826693899681832) (lf 1812062219) (lf 1812062219)) (node (lf 64324987412517) (lf 8781325797102559870990) (lf 64324987412517) (lf 64324987412517)) (node (lf 14698602709) (lf 127551536955428) (lf 14698602709) (lf 14698602709)) (lf 140754468700348)) (node (node (lf 10182836931263069331460) (lf 1116994973108994106) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12617998490) (lf 78073513803790) (lf 12617998490) (lf 12617998490)) (node (lf 67626072629275) (lf 129750157590570) (lf 67626072629275) (lf 67626072629275)) (lf 3293467)) (node (node (lf 85837127663781805736280084) (lf 882787998994300950) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377247941) (lf 82466727821334) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8781695125257353756746) (lf 15638241477) (lf 15638241477)) (lf 3490125)) (node (node (lf 89464347826477860678582280) (lf 74774978265096) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724082885) (lf 1062934181702877210) (lf 114912724082885) (lf 114912724082885)) (lf 132507192074417) (lf 783715955024183312))) (node (node (node (lf 11611119761) (lf 963864889196724268) (lf 11611119761) (lf 11611119761)) (node (lf 34638307581975) (lf 1071934784022020110) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 91267250143270) (lf 119311307415701) (lf 119311307415701)) (lf 1056893)) (node (node (lf 10256777031044749778950) (lf 1144026466477916236) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091061) (lf 882786895388770324) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1044943972181000242) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 86441664369572614550765582) (lf 6124958618387998687240) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14362984647) (lf 882787994900447254) (lf 14362984647) (lf 14362984647)) (node (lf 1080992018976014504) (lf 135248118464628) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490145)) (node (node (lf 15906250925) (lf 74774575661064) (lf 15906250925) (lf 15906250925)) (node (lf 61028197556295) (lf 8560181047596826542106) (lf 61028197556295) (lf 61028197556295)) (lf 8121131061) (lf 774708756306296856))))))
set_option maxRecDepth 524288 in
private def p32106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197a32ec6870cb90ede0d483b69d1f069c751472f83be0cfc397870b8f5a1c2a395c72b067d1cd619f87370e6936de0c080b2886301ac061808c885b01c475a42258862152c216422184420d14112497980be36da4b9c0391d1d25b64b689730bea25e24b6c5fb0be625b2767c0191d7136a60198da88d2b1a540014ecd9c960dca765c01906b1386e00d8e1a9bcf379c0df46b38eea1aca72bc0191cad1dbe3b2879f0edd3b2600c835a9d8f36543894ec5807237646c3478f8f4a1e3a761c06709be0f12760c1bf0d33000c34c87069d6700e47594ebf89d611a275ec4eb07a13aee0c081129d730ddc3a2c0030e8a1edc3474eb780a202ca75ac181016d1e363db878c9d6737340df4eb1870a0d5a6d5cdab03ed36de0ba802f0d63029c0018db70d613abe0ce80d7054e047a3c9c7590f250ede22d824b01a10ed61da8551076d3ab618286609c2711247094eab88a214142a945d38d06174a754c50d0cbd3a9e17886569d4b1bac3674e59803e157c72c4ea382120ac47484ea18ac20d8a74fc56106cd3a7626285350896154a74dc5830b8d3a662b9857500b11dce1a8843d07b91bce09f8649049a2fe21c9c4b706a20e4a174c19d05d204ec0af44e182f613843b986f29d2f12d407b811a9d2b19fc27c860b0cb12c8e12f826516451aee2a286bb02353a4e03783ca9d2313240974e8f8e1206f2746c02500151ef63de83589d17008470d475389420df235fc6bf0e6e1d4a744c7a10d7b1e0435e4e87846e111c05e4e858a02399c73f86589d07067c15584c1023639bc3164e818a020bc432c815f1cff1f0c373c7810dcd1a9e35386f29cfb0b640fb4e7b8972067415580d7023e1b840af4e79803a002a73bc2a5033a130406a811a8e1b1e7c3864e75867e047439786d38f5a1b4a739c72f067d389e713833e8d43067c35047c98da61eb435c47278f921c9a3bcc77902c139c61558629023e39be3d886d78f021b5a736c22d0ba939ae039800a9cd304246f44e6785e2058a722c6071c8939962a280bd0d461df2731c54502fa1bac3bb46bb8da61eb43bd46a38d461aea3b9c6a70ee539863cb86eb8f921baa72fc02506cd397609081109cb715ec0f54e5987560d8a72bc35b1cab38fc0d84e538d4e1afa3dece3f035d1b8637087bd0da11e76351879c80ef01dc00547518f5e1e7c3a8470f8d4e1c3a728c06f0015393e03a800a9c9b0dd4725c3591c931ce43a14e47846e111c2ea4e4585de1962721c7a90f771ef43dd4e419b7a06f271fc6fb0e7f1dd439f46a1823e1b4c35086b901811b6635386d89c7b018c1e04e3b80e2055a71cc2dd02ad38de0c081529c6b045c719c00300921aa43464dcb808e1bfc354c7b50d511c263848dcb06e938c6250837e9c5f01c40054d9b84ca366a716c6850a76154a715c5750c7938a619f862b1c4f1eac3974e1d88a23872712c77902c51da6036808c88e715143b484729c4715146f087c70eed38660d285091c313886193823b0382087270fc1a505ee0c7c1a64e01864e38026c2c34b0686361270ec35d0765386e036800a9c3314bc2a9439b889614bc70a839b0aa60f1c70bc4cb06cd17be34585ee9c2b140c28283669c270f1c215472d8e5a0cfa708c52f08d10e6e225839b0aa5383e26284649c1b0bcc16e4e0b8992133c2324e09835607a21cdc39b0855381e0d5800a9c0b09e45894e0380da022249cc67d0d0224e2700c1c1051d1eae35087aa8ef3151437087bd0ef137fe6f7815a8eff161c2ad47698ef21ef43b446a58d4a1dfc2a24dfd8a9210aa3afc7810ebd37ee19f8de10e561f1e3e487c68d931edc3644df983d207260d581c88db71e9436d4df785ae32ba392c55f06c9099e13386e30f5a1c926fac55d0ab537ce17d826a9be30bec120834c8257069c0954def8dce0cfc352873298e331a42fa8c709bdb0c7c16d4deb8ac2156a098c1a709a604c26f4c1a7026136c61788db09bcf029c6f2c7030f4a1ac2335c67d0a4619aa6f1c67d0a4e19aa6f0c67d0cd536c633f8501067e058c39687058f7a1b82365c6830ba60cfc3ce879f0e6103f613c80fc8b2b19fc34185948d2f11f423340fd81fa1b2c34b870503791dae3e4876a8ec31f243b04dab9b5636c26efcdb30e2537763828ddb8f221b2a6eccdc906e51d2e3ba874a9b7336e41e24dd780ca37446cb46918d22000a6eac069078a36ac0fc4dd380c2082c0fc4dbd8dea1bfa38cc06b1b791a7e34f87189ba31c5c34dc0030d331a6c34c4da79b4e0dca6e7c69f0e11373638483771b971a7c3a646af8f6e1aba6e4c74b0eea1c1a3abc7a50ead1c5600c86938e2a06bc34986f88dfb1a7c37e4dc780460f9c1b34da1800636840d94dc5807206f26e1c20d03e937060188211037d36fe1c283729b7b008c00546f58f6a1bd26ddc02508fa03c2390c7910e4136e600187571b6f1e943484db580d602d26d9c701037536c603483c29b5f00640d74dad8eb20f126d5c7170eb31dd43ac4da9878a0ddc6d3cd950ea91ce63da87389b4b06c46d1c0031b431bd43da868c9b3f01ac0054d9d87b20d6a6cdc015036536660df8d8b03f1365e03281f89b2b1edc3a24d938f4a1c526c8c4a108d1363e1068d891b1b06fc6c5c7130e031edc3804d8980ca08340fc4d87807206fa6c2c1ab0439360e22182350ad2174a6c0c1c103d5) (ReplayFast.packedGroup 6 0x25b27d7c40307893eb6159863c9f570ca4085853903313ea629e853f0b8d3e9e12082f505c13e9623883589f47018434e4fa187a6022a7cfc44d0b7a08fc2f64f9d8a72064a366c10306ee1b343a64f9b8a6a0d327ccc3230a66053c0ca47bd80321ef279bc2791e6d3e5e03580c3003610c40458f95860205c27c9c5c1015a170a7c8c4c70c753e3e25184649f1b04140974f8b854a181c314461d8a6e0cac30e86769e530f947944f8989aa0afc0994f87898a134c0884f8589aa04ba7c1c4d50c793e062ab857c9eff0cbc2e04f7d8bae1712755c5050a16119a74ec5d70b4925b64b68eaa9c3f25b474e439b92da0e6a70cc96d1c311ca64b687288aa725b470f434d92da154a170c96d06990b7e16a82d915e509be16f834105c109b6137834704d93dee00d81271ed13de601983729eef0f4c7bac3fd07993dce37a81ae9cab006472a83589ee30f9c72c4f6f90da21a42c788529edb0c743344f6b8132025c1e04f698186015a372c1611b061a8c3724f678556130431587af8ba61e743d74f6585b207e27b1c5d31d1202fa243c487050225ca6dbc0711b6d10c600d84308d7f1afc1ca4f4b802a3d2a7b0c01906ad36ae0348daa9ebf01840524f5d804205940784f5b8f06165a7acc1d112e53d5e03783ce9eab01d427583ce814f1acc0534da7880200cc6d38e3c9ea7080c0464f51804a0d8a6f5c5831bd53d3e35186ee9e9b074c0dd4f4987ee3d227a5c26503610f0603483c09dcf160c2ad43c19dce0f027a4c0231d413d1e0ba80a69e8b074c7834f43842200c40dd4f4180be1a6a79fc86910de16b442a4f3d914216ac44d47158e2a07da345c68b1e773a246c14f3980d20f0279bc69903793cd63ce87ce9e67161403783ed07993cc63b287ce9e5f00b47904f2d9c920dca795c5830b813ca62c283cc9e4f0acc31d4f258a0613b2791c32d032d3c863a283729e3f0e042bf4f1d864e3c6e15882909e3300ac01a89b09e2f1eec39643c387b20d6c1e1846b09ae119a78acdd103ed3c4e04d80be9e2311ac2324ead80523ab2230c46b08c13c3e1408a569e1b00bc57f41418d2a1b740a04f0b88a617ba784caa7070e260a783c03503793c161c389c69e07171412580b49dcf3b9c3ad472587561c92736c46b08cd2bfe3488eef0eae39b2390c7210d29024e0498013001e2bfa049c9d1002e2652047c093000a023a1ccc41107313c0600d805a9df73bec0454eff88223bf61cf837a852b364c0fb4293852a0d0c1494efb8602080a77cc13f014d138628f84e09db33b641ad4e6d870239b277bc27b13593bd626b8ef3890a11a2778c57f0af60af431c4db588ae132c1d840c5818a36d2777ced906ad3bb6014800f0d293bae3a583748d671acc38b4ee9847a087a773c69f03e90e661cc837a9d2b074474a4ee5841e07d2392c01f0e493a460088e909dc71bc419f4ee189ae0f1276fc20b006206fa76ec03906e91dde3b28776803b048400e805a9db7006400889e29db31ce40014ed785223b56158810e836707f40d94ed3841607d273dce7b0cd127161c889c49da304046ed86949d7b11540684eb589aa03ba757c7a90f7619521fac3f506cd3ab6007869a9d530f6400983569d4f07f474b4ea3806e0dd2736ce6d06f53a5e0ec8e95802206ba748c0290d353a1e10c81c49d0b08142e485c49d0707d4740c1cb040a071273dc6a50fa139c6109871b0d1939b61fe83c09ccf1a3c6ca83749c5700cc7154e4580da05940aa4e2b88020dda712c5d10f3a1dda270c19b09c138060ce8e249bff06746ff4df1833a3a126d8c6811ce11ede1578e008f6b13ec73d47ad833a3a023d2c19d1b611e7e03a8ebc8f2312ec757478b8d023a0a1c9c43d07251e1e0cf8e968ee713dc3b947858cfe3a9a3c0c6811c891dd63418e6c8e6f067473346898d1238aa394c2b51be118b6340862c8c571a043154161833a05820afc19d02bd056e0ce815a82bb06740ae4163833a058a333c67d0ccd19a633e86688177068405d46298d0218a2060c1a1018102f60d080bc8b9f1a0c2e745cd8d0617322eac6830ba9047e0cf811e8237067c08d4119833e046208ec19f0239195633f86548cb319fc32c46578cfe195a2e8c6830ba11c7639b871c8dd31cdc37446f18f021bc234ec7290d391b3639486cc8dbf1dd436f46c58eea1b12356c7750d591d963cf87648ebb1e7c3ae471b8f3e1c6a3b6c7ad0ed91d3e3d6874e8dbb1e4436e46c38f221b0a3c1c7a50f151df63db87868d571edc355477b8f6a1e122a2c7830a891dde3be85448e671dec2a247318eee151219fc733067d1a36398833e80071a34001469d8d3a000a347c68f000505e60cd817882f7066c0bd417d833605f20bbc19b02ed02fe0d080be82ff066c0bf4e138a5e384a343c6871d51391e3438eac834f069c7484e1d85de3a526c1c1a11d0d0ba627a82e88d171a0c72341a589963872068c1a901a105c60d281708333068c0cc4195834606522f6c68b0bd917ae34585ea8bd31a2c2f445e78d16179a342c6831b0504ce0d38132825b069c096412f834e04ba0e2c1ab038918f6344863c838f06ac0e341c38356070a33dc6850cf518ee344863a8c731a2431c46378d1218da0c9c1a30325065e0d181968cf31a1433c46778d0a19da33ac6850ce919ce34286728cc31a1c330465f8d0e)) (q (ReplayFast.packedGroup 6 0x35b62e590349a7734ec2af85611ad9316e2008978976b31842ae8c5a97632ed42ae8bb0a1b7148480c50d9833a067c06f50ad80ca42b2650d01d1cde047264ccca10aba326286bc7ab203943565a1855d168135866b0855d1ac5301e2fa8c06970f17d45c350b9802a42e2869cd230aba346a128cda10e2e09440fb50b58a7a0652608d0b503a61bfc37a90c29817302c2ae8c109fe3074c7f88f4ca1a3099469150cf848a17ba866c68503be1c3c3d150cb84be097458d50c9966a005462750c78032005c58450c58bf6317a861c01504ba06c2796c3871e594276016909c9ddf00b477750c183fa1bec38b8e839d0636ba7bac3d31eea0dca81ec3850e9a1d041b98f77207942fe38b8ed2a17b101475c4f4180663d0269dcd410aba34ea85dccc517fa0b4c67d50b984ca368285bc1fd1b3506ce00a825d036542d613c8f44a167030c02a50b180664032857c05f1e4142b616981f6850b0a140e44f2d9e5a3eda855c38513ad07c60e281c9055e07c2854c5fb13e1429e50590a58bf628da620cc4103ae3082851c5fb13bd42862f98c4aa13f17d450d509d806e26b284dc5fb148942662f98a14a0fb00b484c4597a0fa165a0e3c28d038d355e2fd8ace9aa7354c2ae8d569f4b003c1c38fa4a1330e1c1b94f5b9eb61cf284bc3871d9940d62d990351e99425611e82e08efb172c0fe877ca127004400a899aa1230cb40ca508f870a1bd439c877b1b5e40f42c8856c87f30fe41a6508d8a5e3c92845c06900ce299a844c16501d926361ec898c9d7b0914125808c8113022475e809085f70bec101508784d60bf4076508583fa01946d05083856e13246f4507785fa0bec83b834905fa0bec0688088a103130c241507f806e1a6a0b7c16f01d941f63c186f8a0f70fcc066808ca0f30eb402c506f829641ba83bc09108aa022283ac31f05c10fae1f183eaa0e7078c0e350718742015a837c2f702e13e6e2468fd308c9252e1e890011f35250619685c69263252c4a080f71261250e2998192926b29b453783ff14d524b6496894301ea24d2836ca5714aa0b4c528506b856204ba496c0fb01f224b2834c08b0602023282fc46520be11a2833c32d033141960b780f0a0c72ac412f8ad6a0c308f40685055a0aa293412e8ab2a0bf140c241505d85ea023a82dc32f0cf11ece35387b2a0b3141c32e50579c1604ba0ffc20103fe0b8282ac25f04ca29227e0c41707a23f041e650538a06142c1e7505180ce1a72827c3851db9413601080eea09701bc206904987c60f32823c49108c94116281834c9cab0e1c0e88e5487d70fac1a6504392da0f421bcc4c906f1410611f821c9ceb067c73a4e2583423892714c19f1c511c9e0d087269fbf018c7ef40a780c2029a79bc0351e6d1b3601b86cc85330c2c14c50278342409a807c437201d11060d084409fcf00647f34df185e237c26d8c19f1b6140de11b9036a05f08b48174ff387ca3fca6dfc0331b7d40a627f815c9ed3006c7b447ad8cfe1eb280ec4c12051402e223901c9fd714047f541ef8b0a402a0f6c1ef069607b27ecc4c11fb13fe60378ff89efb160c7be4f8d85623e3281fc03903751e1628087848e6f140439b4689857a1a22808c3292021068e03981a29ff70cc47fd4fd786623f5a7c1c2bf1f053e1615f8f849f8f0c947e34e478a26391a81ec3851ec140ee20282111d6540e61a2834b051d40de22380bd1d12407281ac78f0e0540ce25e85650c5540c6283865e8d1b08e410e429985ca0a64346502f8b5e174a816cabf15960ffc562502b86960d241345029855618aa813c2e704621cd27f7cfef0f4139d626082ab1ce907060e0821ea04b1a8c05e50238b06175c2e15021893e11a26fac5831be93fde20f8ff6a03f1844759501d846e17422ccc5990ab5389611b84471c49406e2c2806f07da0f3a393c2a70e4d38a615584c11c513db62958f6c9d5f3abc3164fef8d7a0302393c03d04663fbc08f42838e561c9c14150198e661db424450179fa60d3280ac50902e1291e5238ae29f2b14247ca4ed380c23b4a809c01907b9404608585390329403e25885210a893c0678080d0a01b017c34e500b87ca0f3a804c0650d39401e01c869ca00b0df4225837ea0070bec13440a7814e07e2800c3cf08920f423bec39103b23a5c2b6877d0ded3ffe22685ec9f6f004c7db4ffd8eb60f1271bc0051c6d3fee29f867687eb008c1fa4ff987ce0f2a7fbc58707a13fd600d8d9e9fe73ca40d4c52f079d068e0d481a3083202ca7f8cdbd035d3fbe3698e729fdb14ac18e817c9fd70bc432a4fe98d52000a7f3c7390dea0d6406c81b09fcb07040f44fe3870e121a7f0c3a306f5291e523817515dd3f7e01984011d713f7602d8055098a11641a64dbf880a36fa7edc237088e174a3e4c2ab098204743e480be8883110427b87329fb30aac3144fd78a7e06627eac53308d13f4e26584c306f93f4617f86869f9f01cc20c83cc9f9b161c20f83cc9f9711640684aa995523f2c201840519f93f2e68784011a053f26198853f032d2aa65588aa907fe2aaa2d1c23f0b453f1e29886769f8b0cac33b4fc38b82171c11f85ee9f830dec1bf896d8a5a25b27dfc4570bd93ef610c81c899e333fc1c38cf09f77142c1a64fb98a7619e27dbc38706ad3ed608b80489f6714bc29a84689f63078c0e2496d898a) (ReplayFast.packedGroup 6 0x3eea846c465211a11a2349c69303ed395e5e18bdf17ae0f6472b478b90021e2c44e51759182002a838c3a122ea41c2240c48108c946a66e6903ea2d723942ad50978026425a240c48122d5425624090949f7712047dd447f890211fa8c6c481235145fe240917ea2f312048bc494b8902252a8bbc481231943962409176a0eb120483a50178902405a1fcc48107f1411624090e487d712041f54fc189023f020ffc48103fd3f762408fdc92db12044b64fa789023e9a70fc4811c3d0e6e240839a9c5b1204716472989021ca21a6c48106990b8624082e09f3712041bf852f200a11947cd9044a3b3133431e4ff780e63fda739c67d062e39ca8ebc0731fe51d160198744a3ab043c3a9c2b102650e761ce8752a3a715841f28f29000a0d8a71ec4011c7947461f285850b41473e3f181b70fbd473608b8eed0d86037a0a2c4df02893f360398fcca397083c4bbcdd103f1050601781750281120624085f50bf625da8e4c0330d353a967528176a38f11f423251c59fd2011a6e5c1d11b9606f2384cd8700721c228e1c0390d3240fa6c6c20b1b1a374a8e0cdd11ec946fe00b869c9dbf3b7c6e951bd8ac2169a8ddc3e51d4146e63ac8ee0a29f3b4c76fcd8b1dbd1d163a28f789d2f009c6d18e969fe3082c7f849718056453a4b5c20b207d12064b585f312e111fe23f84810699069e15d81a6a36f157c2c04eb5899a3ad28dac073016d46ce2668464a317133c8c551b187620ee400f8e9ea35f2a2454683ff150d46b616c91ab85aa2f128d4c4c30a1a0d328d3c3290222064a17fc2ff0cbd37ee293867d046e16ac6fd51a5822206528d1c6230ced468607281a68d7f12f4020856b0d7e02fa1cac36b072910261b584089e6b3cd4334519da3364674005519f83560a3a8cec7ff03e620028cdc807001542561939094a333211400551979086002a721ce430c5946560e2828ea32719e430f519180de39e2498c2b1126139a61588e68a31f0c640be5075855a41d289ac031226906ee10681ba92631324734492d925a24c28c6c5030a620d326decdbd207d462e074812ea02f405c2174bcf994e2f3c26f8c92a2f3414c8bc51898a0a0f1c2765187979e05d45bb50b5816242d405a518588b617b28c1c2a10e55460607181708e3b1c743e94049802e1aa40e88fe7009145fe193823f05c145f6268863681c3045c00780e0a29315748a4517b8aba175c343c5a50b420c0c34351798986252a797c38d1e5d45de28184c30a5a0d328bac44f06f545ae8b58364a2e716042bd82491c1145c61948290a2df09bc16e832302a545b6004816502a531c60d58c70a2d70d9c4b68466a2d314c42345167855e07a28b2c557056a0ae42c05163914e22ac1b588ae9f770d941b184c31f753bc62ab8ef0a2c30544299815499830f9c1b14c6b99820844635458f913621c42c7889ea2bf082c1088cb8a2030b544e44f59870e3d626d4c0631b5138963418e249f6b003c7da50c9a23e4402863d0c7219141ee00d907a9be319fc6f8515d8356386a845c063211540be21c902e9fe716147f9504b8b0e412a8adc20b14fd0de62698378a2b305940a85157856e09aa8aac2931115454e1068ad6a2a30b546484417882e0dfa8a7cda31d29453629a8624a29706ac73541a380e6068a8a4c5d70af5451e1c28d1c9ef70ebc7bd51458072365438083731e3e40fa4b9c38503a625ca144c4c30c45085e14482170391450e6218f33187d45060c780b2838709c40e581c29cfb019473e4db39b661a3a89fc06500d23022218c431142944f669385851a2944ee29b86729e3f072c78f5139855e0a4289bc05b00ae091c0f551358d323b7a899c029022e0402898c2d719c144be16a8dd4a1ef00c416a806121ed44b65bc85f916d9390672081ae85f7090c17d512b818626ea2cbc597035d389e71386289ecb01947b251298a6e19e2230c46106b1443613e910ca24f017c0178175224b449434a4f5b80c23d6a0a2c05f005e05d40a28694a087410c30f51259bb6040a4efc2d513bd448e6f0817f22431a9c3e94d8980ca0b4c34d87171b11447e2fc85fb1af944762fd8adaa23717ec5ad51198bf62eba88bc2d517a544565fc91138be62fd2888ccbd0bee32fa887cab70be62aca7e7c6230c3e3f3c1bf4fb580523ed27e0c5871f8144365ac827917a1442e16982d71871363e01a8d8ea21344242f885f71a61442669985f31a5d441e62485f71895363e16982791b1d441664185f71901440e2fb8bf8a20334ac2fb8d2ca1ff345487ec5f31a2143ee034820d1d8300d413c8ec098a7098462950e783a600c48734f5b80623d6a87cc32f0b7e3ee287bcdd11ba543d61408b2ea04f0a6c8134979841625e2879c5f5151d43c658685f516211d46315875107290fe61f983f8a1df07f40fa50ed80ce01946594ad399be157466c4acd95a6157456650eb868e04ba874c20f03f1439e34c8f42a1cb108c209834ca1c71294211837ea1c30d1410150bf894a10841bf4e8383fa3a0a7adc69b217d3b6601a8ed886b73d6c1ad4e7f8186022a32ac6551cfe1cda36ec6790c41051636e814488330c9c10e41a3834610626e0c2791b81437e16b8cc8a1bb07f485650438c463f3e1958fb888333f3c20c837b20860dfa81ac1d703753ff6033840121623ff27d6c6251f5a187a6d4c4011b51))) (q (q (ReplayFast.packedGroup 6 0x7340e7859d0cb6140c419850b02de208c41c82ef0c0609242778007035600240f581ed06860a5c15782bd057600ec8fd8825106e03ac3fc86570c0e130404580c30f7e087482a87ab0da620847c5811d041609f463f465b907209240b788230a9a13bc0d5882f0d12387441b87bf054a12e436987750ac607ac0f682bb00761fe406c811e8b3b073c00380090a2216740484603849205bc41184ef000e06ac1a381eb0ac615d42bb8837105212f43ba88390a1a196c3014775854a1e043038e42839f155c2ac85a3039e1cb675585a0839f05bc41185a310720bbc41a81cd09de06ac38f850b0a0620ac0e78833087e0d041a4834703d6158c39687990f76195c324882705ea481a396c1ab0b9a1dd42d4821f10411c7e003860381e20ba20e7c16f1046168c41c80070c0603c42818833039e209c3248d2704be35e2301c16f05d2208a0e6c5a303991676181859d0b9f091410145a38a1a141e283846685d30ba412e90d085d32ca412f8b4285a32cc412f8b4884eb48540e741cd839a09d4281850b0413486c90341cf801245ba0e6c2750a06483c0b7800902aa073442b886d103a216c433813b0c922fe412e825f24210736004850b000e02440e781cd0a0605bc277820905d222dc41188a505e2168c16682d085d308240e681cf05d2238441386031be10ba6004850302aa13bc17282d104be0b4c16a8c1c85a300240aa82d105d219fc2d188330c92195c4b78f168b4719fc0ce872d0f761c143c282d902bd0ba641c891f033a04ec17489611bdd082628181cd039e168c004815502de082445b883911c2247c1328df28413073c0e680090a060554285816f09de19fc38f819d05e2082445288b1027619243c28bf90f8a0b3439a42098cfe074c0e781cd0356097413286590f721f043e287610f3a1cd410482d111b6234c44689690d1a08e42d480950b9e23748fc88d512b3146c3d2c435077a101a168c2cf05a22fe238fc50302de208c413883304ba09943248d308b4705bc27783090b461c7c33f87a51046209c41982ef04ba0994324896f1e2e19623d2c67f02de13bc0ce82f10e5a1eec38286590f0a05843c8c26505b2229238fc00902aa05bc27788b71072238448f82ed04ba067409d89611bde05822d1c00902aa05bc2d188b71072238448f82ed027637fc4b282d512c1168e004815502de13bc33f87a51046209c41982ef0c92195c3e2873512de0b4c4b1427582de09d42d189110c0622b2300cded05b6230c19081b71129168e2d1827502de001c078860108ce13941378b3105be238430588a48c0317d413a45a384ea05bc13288b70c0222b213ad20f02de1e4413a8857103a0374431427582de001c07881cd039e074c4ac8275116e03744884275833a05bc2a684ef035619fc17886590f721f043e2876b0f3a1cd418482091cfe168c12e8275059a22b4451825501ae1c7c40187011d1e0ac47c6906b1b0e22bc148883f01e61494257860d0915168e2ab81ab0ab2348c68d895b043e25a42d14e7f9112037444a4969835608e410f495b8b52175c2e788b301ba24324acc1d3039e07340b78557035615644118839105e06b4177825d0cfe387440f89691a46346c3e28735061208244108239043e3aac442c5d70b411e460b7800701e2483c2a68547035600244ac8b43165a256c90881cd039e07444d08791104620e441781ad04ae387440f87c50e6a0c2410488210d1a0fe473f479182de07440e781cd12b62cb45a1895909de37c445b8911035a095c442921702be1b8c37386d3067e1e4418482751032233415881fea42f04d416988e105ea0b6c6f68321119a06dc44f521190da37c440e520f82de483c9088265116e208c90f8503243222c409a813b242d487e069816f0a9a22b430280d7116a200c7c282bf1f1e18e290cc16f116e06ac004850b0a0622c49039219243b140c90dc00905ea45ba903c007240d484690781ab2422486c12e8c7ea43705bc27788b710460bc432c87c30dce058290cc8a502aa19245e9451589ca1452908d20f02de04d4908825d05a6485e13788a4a42b0bd40485211835631fa907c16f241e4844909c007035603c45885211a41e06ac23d8b10a41f05bc00381ab0bea2c3407881ab08f62c32906c20b03a22152905c2d303fa349a8fbc00905e645ba0b7d1f702de4826284846682df3aac003816f240f0024048520598262f240fe8be6a407238446f860511ad37ce09d8c1d17c60b545fa405380a638220b7d1f7000e09b46f982b702dd480601d811ca3ff001c004881310320bc432c87c30dce058409a813b05b6466a8fec2dd23351cde48e89270e6e1b9c3e187850c920b7446f51fb8c920b7441351f9835616f410f42fb800e002404582fb012147de23d826ca3eb20e42c9882aa0e3001c8384ae983562ba458882791659220e0d581ed10a61ffc441887d000e21cc077860901b2478c58481d9168147ce4f48a3504f6282a154c2a90ace18aa8f8c237017d04ae15b812aa3df009423e8480a3db18742e351eb86fe4014297834c8ea7043c08984cf0ea547a60c0810ea3cf054c17b82dc837f00d40df4ddd806a09e40dfc1bf1bba040a8f2c121021d478e8ef89cf13b609844ca51e1945617d450451dfa3be28441328998a3bf097c12e89a0a3bb28cc4eb825f1415476e29a83630892) (ReplayFast.packedGroup 6 0x5bc13a81cd000e30b461a826120ca2bea13ac5a3052a09d40b788b7039a30d43298c38852b0a54904829507b609bc272846687b705bc0e688a507b61394289d1ad08e3312c8858bc887b705bc4528823116e073400488b102aa04ec3248bc8852b07340b780090a06143c14a88a50e3e055416982d517910a56287850b0a06155c2ac82952436169a14ac50f0a16001c0048091000e002417a8656839b05bc00380090ab207342c58471052a150c1ed81fd10e6144c281850b0a1e414c454808b0486080c17a88a502aa0b4c16a8c0907b211e45fe4513852a05bc2898557039a162c14a816f0a860f6c0fe887307ea22b445b84710a9e153427781ab07a6163445982450bde080c2b182e306020bd441188a505a60b540b086e30dce1d3c3e18feb0c0a22d4344857310ae229c1a884b7087a0e5c0e885151799150e0e6858b0e6d0f6e14a816f07b6144e75588a887b705bc14a88b7039a162c2a780070aae16342c988b310e609142f7820306020bd42ce85031c2a22b41ed8351114e15cc45a86050a850f6e661865319890a5614a83db08f60a5614a90cb08e10a5675581cd03fa11c412e825f000e155c36f829506ce0f6c59a83d908ce135c6d582d505a10a5636f81cd0b16144c238825d04ae097c2778007001211ac281850f0122022c121820305ea1d741ec829511fa1954415475d8012143c281815508e2097c23c8d490c062fea36fc47104be00242ac86df20a61cf62fd8d688dbf11c412e825f0ab20f6c59e84e31ead1a4e2dc8fb888e307342c5869308e21b7c39bc5110a2511c675581cd0b16144c0b788a90d2607342c580070aae002445b858d0b2622cc439824504060d1c18082f51046022c38f85031c2a22b407884710e6e138c592473782de15340d5801501ae200c09980c3009e229c1a88c731eb62a9a238ccaf197611c458b4693839a162c0b786931d5622a439b88730b26144c45b47378b1605bc00385571152144c1ec88b70b1a22cc122820306020bd438f8e1519ee194c67d471f914a208c45b80091162055409d864917f11a4e75581cd0b16001c00485130d261cdc06982650a06143c048808b0486080c17a815519760824698860389be1c7a289c0070012144c048808b0606180a39bceab0aae001c1b381cd0d26099467b83d911ea0374904882a8dbf3aac36f86928e3f0b6446d46df84ca00242ac8d1109c60f3a349c16f000e1a4c8328693039a2cb436f865305a11b7e2ab83f516423aac23388fd09c60f645924693839a00242ac846b20a6142c28186df08f62c5c5928693052b01a40fe83d90cb623f447b873d0c920a5236fc47b05a11a4e23c8b208cb700646ce46578116180e1218202839b180c23d81cd04ea432c0e685fd04e9180e0e6827507b6432c2feccbb04ca2c5a1edc16f000e419213ac16f000e09d483283db02de09d445680070aae119c24084e504de22942fe847115e22c7c16b8b168bfb32bc66282d717ad09d60b780070012142c286850f0a0609d42cec8b1104622dc00488a502aa04ec3248be687b7337c755854308ce143c1ed4543997605bc272826f19d62f8c16b88a487b705bc41185570012156428685030b4e22c490d88a502aa37ca0e6c1cd0a1e4822104caf504ba2fd20e7c7170dbe050a0e6c16f000e155c00481cd039e168c10483db0b3a03c445685fd0482080c1fa834705ea38242a185051152022c26e80511006229c06b8351166517f675592068b3b0f6c0e785a302de082400380090a16140c13a8543916222dc00488a502aa04ec3248c1287b7168c2ab855907b6142c28185a7243605bc10481cf0b4615642ab83db0a1616840e6854d0d1222d428188b1001222dc45281550bfa37ca1edc1cf0b4608240e6816f115a155c45b854d0a8e15641fc85a109ba1a2440188b501ae18146f842098b4608241ed800702de150c07582e88a8708242d181cd02de0f6c38f850b09bb0aec00380090122022c120804d1c110f6e2ab85590e5908260e785a3039a001c0d58009049208241ed82bb00a638240f588f1009a158c2ba8927097a150c06e84dc8a870a9417684ef0a8618b43d4870502c5150e00380090c121376488850b01150f6e0e785a30412073412481ab10320a8c06a83db1c1207ac01d85630aea249c260811f0dae1ec431585f10c590f6e0e782090b46206406a82a3000e05bc07581cd03560abc15e88cd124e13042ff8b2d162209e413d8e771cde18a2104c1cd0492073c2d181ab0412158c0f58343068e0af415d83db1be2181c305890f0a061cda1edc4ef04ca035406e880f0a0647fa104c1cd049205bc00381ab041207ac15d80eb046308c412e82651a3508c65a0825f164d082633f81cd0492073c17684ef0aea15dc2ce88ef046208243e087c30eba1b9c1ed88fb0a16243c06e816287b71b9c176819d09de10f435283db02c21dcc26e890f0a062472104ce1d0f0a243c285850304122472118c1cf05da07340e5854f09de150c25884b7097e2454487881721ca142c15d891d11f6382401d804d0fe608c43c282098c92082446f42318f821f0c351875d0dce02ec060901302c20184118813b0d251676277800700121dd425e84c10972202447482bb0a163824026808a839f07340b784ef1046073c2ce88390c06158c2ba8577106e20a425e87748c07)) (q (ReplayFast.packedGroup 6 0x23d601d82bd057e1ff4003855705720acc26384d1099a18d475a8111107221741be836511ea2e7e1c3838d173d2e963fe885901b60d34716853d0a6a21bc086883510ca18545cdcb9716d2097c5de4b75889e112c5a1c7db168300fc42e4b3d800e00240464b339366256c3f188bd119208cc25f856913ae09743504b2784fa09e44f74b1d835626d44d381d313512c2e0ec8b74960b239c22c87ea960731040e881d918f12bee020880895f32be40eb8b0495eb231c458824d11b527560e989d495df00fc3ed4ae1940a0e145034add835647ca540c1d313c60e144f2499783a6265a538c9d3215627424adc95b139d280616b82d31405277e430885d06d621924d9c03d00861f9a4d2c9bd136626ac30189a492df0bb40ad48e9897612fc4744965835631c416a89f092b706ac4ad496399e20e341c88cec92b727840e98a0a923f27344ef89ce923b12641a6491190aa06b443848fd84f209ec57548fb90b2010c45e48f5835620c441c804313ca281c4ce89d31822287a41cc85901f2219241ac835118a03d4425483581ee03e4420483197362e941c889b0905320a4418836b105920ce06c80d5105d1f1644488b70356156429a852d0a6e171c45588b1117216c43208ca68f871ff40db88008f8321d403f88248f7f21c403f88208a230d1c288865e8f77092406d81ab09920aec1a685dd03d51ee60d591388ee7182415286288d133ecc34443c183fa0f02344c7731faa1dcc1bf80a50e6e01a400480b70dbe1a240d587730012029405b86df052608143dd80950a2e1cdc034803504f221046cc830f05860b4c16a817d0de21f4433388cf0a621ee23ddc77306fe029439b80690012312468387c10f7e0b0c3dd80b30ca6030c50947bb8a6606243dd47c180121564102820d016e3ea469547bf8ee60dfc68380a50e6e01a40fc87130e02361c13887bf172e063c08947bf800e002423484e90a6609bc46c80fb232d1dce05280090a5a14e429b80b7040a1dcc3df81910012055c3dd47bf835603cc14980350e6e01a40048279118e21044678d990586193c09f87b982ae307a3b9c49d0cb11a263448ba683230024137832123cd029639b81ab0012156405281910a5a14e429b87b90442170411f8419043a0c840ab87730f7e1f043018c03094e2d623e0cd5d094e2f023dfc00902ae1eec13c88410bf605d460f47bb8e6e34cc3018bf68f73064429b80a50e6e06ac2ac85c70f762b0c55a8ad9094e08343dc47bb8ab2064429b85c7014a1cdc0d5820b1126100c6ac8d2b094e1ee632c82930f5309e44454191814a1cdc2ac837f1586082c0c88893080635648b485c6832302941bf8ac31a0e15240d580090ab208846c2819105262e9c13c88c508d214c429985c1108208fc07b8175043a2014601832122b204ba052c7a9014a06ac11080090ab2121429685390a6e170411f821d0642055c3b984011b52212448488d50c9e04fc60f47738e6e2b843018a70814b06ac3d482210b521ee40528468832306ac11085590ee614fc0c88755a0821702052c401040a00e428b873700d206ac26b85310a6637541e289090dbe212418787550eb619f46f082930d5e1c0434f87d31182029481f90271da51ee655a85f515b91ea639b85590f72082c10687a88f731564449840107fe1ea656c85c70f3314dc8b44785873e0d323c0c47708c91dd606d837d092a4112095ca01186e32f458e825d18e206ac1498b8904f2045c451812b10091dce0d58559021e1b7c08985c705620cac148475d84da458a39bccbd0bea33a2396c8c506d622f238fc4cb1c1d1b8e208834c8dbf06ac0878f1d02251a260d58b7916d2002405b80b3040a194c8954659972e195e2fa8bbc8cab1194296846689331264708837e8ca7074400891c28c0306ac01d803f007a229c42b85a38af207b22cfc1ab0aee07b22cec20b041a40da2c9c0e508c9153e0d581ed01b6001c004804d0576049c0f5834d04821124046454381ba03643fc4515800e00242ac83e3079a143e227808a8a0f249c4888609116d13be003800911b604e48cb447b8aae1144229857a87eb0ed414a847b13a2274c1c283f488f706ac14a81d718460e441fac8ef0ace23b214ac86910d6159442e4275848238220e6d1a7032d058617c82dc81b7001c00480db0a16143c0e681610121073606d8503039a0a541fa82750c06137c616910b11b509d606d847b0ab200248298275039a30fc581826118ad0fd606d847b04ea07346258b0b04c231921adc8e30b62223214ac0db0a0611ec004850f02aa09d40e68bc5178e0984577416f9ff60cc4251819482c3036c287921c81b7141c13a816f000e482407881cd0a2a2c2406d80dd052a119c272826f0a26209a06dc1cd0a2a244406d816118c2164c2a7416181b607ec2ab85591d56169a06dc54304ea05bc003920901e2073428a8b09105e03544078911188e09640d58c27052a13bc43e80db18c219642cf87c30dce20bc10084dd02c2218c09a82d30c02235a06dc87d0a86172413a816f000e48240788557039a1454584882f01aa203c06d81ab184e0a542a680090b16173c7ad83f5068e2a04627813306b6030c7d04543922224342a1858d0a9f3aac47a4543839a155c28a85590e5a318228ac29504ea073423384e504de144c470860b11ad0f6e1308c42852b) (ReplayFast.packedGroup 6 0xa0c3978007035600242ac834706861c9c2e28b0308b6115c12689b323f9075615f82b3057a0a0c39781ab06960d0c10f81d50cf61ccc3ce886d129e200440485af0082205422d87d4929f010c4d9888f08b616bc476486d901a010c473479d98e206ac3998b030012116405a879d1073200401e87de8f3b083c8794733992e0764612467b857e0af4141834b068606ac10f82b30e5e07542a580090ab218c433d879d07021164228839f016a0f343998b050fee1f7c55485b10bea328a399c1ab007a203439988008f3b155c0d580090ab215fc1bd845b08a626cc05a83cd101a20043ea8733813646ba397c80511f600f422c87e283ab1f0c0db8043007a223c22c87de8233152c14181ab05660afc1a583430a2207540888733043e1b3c3ce86310cf61cbc0db81188f3b06ac28891dd12b62c740e98279139a08344454733857e0acc0ea811103561444141834706861ccc8ee895b163a074c13c82dd123e22ea399c54b068618c433b830a83ab1ccc3ce8119850606ac15982bf06960d0c08c81d511420c2c10f479d8a960d0c30b86768e6706ac28885510a960a0c1a18205036e1cbc30b86370e4e19ea397c2b30232233a393c5590bba1712288c72713c1075646781ab068e0d0c4ad8727049a06dc13c88e311422c7416d8d850302043208cd1e301a60a0c00381ab0012156415982bf052e0d1c1a583430a2247744ad872703a607544a789db139a096c08c86cf0b82176422d84531ea504660d585a9043e0834400888b04f239cc36981188e4f27b412f89ca8a2319f48f180d3050606ac15982bf052e0d2c1a185630616087c3678511112623044068313045206dc0cf89e113da096c39745118cfa0a0c06d82b3057e0d1c2d885ab1002222c44d831708b615cc2f187df111e198425f889f05de1c9a185c5590bba1702141c0db000e06ac15e82b905660afc1a5834310ae0a0c288886d0c6e26e4430830b0a96300c3ce8fdd043e19ec42a886f0b621b3e4ec8a3f141d0c2e15e89b910c21444436863705060afc3fe819f0572215c159885901b600242ac829706960d3428b830b0ae621a4341843915c204444328839096a2e6c08e86150d9e1b4c43786eb0e6614c429f83d110ce20ec5ba84db062a05ea570c86910c21ff442c81ab0ab214dc29c886f0b82043441d85ab01ea2e4c5bb827b17350c2e28b87fd10b2001c02d885d23c60c2c25f80d30a6e14e408f886f1076269c367831701ea3c04375809502fd26e6436851105720af442b855705660afc3798ba490db0a0c15c82bd10ae001c15982bf098e134402d830a8de71544225844d0afe18da288c28305720af442b82bf0ffa001c15982970c6614445d2844f0896113421980550fb6217443491e3097e08dc06986a08a2318cc15c82bd10ae0acc42c80db000e002415f8347068626e4570805b08b20d3428885310a7e197c16e8867107621b442d81570de5144631980db13720afc00382bd15c2016c22c834d10c218c415c88570ffa0acc42c80090ab221bc31284a5095214e429683b110760f4443380f516ea0ef442f851106ba21b407788630c8203645764b7597562d8412f8b9095c326e4319863105060ae415e885701b60acc15f830b0c2e2b84577c49b06992b8643791dd10c2001c2ab855908b6115422c88690b820d8c1bd885d0b5629c45708a3f84be28fa4dcc2bd10c218cc31882830572215c06d80070aae00242ac82b3057e0d2c1a1805523c64774077830b0c2e309c4d38539069a114c22b83cd10be0d8c1bd885d14e22b8422f825f10ce0ef451549a78fb6001c02a88610ffa2164004810d107602cc07a88f5813225ea185c7fd022220e44d389ad04be26e2141c2bd057e1ff40cf82b910ae0acc42c8297068e0d2c1a18bcd16ea23d4306863115de116422b87db10d208dc3418c270c2e20e416e885b049a0c2c1728282984f21a43ed8861035600242ac886f0b8216ac10f8855016a026c8318a7e95df1ff45ba8859000e155c1bd885d007e1f6c22a836312c6093416e885a91eb0af415f87fd179a2dd4430854b11ea0ae442b82b310b2155c0d5834b068618dc3ce821f0cf6215443785b1184e15fc42e845b15dd309e42a8861035600242ac845908a20e7c3ed80b5079a026c5548a8d04f62b623cecc030ac6152c3fe819f10b215641a383430b523bfc2ee85c5095621a47788d85021a1a0c22c81810fb60b6c11b8fdb10b61e7414c4c038ac6152c21987fd10b215641a1811110ca20e45cd861510de19ec2d485dd0b8a21a47788d8508b202543ed82371fb61e8435e80bc979b23d415c82bd10ae0afc3fe82b310b2036c1a68bcd180604444328839173618548b4886e980723d45e68637057a0afc15982b910ae2e9443080db069a145c3fe8859035615641a583430a7214dc296810d107621bc43380f5062a300c42e857310d217042d58bb9172609ec5bb4c038cfa20ec430803b033e155c0d58009070212fc01f84370afe1f6c1db8095016e05fc10f86ef0dd61bc42d487650e621f447b684d9080d2f3615f82b3057a0ae442b88f5174a036c1a6851700761ff442c81ab00120d2c1a1860d0c622f3425286170a720ee4437883b10ba0c5c07a803f0fb6034404a80b702fe087c37885a90fa237825e6c0db069a45a43124ba581b60d34716914d1749)))) (q (q (q (ReplayFast.packedGroup 6 0x47744ad81d32145077e0ea81190506036c00382bd05720acc15f82970ac618d4318834d0c6e23d40ef82db0ae6016c1d18805114622f48f184bf01a603ac08f81590daa1f0438681ad045e078216dc1df057e0acc08c80db0c6a0d3447a86370c62075414182bd05720b6c17783a38d423bdc4dd42ef8696046431b82bf05660ae415e828303aa18d431881df05b6034406d834d0ac60a5c40288c11192058c054868485b73bc406d834d11ea158c2ac8297068e0d2c1a183a305b61e642e042db81b606ac10f86010d9e058c0db889b046a10e416d81e10e161e6c2ea858b0cc2080c2c742db836e22240038911035a080c03f87bf1e66030c07580d511fa2aa20b1c8a31192222c11a902f0f421e8c373870f03c206b443a80830f8222fc17680d509fe058a0efc56303aa0a0c00381ab057a0ae415982bf052e0d2c1a182db11462304288805b0ae6232411a843903be1c2c3cd85d3205e16a410f888a85b718dc08c80db0c6a0d3431881d5000e155c0d580090ab20af415c82b3057e0d1c1a583430f86016c1d583a30ae62b8417785370a5a09dc2e083d11b0a195424180eb22da020403f82db0b4a19843e28a3f179e2bb45bac893120a16b44844aed955209341ad4a3f8ab200241e8890315ea2aa2177c0db069a06ac2ac82ef01b60d345708c7111ea001c0d5905f05ba03ac03f89db106a44b24edc0070012467247ac10d0a7204423e1c1ab01a2278459389a9031e043231bc11901b618d41a6863103aa0a0c00381ab00120af415c82b3057e015431b89e10a22228c4ed8b271b0a45044d446378232036c31a834d001218dc57080b28d4306ac5938281142518de14182b31b0a473c15982831b0a1b3c15f82bd0c02001c02a811901b618d41a681d505720a5c21d86370ae61a84451888b013626444be825f13051a8611989db036e478c44780d3097e1a8231bc6cf0ab2171431b889b036e2322367c8c1036e224a31bc6371146222c2d786ce8c6f276c0db86cf0b56228429b853f022220d447a883c8c031f0c40241d582320a0c06d82bd05660afc01d886d069a07543008805101a1f540208809077215cc40a89ed1b0a1f0c31b49ed835600242ac834b068602d4059821f0a7e170231bc1ab0ab236142e288390b5e026c54646018232036c436834d03aa180401d82830356156415982bf007a26cc3f187eb077218c42b987f10c6e14dc29c82770b821fdc08687d91b0a16ac07a8839036e2dda31bc03d0fc604443f680f9173618548b487f6877318dc1dc84a506fd21b626391b283ab0d2c08c803b01a207542e482771faa1a162e48277035600242ac834b068602dc177c21f22d217020eec2e505de23820eac5490696046401d80d1012a180414180070356002415e82b3057e0d1c1a181dd0c6e2c0c0ea860d10da28fc02188fb11da09342f785ed13da234474d85a911e60b6c05483171bc604d43429198947f02540038009068e0d2c1a18805102a09342f689ed233616a440d8ae105b60c5c6f187fb026a1a163e886f11fd9077628b834b023200ec06880950c020a0c06d81ab00120acc15f8297068e0d0c2b18685100a203440a89ed103619f418b8ae1016e1fec10f819b0b52175c330820310321ffc17781ad045e39cc395870b0f8e1bac0ee8de3050205fa342c6310696046401d80d10c020a0c15e82b3057e067c02186850ae623ec51f80f901ea23ac29c8844947f27b447983170cfa145c0048a3f016e2b8629c8fd4947f025406d80070356002414b834706960d0c10f80a90bae4664330820302fe23c443c86eb05de08bc39549ed835600241a583430a7e02dc2dd821e8d0b232413b8111122603e45cd861522d22492300c03b02320a0c06d82b905660afc1a588030c02010c3f088a701a213441a681d50ac61a142b988b28d0b145c4558803114606ac2ac834b0686172411a843904ee044445780f90d0a22242e281b70b5e2dda342c0950356087c05485a9107e174c18a8e6102fd09de0d580090ab20d2c1a185370a72170410f80b683ab134431b90e30771046614182b9057e04640ea88030c02010c3f08459114d046615f82bd0cf60a0c00385570012156415c8119115627b41bd88a704ee116c22a88b30afe0f341b188a90ad2285c50f8a2706a2458c1de88ad08be22c213bc2bf05720af433d8119100627b445384bf11560acc451855108660a0c0d5829706960d0c3f089db0466361410f80950b52253c05f863712b61ad435c86bd0c1a1f1c36987a1023a1a1413b88b31bc616ec45c49ed857e0ae415e867b0232200c15988a30aa210cc14181ab0ab20d2c1a1845908ae1f84459823313b6087c3ce85c10ac618dc30b8111115e03e458e49db8fc222ac0d58009111202d40db809b12fd1e760d5834b0686361410f80950b523d8a33dc00700aa116402d41d58506002415e82b3057e0d1c1a1872f0cf636140ea845908a202cc3ce863113b60744127910693b706ac4ed824d2209276e4ed803d13d9276e004800713b6466a4f6c009000e1f944edc2db1373051c045479d88b20afc15982bd05061cbc00381ab00120d1c1a18b03049a0b743f2803d233507560ea82bf05660af4141872f03560d1c1a1894f160609343ce494f8aae17742bf479d8f3a010c16e88d08f3b001c00491fc8cf7075415f82b3057a) (ReplayFast.packedGroup 6 0x397c7a8844b08fd377e15b918a86af0d5c7bc4b67805a0e1c1ff8f20961f15a48664ae380d6030c85a494d9f4a38fc7a5493f84163b4c0188dde838308ec19381c0927b003c8e6493b82ca380a3c7c0611e86362c772470380c243ba2d9c4051e860844381878f0b651e36389878d0c9616da3d6c0b3212202d2335c1d103b22c3a176cb6716be098457142678c2a19aa0afc2a305da0354133815e89fb07240f540dd8c1603743d644f789ee13f427c84fb127913f627b893b0a02253227bc4f709fa13fc49f4f5784ba09945ca454d8a9a020c436863c968706b462640d781aa035c45649a7822a2d0c4d34f13849207aa628c8fd15cd31364cb8a7107220e1c6284c23845200f4789499793a231340eb8c22932b267c4cb899488e710f427b8472857f135415f863a8e6707440e989fa8b3315c439989ea8ae307440e98a308a9b15c41a4834b0c7a15342cc86608cd70c5c335476d8eda1222758c67d0a4618547114ea3898a131c8a44e499d62392475149f793ee0d3c4e68c71035627ec0f683b503a63d4e1c2885c9e9f14bc29980b681cf0a34311811101ce3e22751c3851d453cae3118621064a44a2777ceef14053c7623c834c9e2f022c7ca808c9c970e14725904e93ff17d44ff4f0586860d1c16e4ef7889611640594ef1806a4142777c5f313fd118620783cc86e30e1c009802d06e20f1424284d708c103fe6ed80fe9d8f31041ba4eb59fd20112755c4e907713a6e267834c9b9700446e546c1833e068400790d9008a1aac36046e388421b8a6d5c0db06fa40147c3834c8d8f113c6d546a98d521b1a747c48d06993a2683b826a9cff3e742344e738a5a13b2737c4550b4939862fa89a09bfb15446fe407983c601e2721c0631f5d127e24f8ae48a070dfc802852f0a063f4c1a64e1d870e3bba175c22f05d60cfa05ec0bd1e9e1c2a70cc13902bd38561908fa6947f013c51f4e1185e641d2707c52f08920d32231c6730a6214dc2314e078a6a3eea144c4cd051101e61d5801f1cb2016403c8e069c0b0fdc72c4dff86820d2410e4df380c243a26f8c46708ca138c6f7c48f069937b623b90469bab3b942028ec71ef136ae05690609b4f08ec0f4834304391db63b687cc9b3b020c14386229adf00941b18365089211fa4e2c9c51abb0e1478249c5938a2ffa6acc27b1eb1352e1d6805699e3421c0774ca385fa09aa62bc15306460552627c5fb0bea35a2621c5fb0bea35fa620c4851e220d62613c3d91b4d300e3a5873f06e60d5e7bb835696cb13ac5b28468979b17ec2fa8d48894312845724bab8bf617e46a54ba5a10603b25b2c55509d601d48bc8466966713240764afb819202ca572cf9b08d128fe11e8fca8d9f0cc436749b3820a06623e2c249055e0b823e1c04f0261102621b84088d77067c27d80d70d750a9630482a48e3b378438e82128f830aec0f447bf862a14a40bf416391fa058c57247a3865e19da3cec25d04c22f1a3b9cfed1cc23f6a387c47908cd1c36262834c8c5b46ac5e1459b9fb63a243184473896e0d4423942a5854a18b22ccc59b0b3115c62b885ed1dce17ba2b8c5710b3617ba385c30f02f91bce07a829d023912e625c87728a33146480c4441857e13546f4439388821d3c1c9432386460662373c1050d9f14fc0ca46a19c6e38ba342c50b0c6f11441a6463585ee4172319c4d5057e18e2204c521081118c622391f08bab13241a645d381ee0472288c0e502650ee624d84688737112470c42ef8422083455242db85e60c8417042bd8bae3caa15ccf290ac207bc1cd91ba856711d41a641df87fe08346ea408381063ecc0ef42778c2a225a0efc08301b60af415982bf03be201414188fb04ed0a0e268844b069909de15c82b303be228c15f880501060a0c06d80070aae0af414b805b23c63ad41a68433089e11342bf8b3283bf020c14180db0aae0af415c82b3057e21b41a68433089e112c22686f30cf615fc0ea81df0fc222cc13b8569114d09de11981ab13d21e740db888883bf256c0d5851104f22c74251811083ab26cc57d87d482c709f4702411983562c9c4ad40838506036c0d582b3057e04640ea81df02c6020c4ad8277069a18cc2638b2702222c7213bc1d503be0a0c041895b02c604640d582b905660afc2a488f507722c741bd82790a222794401916301ea14e441f408382c6077c08c828301b6001c15e82b905660afc1a5805500b613448be834d010617b4336849b0c49020e47a81ab068e0d2c1a182ef04ee087c0418803115622cc44485af036e2ddc07a80f9107e14e4457408383560bbc10f82db0ba6020c0db8c71041e2a0c12f8a8e8107036c2ab85591222080c041865f0b41174e0d585d3049e30822e9c1b70d9e226c2d5879911410b6e16d8c25188a09e45b242db83c2074c6b7825f1a3107860f08ca282c7077c0ea811901b6001c0d582bd05720acc15f834b0686228c46081630a22015402d84d122fa0d3416d88c905de087c44585af194630940f0c25f18f9058e15f82b3100a230415c81df03aa046414180db000e06ac15e829706960d0c0f0805500b613448be834d05b62324177821f1116058c0e982770b5e456c619427786960d0c0d582ef043e002413b80b70a7e1892177c5590cda170216dc34b0bde17b43368e9b018636120f0c2b30572228c0ef81d50506)) (q (ReplayFast.packedGroup 6 0x4534554483782e2039423344ef8166109c277482383562a2c565820d153916660d58009016608842b8882314fa16644be81d312fd0a9641b82a490871124217849389260d3241bc00700b23e0400480b110461f6442a88690b5e21823ecca270b31025e3ec88490fd6025c449482f90861f9404b888c90471f6436bc5191125168e2d1898e8ae306ac2b846d1801202c4003855700b215fc31e82a51e7e289c2cc85191112223c3ef804123b9166653e898a854b155c2bf800700b206ac1528a270b323162152c5570afe0024058883b0fb6215414a8f9a82bb1b4436b87050f6205744118837054a20ba90bc4c308cd41760d5905c9ae3180490b497384f625ca1fac6210ab2171c1bd8557035615ec5ba81ed07ea2164435829510de18446b8521793b631c290ac617095545ce2ab916522e548462bd90e2858307b41605013898e404a650c27904f63282907c8cb0ad622f2443c4c10a361dda440c22d046e1f7a419c87b110216ac44340d79066035c411520981ca04b2591c1ab065a087a4a0c5590d9e25040ca4b01960234145918c3c903309b440888171006202440c880d0c0e0dac5808d04a40f155c0d58e0903da09242bd51ff8662135430c91a4a3fb0e3442e51fb9182222c2d888cea3e706840cf87d4a2e30024121823901693c0e0048559042a3c0a28cc211041e31c2278c4f10a310ba642b8f6f05d1035e41980d710052d060d59170814b06ac65280a51acd271e4e38ae983aa1f6c5a087fc938f155c2c091e3116a215c45388a512b615ac4fd82d3138d242e0d58963160621723fcc20b10a90376401880f0ff2037440c48c5a14a256a2a1c1110c46150c46288171006203c402860910662ba2462c8c51196228c461860901b22d1a462c1ab01f22de46288b9b01ae208a2a1c111122a231448588af0c12150c57451f1974e2e6c8b148338a8620cc40751eb8356478c08b866aa39f001c076826ca39b3d5c57345718b3215c461281d718b143861a090e0a35b189431c51ab88023c828c5c1ab2315469e346808ca2df113c8b7519da3de0ed28c5c0af0441410647988ed0b5a223a78dc1ab06523c6a494d04112522452774c1ab065a3ba21fac1ab0b320fd462c5041a082246430888c4a2fb0ca43dc4a5f83560cb452f4a27944e248c2b488ee944f159c2b588ec93a706ac0ea857113aa0ffc4f28a1f03a6274a4eac1ab144e27544f34571835627642b889eaa2df112459e512d808644b28adc5671ecd1f2601e87c8a29b1f8c12687e4a283089448288c911ba22cc1268aa8a2730e1c0e88c8a8a1f112428751378356091c02681e8872b12c41ca4ebd8012001c2298ebca25b06ac2b58c4d225728bc0fe89faa20f06ac11f821ea20b02d47eb50f38b1640da2c8c591206d438e00381ab21c543a6430840910b9438e15d805703d9428e22d90a2a1a304443f687e30fb61f5407c8b0aa19b1d8420450ab8bba155c2be857b0476112c39350a38ab2113c58780a90b8942462b58c9a8f4b08dc0db829b0f492c3e0d58559089e41742e247a580822c3a3bbc7a509e61dda843c03b0b35420e20a80090ab202d422d85c4819710540048215019602d283bc5dd0aae06ac2be857b075a07a257dc1ab001208ec0f48afb0439297e11d821e94a706ac52a8a53041a297a3ecd077107a026c3ec5077814602643ef507596e610045294575810606ac2ba4e9988b6020c00381ab20d63a6478945758aea3c4a835c00708b6115c02c50659852076464d4a6183562e245bc820b14c1418e00480b1089e02da415c4f509e620aa830c5570ab2112422685a0a0bb08f410e5047870e21725aec1ab0012087c110823d01652c7600381ab226d1dae3b58488961706ac58e8b0b16b93e567ca88350ff52c2e0e88b0a96c720f407b880096bb06ac58e8b5d03ae2d8a618ce0b0699273639989cd03ae30c264bc5570b02115c7c04a7d835629f40eb81d914e931f6105820f192d29f60d58a7d03a22a2a541cc7d0356411c5414c7d8356082c1078c7ca09f31c48af8a94a08f08345584b59969a09ec5ac460f9142183c44e4c5391c6183c46f4b019602097412f8b389603314c58050418c1e184c467492992521854465502786fa13447d04f0f83563c3c5415013810618e2802c45b0b813fae62480070aae00646608cf8975b1a245d64fe981f609e446c82d318e13f2e1be84d31f413b5676a81129f5f30a412f8ca885e70bcc1344fa181b647aa76aced518c306ac7d04b078356103420782208b47074454643db8356168a174c2e9160e0f6c6304b43835621a44768881168622ca79ec44f00b12dd65ba89259e7a16c42d789249a8b17d46a244ef882a0d3209dc4ef027604dc4264fa58d061a044914f6d835631347b681d903a232127b6c1ab14e2285a0d4c0090ab210bc0d48224950319a47b68523109529c65408a709f430c7c1484f77a0da3dda57cc331016d26560ea8b1c8cd726543358af89f37025c5654f9582e6121441a80fb10093e3612285ec88e714ac2394f8b8a0a14b41a64f7989a20ec27bbca5d14be294c52d81df14a93d8e5d38bad080229823b6c6150eda099a7acc0431ea3265c50b81d313c53be6274834c9cbf0e1c76e4ba5974a119270bc3e50ac2385c8dd4e4388063be4721447f8ac20f947948ff308fd38fe30c8fc488ff) (ReplayFast.packedGroup 6 0x72c0e4827101fe35840148acd00c62ed469d80190aae1a6c37d90c321aa3a2c2508c0a87af0f5464c8029159a2ed469d80190aae386c60583d7040a072413884a195ca1284242912717610f5e07f8d6115a634ec0148acd00c62ed400c85571c360f5c60543d581fe35840148acd00c62ed469d80190aae0f545198e1b0d810f5607f8d6100522b340318bb51a7600641ea806d0d83302c569820b07af21f486943d58aae002c01086c921a90d5e5da8d3b003203fc6b08029159a018c2508f0d176100a61ab923b146603fc6b08ad300d22ed469d80191c3a354c2508aff00522ec21abd17b1932155c035800b004243541ab86fb247628cc07f8d6115a601a45da8d3b00320f541eb86c31aa60e1c01690d304ba430c34e808f0d82072c3a687410bf22ec474381c706b22d9c83e8e6708da25d486d46c38aae01ac005802121aa48ec51980ff1ac22b4c0348bb51a7612845d88f75011f00a41e980191b421b0c49e81fb06a2056475a80b9011d0d5e91d8a3301fe35845698069176a34ec00c855700d6002c01090d51d5a2ec434d802d06ad45ee8bd80391aa600d491c517b8aae45ec7fa8a32a2f745ec56946c9976a074457284a1090a2ec486990c304f21bdc3649132a2f7155c6cf8bb51a7603fc6b081d100d2006401090d500061bd486190d29eeb097486940ff81fe28cc2ab801b803639421abc4a11aa503fe0378f75159a155c1ab8d53001603fc01090d481ff45ec5b284a115ca302c5d8848501fd0d5e7ba8acd24121d043a68bb51a7600642aa838706ad3dd68bd92090e821d345da8d3b0aaa068c0398d53070e3dd47b05209a4162b345698bb51a76006491d8a3322f64024904523b8aae3fd2905d20b006600bc6a9923989422ec2519ca330aba28ea905cbb51a76006434e805f24132d94605517b8aaa009c0168acd0346354a8acc6910d3a1d5c803c74107853e2e29c810703293df626792089ddb13247c54eb1898e3a7622a8f8a9b6712c4758492f90aa002a0bdc2bb009a37a203dc52902f501de3fe892f00f601da4a3c4bf096a251a038c071016d1a66157871c8d2b3df40df83fd1dd906fe2c1855d1d39040e1f68fcc814301b48ac409f80c2082c6d9409d805e02740df81030d9a376c0508694813b02743a683770146027c34c8d86813b373c803809d1b0d3c8601b83851e413ce620e834c98bf17dc62f4eed87a63ce207fc17500be045c07f8eec9ebf1bdc3558fb48d671acc7af4f4780be00bc7a35177806a00c452e4da39f3a064c29e837e990f17d451d4c6b8bea356a54bc1d3002a368c86146c39dda1b0c0704a8598d62a5c5424c6b98d6082c1078c86974b2e94078514d89c60d327f2c53d03993cd626591768ef31474334433d9e6a402a19bc19d067a0cdc3bc471d84763f920d8c1d9002206c235dc31b0e3912ee25d86ba89e30b6490544af895e13c20a0c05f028137ee0d08dfa9d6b00a475a4a8f951e29d289ac22522992d668558b589b9700ac6e5476d8a461db2175c2a105d538760098e1c9fe300c47f8472f83961cba886c06122691afe22286be809300ac0244f2d80723cb2877c58322f542ae079910c8c0b11ac3025077a15641da611c43b1845386603490ee89eb13d470c4dd580c237520b7c53f02dd174e25a85d2a43b0c7490e493b804224ea4d9c32913653b960308ee4988717e462146e786521b9a8fcc23f23f148de2668638a3a315848e8518980d20f12660c0231981383e29791888a0b1414707468589961a1291ac6230a6e1882919c0691b7109561698254a463090477d4eb5802e045c75a522f898e0d32916c25d14fd2fee5fe85f317f540d60159034a2730cb4193810c858309b41604939800e155c02b8b1d1cde16f42bd480b807600fc02186c7240e1f6a239c60b0ff620244078939103611cc405512b853a0aac46549d7a256275a08cc1ab05261fec08c8804a25b04644224d9783563db489c8c4c90e3155c2c08871113a2004447912d10a9073e03282d3039e365a7c8c0831f21395612e8e54a45727dc4fa52298ab2171422d8096993f30940d5820b193e324c64681fd080221ea612c51903563092848c387070a166a43ec2d312ed21ce43987ff01b221f2305c19b033e1fea302c60b0a0e181445a43fb878e0fea802c415200a13ba599c4c31665249e33f8681124d04660d58b0b023203d45818817101209f413c90908c17182c2835227800e01648358b0f81922c3a912c0c7161d488e45585b1111126462fa899087e70fcc04652218922487e2478292a43b14ac0bf4e6f835602b41104c33835608ec0f48343043d3096619820b1849175602c8fdd089e175256bc45b1cdd2a5e54b8ab8951f2a0c12f8a8e94eb06ac53a8a7e951f06ac5478ad6a3030bf48c0521b81b637ba90cc4c508b20d3263ec51918fa335a8eec8891156028c41f4d8d806209e46c64b7784f609f45bb51a990822304051888aa29b2aa45418892a09f14642b88861014620ea7cdc557035607b413a80830af52a5e1068a96953306ac543820d15313a8e47685af11cd26060d58981041a25fa62cc9fb0416262a14aca2705292c16447889d0ad62152565c4c5098e155c0d581ed04ea3a8c2bd83470b9d29d653b820d14e92a3e550820d151d2a0e541904e872712dc1c94a8b807246a24bec7e1160a))) (q (q (ReplayFast.packedGroup 6 0x17f6136835904de036c27685330a5a2624096868705be20fc457880301ee2d4416c8b7c85bf1bf41ac85fd05b21e4416f46fd8a2630b2343c26d000e0024452919711b2466c07b8ae71eae2d7a159c6fd0d0e1c741ac80db000e155c8f7848108d20fdc1368ab7041222c4455864f0c920ef445c88b7115214dc32e8c0b056508261fb835904de099465d860304112ade1ac826f11b6229426f879184ca2fd238ec35904de155c5f68cb305b247bc592826d156e3442343c6870dfa0d6413780db0aae13b4299852d23de126413689970e3a2fb46598b250f22344255bc2651149265e136826f17b225e658088a48e3b0d6438e85f319751c761ac826f0e3a1e3e16c91128e3b01a4136800911aa2364452840106de415405b820512ed1bf637e83588d0f0d642ab91ef0d0e1bf62f98c468d0f0d6400a85f3165910c61ac826f178a30b43018c3e87ef0d641378af30c062c5a1d9c5590b8e44d21acc55718960d6400a8019166247bc67d435981b61bf41ac854909da0e7623384c308d10d6637e83f71a4e0e7467d81ab1906036c2ab855906b20ecc1fc84ed069a119c2348d9108d612146848e4b1a3e178c34343b386b21e3c37e83f71a4e0e74004854b093212740c78469211a043c05b81130a6202cc19382b101862d7438e8a1507660af448543598f1e32fc37e8d1508620e7467d8bf900ca06ac64180db000e00245cc90510d361d0438b89790caa12642358d091db20d641c383d3070228547cb80c300ae0394045497987ee349c5fc8cbf00ca06ac64180db000e00241a680c707e61eb40fd84151b8634b23c7ccbf0dfa3454218839d19f62fe403281ab1906036c55b820b0f1e2e644bc817518b6342424c8aff1b4613b41de884c8f1f1bf468a8431197e1e3c24c849d1a1211a420084d724651e3e0d58c83197e082c37e8d1508620fdc693839d19f6036c2ab84ed069a119c2348d9108d612146848e4b0802347c7268a8b0bc63c7a37ec3f71a4e0e7467d8bf90356320c65f800700123ccc80d83ed07fa139c37e8ab712f22e644cb8daf07d227e483d844b089e34b40fd805903961e3a6d7ce0b092236860e6810e932f0fdc6938f3307fa32fc0d58c8317f20e7467d86fd156e25e45cc820b2036139c62580db142a07446d0834d1c16265a6d0cf33000e0024583844f089a21541f9844b1f35265e6f6849108ca07343a946fd8356320c6258cbf0ab2068c6d081031a121c7c7058d2d1ed2083450a838703a2223c619885c87ef312c1ce8cfb17f232fc03281ab1906001c0fe843107ee2cc48df8f5b12e2265c55b8a151a2a3684061871f1c16015a1fbccbf189607f40d58c830dfa34541fb8f5b156d0fde65f80650356320c6258da10e3e382c7b483f69b43036c00485591c660f341e884e707d51bf665f8c4b03fa01940d58c83000e265c37e869f1de236bc74a8ed31732072c50a8ab7024242ca218c1ab1906036c2ac8031007200d455b8d09173212646c881a309d90e762ab91ef07390fde4b88a14873b09bc5fc8b31197e01940d58c83189634c41368265114a0fdc69384f1210a25c401c8035142a34241ce8b9887ef312c2ab8007090211d40d58c8301b615647a483f70d0e0e0422b83c9069a345424c8d0900720f546d08da5156e07ec0e884309bb3119c8bc846897e300e41c68dd920692f7e5f88f0d22622f7a786c2d505a6304a5f8ccb71a4e0b645f841f980d207e2785c18506993bce2c291bc9be337c427384669d6b01bc78b4ead864a19e2636c44d08ae474a0f7c5610b0a47440f78c6d0b493a862b08e858b0a1a1a719c40f1e7131b6181903095132a24108820f18d92a26544820d153517a67ff91d30bd137de24e818f0ea5379622d80b48573008c03782b888f3138c38743c988f20fa41a683c908d127e62c383cd079e10341f44989a3aa044a285c98913ce082c4fc42b38a160aca6e0c86d069936360548f228ec71d3c3b14c0588ea0fa25eccc051962437c5ec4c05980a358416c8d08980b2fac16a8c049b0302ac02b4a25944a045c59d4d6185ae0b4c6644d5389863c7269dce1f198132661a181e8927f06ac0f646a9a2661aa47da44a583fa24fa249c4a50925317e1b3896d06c90f26296853507911186039846098170fbc1d3801f1d412f5e24a834c976b0e9c1b149978eb6401a4b8c01112e125d67a8899712ea07646424715a06a3a1438a4bb18cee08742e343e989ce45321f0c3e907c20d32566cacd1f852b9685d8ad395a60b6416a8be895a737dc5eb4acd8f4619dc2e283451e1528ce16a8d8c92eb07444cb493d995e2a9c1058c728e2b075c2b646c993e6260c10589e0804f009c71944a786f60dfc25386368d870aac08e46c1847636020edc4c10f561b4c80e81db023d17fe62f8c5c8adf414c265834c894307f438a43d78bfe15ba1eac03300c646aa127c27b05a63b7a0dec24f03790f1613d835785aa3b7a0e2c48509ae36a207fc2111b8237947a3408f8d3a1d6c1e28ef51d7100a656980ff1ac200a4566808f1aa600cc2008bb51a76006491984d700522b340478d53006603fc6b0840100c62ed469d80191de63ae2047c029159a023c0179238811f2b4c1eb8a3306ae03fc6b08029159a018c5da8d3b0032155c0e290d310fa302c74590d504ba023c91c41c5a1a60f5464c8205038a) (ReplayFast.packedGroup 6 0xdec296826f076222340d5848f09221e8c14988e3117618445fb8cbd1902341c7f58065007225da1b7c26f076210c41ae80db0a5a117c46b8557000e1204242888d041206ac1fe8e0f21f2387c58388d311c623441a68df106a212342638c7319da33e480f88de86bb09bc1d8888d0862082406d835d06de14bc5838503a3660d321b7c26f0762140c471843106ba409c46c8209001215641e688d50c9611442cb836f07ce3de42b988dd0b8216ac67a8bf31972311400c8dd68b2f192c1c08009041215641e683d308620d7481383590aae2fac6588c3d1eca1c5c39f8f610b2e371c676464b876209bc46a8009041215641e688d908620d74813835911a20dac5f58cb1187a3d9438b873f08ca165e1e9846b099a3b2467683df07d1140e218835d04de0ec444682090012156429890f9079a119426683ea86bb09bc1d888d9111a10c410485570012156446f835d0a6243e482d85bb079a0dfc46a88dd08ca1a14468857b06d6159467f435d84de0ec446c888d086208241ac80db0c3e314c5fb8cbd1eca1c4c38b87010e7e0d742978b07069a1194602871f1c163f4c67c88d10c8a451c683435d8356320462488d9001215641e6837f11aa0f4c683836f06d640fc7a688d11ec2074468e8cf914260d7439243b18b2e0ec4281460f92320dac4794503886200241048559079a139c2fe43b18b2e0ec4218820906b2036c2ab852f1c1e119428188a10c86227c30784cd069a41642268e848c1f165c44b83b106b2187c3078bf705b232f2281c3590862383c2ab8007041214bc06d84650ade0d8c569850317b22c1c1a68e0b0f021334322826d05be0d9c1c288a68b2f0ec4218820906b2036c003855703561214296845f09022b4c2cb83fd1c1e387c2da8b07069a37c4705848d0922131c5ec82930c8a0d9c7cf8385144e23cc45e88ef1516191e3088c808c8b001c2ab857b0b0216f46198e6f00ad18fe26383ea8b2f10c400482090ab20f344b6837b17b20f4c37e835901b614b42ab800708be12045698019090a0ec40d58637069a37c424884c70526165c1c28e4911e622f44778611172d165e06d84310a5a082437e83590aae001c22f848115a600242ac83cd12da18dc1a684c71be20f4c00c83670af616042e481cb07da2f7c2cb81fd222118de004855920910ec6218820906b2001c2ab80090ab214c41d8845f09022b4c31b83cd0c7e1e8c24783ea8c7f0024104855908620ec41ac8557000e117c2408ad30c6e0f340b791b5107a18fc5ea8a95026e025c04088208c7f0d642188557000e0ec422f848115a618dc00482090ab20f344b6837b17b2223c1c3816f236a225416c82cb14d2025c22a8eb101023bb444e88210f6a200231bc0db08be383c87c8e1f0b6b224444a8351111d0ec6218853104120d64004855908ca17f41e6856f0f1e0ec22b7c0090ab2112c2b743b197aa00241048559086214c42fe83cd21f20ec441e813d08ca140c5ec81ab18d200e42ab83fd0cc61bf41ac800706c6223c5698385003232d434e868f0f2a45142e485b90b6a32e22fec43108ca08241e3868507d610c4232850317b21e0413682df22c5146e449889706d6223a218c2bd04110ec61988fc9083e3ee215ec0090ab23762104c35904de082415e83b107ee42342188beb0c0632c2218c4670986036c0d59021208a1b8c89d8a830442228444c864f11190fde06d852f09d90ec615e80db19fa126427683b0857b08241fe80db000e155c0d5908d090a14d470f84ed0862119c261834d08920d8c15e8bed18ee33bc87680391d9d0af610480db211a387c2ab80070a6a13b423384c3069a11241b1844d089e11ac218848507fa0d6413785fd00720ddc3a187470e72364c3ab8ec317aa2fa48c480191c96196c1fb87e511ba374c345420986b209bc15e843108ce08241d885fd0a36235446d84df077a2fac46984990d0a0dea28dc46908ce130c06d8bd90a3612643c2837a8bfb0d6413781ab1796180c638451b88d2119c261835901b606ac5ec836709320dec0e9834d074207b43288866876309bc0d58c7719fa146c6c8902117220a4c68982811175082615e846708d611a42428209086200641ac826f03560ec42fe86370c0631dc7258d0a8c6f06ac6348e4b196917f60d58bcb1c962fba1d8c2bd06b209bc1d8851b0be632ec3018bf48a370d645f682d919650fde328835887630af4104826f11aa09bc46d846708d611a4242843100320d6400380090be6192c32288e311c205bc30e8537231a465c45d8433062a0ec41c18d110336146c20084d909be258473143b18356234472683ad007200b44f042bd86b2036c27685310a6614b424c8655057a43f21b3c359196a0b645f742bd8762187c04191d906b209bc15e836711c21934495436784de0d641b3863f11c50fbe46a89090c86241a15ec0db0356002432e865f057a0d041a4821f016e44d21d8c3b10bee0d621d8c1ab0d123202104c20906b209bc06d81ab0ab22b4c5f48cef195e31cc46a860309da14c4296854b0a92126446c8ced07fe0dac67a88d10b820ec42b98c530c3e1a22104c2090e3a30fa1b3c64706b10ace06d80070aae0d941b384c50c6d0826159835901b6001c2ab91ef090211d413685fd086211a41fb8209156e22c4455864f0c920ef445c88b7115214dc32e83ef1aa5)) (q (ReplayFast.packedGroup 6 0x171c1ad89350c062b1a342c8d5111a028c0d5855914c62a4c07a820d117647b456d45fd89ae00241378359000e465c00b80db0aae06ac1028dff06de22ec07a85fd0d0e019409d8685104e2dac5bd8a6302e200c48f7887d00322e8a343c01703562d5c5ac8a51080240845aa468586b2005c13780db0aae06ac032813b0c06209c5b9917716c205c443e91ef00322e722fecb83169e137c5c5435d86b205b400b835d09ae179c2fe836f0c7e31c413c88c1108204fc5ed8a6717ce10043278bd9119e126481087a28c7f135c23484670986005c06d81ab05a60b546048a7317a609e44608841077a100404c88bf17b21f8c22a891c86df06ac1b745fd8bce135c1ac8017035618fc16982d5181229cc5e98279041646a444985fd052518fe2f384d708d20d6400b855918e209e431f82d70c9e299c8d4861d0b8e228432dc51917c118fe2f3801718e209e426b83590356334c5528be7235204fc14988490bfb40842008bd88bcf005c2f382d305ae2e2a2f3c017169e0b545ad435d86b205b41ae906d0bce17ac481884d01321fbc2fe80a3113117f60d58559044217f47bf905c8bfb36140d58dff002e09bc8bf826b15e917ae06d8e728bcf41b40b6801701b606ac2ac846906fe13b45ec85310bce08846ff8d850b5217048bf86250bd641d42008f6317060f145d745eb800e002448091751212203425a876c8bcf15642e383b1080a1b5a1d8cbbb05aa2e121aec35902da005c06d81ab0ab20d7427684990a6214b45ec83b118e20bec81c84190b8e0f1c21882ef0422177e16b8a668863005c5f082d719cd0f1e5b1889687630d640b6801703560b4c16a8c0914e62f4c105840105f6224c1b7d03908310d761ac816d002e06ac2ac84691206204c42680f5118e0a4c81c861d2042106449085c71132028c2d8893505a62a7a1acc9431cfd0bee41a82791f2a24da16fcb75012e263a0b6c55900120f441e684e702da0faa104c1ab0cd6267c4ce8f53133505b62ac800907a2139c1e680070356154438f8daf032605b43c08b3308ee413424784c701020fb402b917319462b340f685e71b0a0a920b6c71f06f6156400483d109ce36bc0ac8bd90aa2005c00381ab04da05b42329163099a09340d482932072187c195828f055e016c7808ae923c506a639688c082db09b42ac800907a2139c6d781930e3e15441e680070aae06ac22f848f098e3eec149816d01ae40541f6808106820d246ff80570cee2ec42f583f482db06ac149826d002e058c42088a3148e17ec16841598e3e0dec2ac800907a2005c1378007035623448cd88d504da265c452836b11b2117c24788d7052603640b188ba802f09bc06d80090ab20824218835d040a005c0ac8a8302da0f342e285c708a614c47e4834d0bfa382c3c08daf0d0d05b61ae81591506005c218820904de06ac004852f1c1e27e470587811b5e0734136868705be22bc401883f01ee2db45be820b14ad056610480db02b238cc70580170862036c10481591c661e04707800702da02ac75a416d802e10c406d835d040a050410481591c661e04232826d099a107c821867304de06ac08782930d0e24a416f892d172d056600b843101b60d74102814108ca08242ac81a304de00241e680b50bfa1a1422a88d111aa23641a6836b0f02265a0a0c0091e9d005e1ae82050862082400381ab00121564296845f002e0f1c0a080b7016a05bc22a8e9d0b8e3bb4248819506820d0c0408b3304d218fa0a0c2090862005c1e3835d0a5a117c1028559150617142e384531dda37c433b8341068609ac1ae8431000e050200bc43101b614b422f8557000e12041ae8209001215641e68e1f07620d34705848d03523f3400b8159127e2c741a382b5028303bc80a814082b3036c00381ab1fba242c3644017841206a47e6843101b614b41ae83b1069a00242ac83cd1c3e0dbc00385570af616042ef801715960344046414181ae0d6200bc26f041210c406d852d08be0d741d88df103560d342488293040a06a47e68193001215641e685571c3e0dbc2bd85b90666177c8a48581000e120449e8e0b09ae079c02b82e105f6056403f816d05fa0d6400b81f317aa2df40a08a9483e721cc10281f313b6192e46b80d911490d660d5835885f7001c0d58b3305f6035c1accb17161a082c52441a9841210c406d852d08be0d741d88df103560d342488293091a382c0048559079a387c1b7820504de155c0d4913b06b20d9c7ff85810b2e02ac1998ae3041210c41ae80db0a5a0dbc0048559079a387c2ab8359040a0ec41a68491091a06a41b38fff0b02382c22f8007035645cc0f480ef068e405431fc0d7162e2c341068b2a8b2f001c0d58009216a015c64c436780120d1412590b486b3082421880db0a5a117c1ae83b11be244ec0048559079a0d3424681a9035612441498e0b1c3e0dbc102826f0aae15ec2b980ab06660d6414a8ae3127d0d661ac826f06ce347468c866511c515ce2ab857b000e06ac02b81ed052a2ba450543b1801215641e68461081a2a0a1b7c52d01b600242ac84c7069a0dbc4fc846115050dbe06d852d098e0d3410280090ab20f1c7588453016a1714541435d88620824004855906ba14b41b783cd0c7e0ec4137843106ba0024104855906de0f3429688df07d60dbc218835d001208242ac83cd12da) (q (ReplayFast.packedGroup 6 0x238c0d582210b5236146ff844f147e425409888d1117614d46d988d886b309bc0d58dff044200742de88dd06020fdc46d84f307a6147c2d4802701b6382c84684670dc6387c4688e2507060e3c60090ef17fd0c0606d858b0b1a19844704027803a005c13780db0356009c169816d06b20fdc098844f06f204ec4138301105e37fc41b430184de009c00b82d306b200741fb88db02da04c4227844d11ba112c2ab800708920d8c4698379093216a409d88270fca036c2c88877060220da24cc7e503560884446882f150a05c41ec84df0b3a2a4a1bcc01d02da0d64098844d0ab23f2479181931366170c0838dab04490d660b68017004e0b4c00e826f01b6001c2ab81ab1c160af41a68e0f089a112c583840d06c6234c46e88d1111a2a141a888d708be236425883791f920d642d688e286f3005c01382d304de007406d816d1c160d3422582bd1c1e06ac2068557000e0d8c583888d150a113446e844f0fca01944178a7506f23e0c2b1857f03961284345437991a223742ab88df0af61594411435982da005c01382d304de3f240c989b311c603cc342416d9f660072098c0db069a10ac26484d306f903a62978098804f007400b826f01b6001c2ab8e0b1f660d34226844b08920d8c01384ed160e103420580e9111a04c40b68c2514ed05b612f81378bf633aa074c01701d2442a098c26f01b622948c0851481d331c400b801d07fa155c16b8ae508622f6455280190a3200e402f90e70d1e451466d4027803a036c7058fb3069a112413780090ab240042338359027604c401381371fa203a48c082b720064184413881f23ea2f7a09bc8a5107e04fc4584131802e09bc8858c39185e137c46d402788ce005c137825d04be33ac16b88db104e137c0728b18803b005c06d816d003a13f4013813106f2442c16982d70bbe1c9432a8849026e20b48c080e51156097458f43798262009c0b6837917ce2f0c00b826f0caa0e644558fd11bbe0fbc24e91688733097c5f1437982620074013816d002e06ac16a851314e62f4c10588931bfe361432a837901d222ac12f8c1c86f3005c1348af704ba22aa098c01d02622f6427e801706f20e6416a8a73080230221ccca6708022f6a1bcc2d305ae334c2008aa482631264013c4fd003a05b408a801701b617f4098910b05a60b5c6388cd3154a422c20084031ac210c41bd837907020d3477f839907422b943998a010032009a098c5fd01b613f4276801d02da005c7058359069a18fc16a8a730262302231fc4fd003a05b45338bdb026310042018bd908620dec71883a124523614098463780322b922fec0db09fa13b42ef8903003a05b400b81ab0ab2119c2348e0b069a17f42388be714e62f4c10588930442361431b830b0b823c4c60781d310c118de0b680db09fa13b41ac8469003a18743d1863f0946179a2fec0070012193c3248909120e18747e89175049a22aa2efc903003a05b409f8359109116c62ef8aa489fb156400483d102da18dc273809889eb183c2d8851a803b05b40048559003a0f3427a83e3013113d600e835d8012156409cc4e707a1026606d8c30803b09bc46a816d01b6001c004835d232e007427685eb1f9614c446c88e301321a1c45d8625022603ec30a8f628133007406d84ed0a620024137800706ba465c46a80170ab222342e3835b0146447200ec00904de001c1ae919711aa05b406d88db08d2132400e85370c3a0d3404c888d014604e433986790c2e0d0c1a28171077a234c23d845308aa114427e82a482e306ac5448ac68273036c264834d000e155c0d585590b8a1eec393845308ae216c8358a7d06c60dec4688a711315026629b8009000e465c46a81ab044236142dd87a3065e16a446e861720ba2bec46f8c970dae1f9200ec16d08d2132413788db11aa0024003835d232e14a406d81ab0ab2238c2fe831d044237fc6c286870b52170445d807b0f961f4438286f1003a04bc23380d301d2039432f88a5104e077427a407b84de3784306861111be48dc233401d81e636140d58dff063a09bc06d921d00f6026409c87e5104e28fc1db9137003a05c236bc85b013229f42b3859a86bb05b4392835986b2041c234416d84de001c0d580090ab205b41ae87010e261c742e386d711aa465c446835b0e4a236c5e7872d19ce333426f8be08e5b09bc1058a6f158e180c56d472581b614cc276471d8356156411091390ea91b5e1ae871302da156436b85c708611c4e7e486fd821e187408646d7802e1bf4638871305ae334c55282ef0dad1c061ae816d002e15640b9810f021a17ac30e86870b8e17f421886fd0e020b5c389cbdb14ce146436b470198e22f9c177813f11311bf600b81ab05a60b546048bd314e6083436bc403112510c600b843105a60b5460c4687835615641108dff1b0a45fc2e045fd84de23542ac888d0b8e0d6c0518a6f158e2b6c3018a9e86bb05b413780db000e06ac004855906b20d748cd88d5232e17f446d84ed0bd6126429888d911c603dc25a8687111a171c0518f768d0f06ac110836f0b521a163b688ba8bfb00241378359000e465c46a85fd111a028c3428aa514ce137c54d468584de23540048359000e465c2fe888d0146135c23486850dae22ec07a86870c06297236bc26f11aa00241ac8007232e2234051846903561564149861d2042) (ReplayFast.packedGroup 6 0x102c24940ff81fe2f0c0e7816d0bce005c6388279003a036c0a18e1f090a04c4003855700123f042068bd91c0e18dc04e40ff839e05b42f3801718e209e40a18485026200741fe800901fe0b5c0ba8fc10d9a33220e7c5b1002d050e00e8fb30285064e1058b84828705b40988027003a005c13780070aae06ac00481cd0c16064c15e846509ae383c2b78363040e466c46c919711a603dc46884b50a4a10f41c1814316a62dbc52c895f0416073c12782c68287009c13780070012466c0b6801722360d4c0d5814314b62ea487b8b70828701941a9843d06da0e1c34886db028613fc2fc8525096a122480c877106761b642e94383887a009c13780070012466c25a816d002e31c45c08a55169e2dfc4ae803900be0d4c34886db0bf2050c163c4ff2031081e098801d08ca15bc2ab8007057a383c1b18193004e07340b68017035600242f38bd915ca065c1b78293078e1834180838923320e141c180270ff60c04638830d003a04c415e8e0f02da005c00480ff058e0b5c4fc8967154a13341038e2910a10e26180816d0bce005c1bc82d702ea2a921bcc383002d0c0600b82d3060103de003800901ee466a1acc4430aca3d9a0cbc8351f2a20420c9c131003a036c20b840b202e11920b6c027003a064c098801d01b614d40b6840b17ad05b6013801d0a6a001c06d816d1fba387c24283fd0aae06ac1bc844f089a2ba42bf84a31f220a544f48a1f18b22b74759416d803a14d40138389021a065c1a2834301b6387c0b680071bf2015c22783588713007406d8e1f090a04c401383fd000e0de42a8844f089a102c02b84a307120abc70483450f710e26003805704e2155c0d5857f15d23c9c14a89e9143e31647594379803a14d406d83599b5e0d3219ec0391b9a3712104d1cf01ae08220b6c131004e007406d81ab0442361458391390836065c1a6810f021a125c1484131804e0074098816d06f200741fb802702da112c003844f00ae04c40d58da715d20e242a58f23002e0dbc19e8359090a0bea1c4c26f035631c44f889bf0c06279a1bcc1ab22721a348b74359803a06ac098822102da1044225844f040a0fdc01383fd002e09bc1b7833d04f222ec7598bd8826304c40b641939fca043a0b6c01d01b63ecc8468e8f085503de46c80f7232d04c600e802701b6152c2a881310e2605b43718193242a423219ec00700ae09bc00485e7134a466c468803f0fc9064e013801d089e001c2258057089a0fdc00b826f0aae06ac8b7857b1f362ba414a89a513d2262c51b8a3313f505b6098854b003a0fdc11290210ce504c6098801d0896155c003844906c6113422783f7002e09bc0d585590b8608946c890210526064c0b68b591176222c180c33d07b9064e00e8559089a170c11283f7204206ac6c882930262113c00b826f18e2064c2f380ff04f22f9c1ac88c6832715642e1888d105e238c46e85ad153d03fe638801d07fa005c16b84310bce03fc552416d803a0fdc00b826f05a6237446d849911a504c600e844d0a960fdc2ac8fc90326170c6c88224804f00742ac816d0a7a3f2479181931366041c6d580270262089422685c2804f05b47e4801d0a7a064c08389b30c4a3c8c0b9802706020de41fe81ab07122f4c2fb8bd08713018400b826f041600c444682531bcd0c060b68fc9003a14f40c98107136618947918027002e31c45338be5060209ec206865b111505b6013801702da0e241c1416d82da009c00e801701b6155c0d5822121f22c1c2de841b069a132426984d50af6187c36f836f16b2232c49488c9117a1594606438982da009c00e83fd002e036c003855706f201841c483dd05aa0cf40188e0b1f660af41a68e0f089a112c20583631122223c5ec8ae506a60e1460791450d1d0e26137882f089e0c021bcc027003a005c13781ab14e6299416a888d041a29bc206830181d20af20b6c027003a09bc06d8007035600241fb830102da465c46d888d0336147c18c8421071e29b4539817d14ca254c26c86eb041a29bc7d9908d06f204c470f8a6b0866113c22688d10e621f9446e838b0712166a1c7c30104de05b41c7801c884309bc00e816d0602009c533838f905e3ecc227813082db009c00b816d070717ec5f3416d803a009c180816d0262112c224908d090a155c003836315ca0f741fb8115002e0b5428982cd067a29cc89f8019113220f4448803109e6138413c8ed0867b0b541058a728603009c00e81ab04420c041bc838f07ba2f640d582210b5200742de90f907ee001c2ab8559089e112c22483830fd20d8c47b884711fe45ac47c8ae506b20c3c28f909108e22f9c604833d03fa3daa1eec0170356445c638438387a6155c003801d08960d8c572843317b206ac11085a921f208141fe801707ba094c42088cf118e3b140cd830f0a3e19f432784f3070639ea1eec01d089606ac110820507fa09c41938e211d8a489c4a78d5c86f31084208813086b3005c16a864f0c922f0c49584671fa20e6445c4301835608842d4801d0b7a43e46ff83f704de001c004919711b6238c46e819b063a0d6425084f3087e0c041bc87e520161e843af83dc894309bc250801c86b309bc00e8009000e465c1ac84a191a611241c7cfb302610d66137801d21f2238c18e819b035608842de88dd07ee236c279843f06f20d643f24379a1f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc0c781388287183413780e911aa009c00e8095000e06ac004813b11c6189430f80ff065204e4082919b028636340e091070fca216c02a88dd007a16ac4f589d903a6166a0a1c26f003a03a409d88e3004e236446a8521012a036c004888d016a0d6c18d8de10f9e1d9420488d108b213441a6413b801219e482d8af881d3009c00e80db01d204ec821862521f214ec7dc833120c6140a09dc26f01d222ec0a1813b003a036c0ee8e33039d077601391b282f714ec339414386120c5c7dc88e2827709bc07488df0276201c01388d91176184c14f84b3003a005c06d8143022602bc055888d0fca06840bd81cf0456056471981231149073e013908c8247048c136417b835630a4631820d186d0566340825f04ae389a0a1c26f004e236407488bb0c26026432b8016827709bc01388d91176184c04c8017022a044432b40e9813209bc01388d9003a005c00381ab001203a405780ab065204e444687e51f72041411588e3233619f418d813b05221ee404182ad10b6015446f8c53114a00f473a825713b904ee137802711b2001c00480e9027204148cd84b5003a02bc44683291f72238c29180ab0fca08ac29e8099012a036c306904305062344222803f017e1dac35a40e9813209bc01388d9003a025400b80070012465c29280e91f72238c18e921d0de21f4409d860d0bf6199a09dc1ab1dae0a4a074c26f004e23640048007232e149404c801d012a06ac184834106860cac193817f111a418c37586f10fa204ec149810f01d211a209dc8e30cfa2364292819b01b618348218de10b5a23742ba885b04d6197c11488a503ba460a09cc1ab05261b3c194861f01060a3a07fc009016e0c9c5ae409981e6009c00e80db0012156407f813902760f343d68455069a02643c081588277009c07980ff08ca09bc46c801d01b6001c0d580091c66382c266919b208603e414988ba82731564004841d027103fe137802711b2007406d80070012423423484ed0e4a05048cb8b5d01f60c9c45d4027803a09bc00385570012009c44680ff0a96152429a852d0a7214dc46a919716ba02cc4718343068a0c9c45d813b0b5623742f6814301e603d4403817b0f860ee48098580828709bc07f852d11b615242ac80db0012252c0d58143093a2d345bd84df16e5050e13780ff0a6e238c00e80950012001c29c9197243a1bc43e88535004e22345ae832711760d0418e852d11b6145c00b80db04f6199c320865f11c104ee1378027111a03fc29a853916ba0c9c45d83430a6e238c0048007232e0c7429688db0a92156406d894b0a2e007404a8017035601ec5e787d104f21bc490e40ff84de009c446801d01b6155c82d88e301fe0d3409d88d50286116c22c80c911ba30cc2d5885b0afe15c20a1c26f02762354013888d20b6238c00e809501b6001c00487ad01661f940c68a5f020e441c7ee885b2336237401e85ab0b36158c2b8413b81b603fc1a6843304de009c446905b11c619f400e8095000e00247198e1f089e1134224918b09da23443f288dd11a6465c46d81a1046e13cc18e852b0286201c7328d83097a1ad446f86eb010648740be813b104e12dc07991a111ad050e0d084bf007e1514729863081ff09bc013888d002e001c0d58009095a132426384c52336237c46882ab01fe22ec24881431cde462c32287e500ae465c7cf803f03da03d414a8ca11351050e003800909921244261801d01b615643d6846709da05641e680811665009e013801d040a404409880ff83564882013c205003a09bc06d80ff100e132401381310a723e2c1a68331028504c606d8009016e418c29a834c804f09bc07f88071176081400e8017001209e40db802710b6041c15d9137016103fe13788bb040a007400b80db022a03fc08688f5031a44a4248834d0262050c276827b11b6128c0c98737041a35f426f8c16832733441068d6681ff09bc45d801701b6001c0d5800901fe03d413c827d232e1b3c29c8143069a123c0b6c5fb1959050e13788e3040a007406d81ab026213b446d8bcf06b616b446a844d11b904c6004855908c2103c22a80b481ff005c0d580270bf62dea013c017004e08345c34027802e17ec5dd401d84de001c0d58009004e05b40a18f9d01fe466c8cb81cf117603d400e8221111a294c28c8193230d0076013826f000e002407f919b02da050c7ce9197039e22ec07a801d01b6387c4688535026206ac206834d098e081c4468d8521f224e44058621074626a2103c26f01fe050c06d801d0a6a04c4206834d0986235c26385571c3e001c7038009004e466c0b68f9d232e073c45d80f511a2005c0d5820714c20af413d8e0f16de0d44469420791be16a430686210b7223741168358839f009c1378007001203fc8cd801d01b6050c70f88d1097e05b47ce91970a6a04c40d5861d06de0a4c30d88e3111a183446f831b0a560aac0e785a9081a37841a687cd09861eac46b86290972480c17f88a4839f03fc137816d06de22340d58293003a036c0a18e1f11a214d409880070aae00242ac8843079e0d8c469845f150a05d61a888d681ff050c242816d026200741fe801701b606ac00485e701fe0b4c18083dd04f23acc5ec8fc10816124c110915481ff05b42f38143090a04c400e801701b606ac6388279039e03fc1108431042240ec4458bd90526) (ReplayFast.packedGroup 6 0x11441e6872508d1076e1378027003a02642dd88dd01f602a43f280950b523cec7ed41cf835607ac7048563210d03ee1378027013216fc46a817d11b2148403d866d01d219bc8d188bb0b52007404a80db000e00248cb831501f605fc3778765081223440c6c4d11dee0d320bec26f004e02642df88d50b76237421c868300f619b407488bb0c1a16a400e809501b6001c004861711be0a7c0c691970166066c29483152432234481984bd0f4e1ec43b086eb0d4a101c0be83bb09b613b446d418d82de026613780e9117601ec30680270b52007400380090ab2238c31286210cfa026418b8083111a085410d82e105c606340548f8b015e1f948cd88d50b82378c2ba885b23e60a743e982330e690636074807b0c4218942638027003a036c0048559200a2bba074c07b0c1a009c2d4801d012a005c1378007035600240c68335067203a446f81cf0c3a40444719197013214ac4468de104361f343e887ab0de24874079828f0f6e0ac4156885b233622940ed82611fb103a603d826f0c3203a447141cf831a01ec013826f0c4e187c0e790f90b72223411688dc839f01ec01386270c3e19bc0c6801d04de06ac00481cf02720a3c05b82af0b76216c11a88dc839f09bc46a807b004e189c30f866d11b212cc0c6860d0b52007404a80db001203cc143820711a207740e7810f1dee134c1a641dd844e06ac2ac888d0b8a08a442d857703d5073e013801d04de16ec05488dd046e1f920c6c07b0c1a009c2d4826f000e00240c688e30c3a186446c88df039e1b9c367919b050e07742df85bb11aa237421c8f670ac6159c360885a83bb1b3c07984b300f6009c336860d0b52007404a826f01b6420c1a681dd11aa081c38f88d0840f14841b584090ede122a0eec19f0d9e03cc340807b0c1a009c2d4801d04de107c2dc80ab07ee23743f288db088e0d6425788d10996235a0e7c26f00f60634471861911be187446c84b3003a009c337866d01b6073c8cf810f03ba420c61841dd80f6183401385a9003a09bc00485bf0b76235405988dd226e10e442d82a90ace1eba0e7c00904de001c8cb807b031a238c30c88df0d02187446c860d004e16a400e8095002e0a5c15882ad055e466c07b88a510b6073c18c888d0b7e16ec46a88dd0872456a0e7c525033605fc37686eb0da61cac12c8786831b01ec30680270b52007404a801704de001c0d580090cc619f404c888d043603a446f861f2022465c0cd852b063a37843e687d10f8e1eac378921d01e60a3c14b82b1055a1cac8cd88a504b63f62074c027003a09bc04c888d043601ec30685a9012a001c00480830c36467c46c80f30a4603a40c79197063a448a074c663004e007406d80090ab211a423284ed099a38cc1e683e908a6170204cc663004e007406d8559040a420c2e384271b82009c00e80db084e0d3403d848f0c3d01ee013801d04de156403d8ffb0132171c20f80e91176404484640e984de01ec7fd88e3004e156404c85c7003a107c1fb88db0a3a223405587e50456068406d8fa921060d34256831b0b8619f42d48017035603a413d8273036e378442d87cd0fa615d412487ab0e6a237c31586290ac6096c0f582b5114903a6137807b1ff6238c01385590132171c00e841f07ee236c28e888d01561f9411590831f5216a404a80db0d7618446e088de813301ec196809901e62b840ca409984de01ec00e80af11aa02a43f2843b012a001c00480991e362d048be919b0106216c46f82330f910266137807b003a02bc46a80a91ff6238c01385a9012a036c00488bb01321eb4074834d1f0e234424888d904ce3cc420440e984de01ec7fd88e3062e007405788d501521f9421d81a10a4e009c2ac85c10cfa16a404a800908ae114c46883cd11a61c9446d84f30eee36cc25f88d9020e201a04ccae100f709bc03d88e301321e643d1409984de01ec4718009000e465c013801d002e036c0d5888d016e02c4831841f084e16e471683f71f8a19dc46e84ad11b622ec1a18345045a147c04c90ab01ea3fa42648806813309bc45d888d0632009c2d4801d012a005c003800902fe1bb437786d30e36084c13981b710b644dc6fc9201233501ee004826f004e007406d81ab0cc6026403d88bb052603a405b9063084e0d340c688d9021e1354629418d81b6009c00e8427028712441a640e9801209bc0039197003a02540d5809900f622ec14980f3243a1bb436986f1063a19f40cd83270dbe0a443dc810901060ab442d919b11be229426086c305d639dc01e8877104e01fc3f2407b801209bc0039197063a14ac33180270b52007404a801701b6156413e86150c22487446c88df0de2131c04187d1200a0d34296807a813300241378007232e0c7429580270b52007404a8017035637843e886f1243a03cc14988bb04f205b2013c01d002e09bc01388d9013203a40a181cf0ce6238c0c680ff1176044c30a8656831b09bc0a181cf0ce6238c01388d9031a314c30a8083168222ea0c6c143039e19cc074826f11aa007400b81dd031a447c471835b0b56441c46e41dd8286073c339826f01d2235404c8bb9032a0cb41ad41cf804e3f54137802711b203a40e788bb003a050c0ee88e30c2a026400b81130cad0776004853f0cea0cbc05b414381d2009c00e80090286073c312853f0ce22d7405b41cf803a)) (q (ReplayFast.packedGroup 6 0x217c2768cd3031b0ef4433413b8426048c07d817b03a6050c03d801d0276086c01380070aae0dec42e8bd9070a0e344ef8ae5031a05ba0cac0db08a207720c6d2271f7505ee0138017221618b423840fb804e005c07d82d305aa303a02ac00700aa05bc38f8ae882df009c00b8a01220227020a1c12300f6007409d821b042a084c0138017035607ac15782bb02864694088816e8287036c0a1834d035601ec00e813b042a048c0f582bb127e13147b44143835601ec00e813b042a048c0f582bb055e24fc0e5821b040a084c0138007001241c40648bd90166015c01c903f234a0e0438384851dd5048e03d801d0276086c10a82050426009c00b80db0286072c091834d06163bfc33b8bd9207e1c1c3a5817b010618642bc861715f638240d48941234a0484126875c82f717742ab90770af60abc1c091a3027b121476e41238286072c03d801d0276086c1098027002e05ec1bd8bd9031a16ec2ba81950f7204f40d4824d04f2458c2f38123022104f6013807b040a084c1bd8bd9207e1c1c3a580390aa204ec2d480070aae12147dd84c306ea2a2c5728491086e1214109802700f6081400e8095002e036c2f382791bba119c46788c30a5213b41aa83bb1d82101c09e87670d4e3fb20cac61f0c42125c3db418d8aae15642e0857b0c5e19da0bdc55909a215dc1d784c50b821a648d1414381b6155c0a18083192e07742c0414380f6007409d821b042a036c003800905c2050c054894102f60d344a7845120d105ee03d801d0436155c0d5817b0b02131c31784d5052246920bdc4d11f0e13147c08b410b76187a0a1c07b003a04ec10d80db0aae06ac00480b302f60d340a18291051e125c317810f09a616020bdc459129d050e03d8213004e005c0a184c70c5e135436f816f85f6179a0a1c55703b504ee03d801d01b6155c004813b047e2c8c059845b230a0d3443681db00f6063400e413b80f6009c00e80db0aae06ac004816f01fe2d740598343068a04ec61981eb226e043406480510bce0d342bd84c7032d04ee0bd801d0276009c2188143028105ee03d816f16ba0d141a1801d0276009c2188213002e06ac16982d50a2605ec0f58c0f03a605020bdc07b02de002400e80b302f606360618c3282f7007406d8557001215f40c6857e82df007409d8027086201ec10980170aae15641968a5f12d20654419814102860b4c16a8513240a074c0e885a5181e27247bd83f88287084c013801701b6155c0a181d303a203ec2be857f09a20d341d68a0113810506434886f0b56218207dc027002e2f7416b8cda80f7009c00e80090ab201ec0a080b70b8a03ec218813b16e9050e013822d002d05061fe8141004e007400b80db1f66050c5ec817b07ee4234233848509860d340988415202205bc21882270b5a094c4674227804e084c00b82531d6505ee013814317b2050403d801d01b6001c2ab8e33057a107c38f8e0f06c62b940bd85b5111e117c23b84cd070a09b42bd90430bfe08c4444417b804e007420f8431081e036c7198213002e06ac2d6820d02f611946f8849108c6179c1498279119d05ee00e841f057a036c719845f08ee1334136824f208605ec45c414180f6084c013801d01b6001c2ab889b0282089c71982bd083e1c7c707843111da23e41b1820d15ca0d44486847704da093c4594227804e050403d801d002e0fdc8468467098604c480882531191050e00e80db0ab2068c822848d2119050603d8027003a00242ac80b70b8a241407d84310276249203dc01d01b602640a0834d00f6050c113802706fe2f6400b878104da458c12782d305aa144c3ce82d0849f009c00b90cb045b442c5e14227803a050406d809903bb1c7c1a641db8e3e16020bec2fd239d040691188b880f7009c08085e701b6007404c8141069a01ec0be849103b505f601381010bce036c00e809902820d340be841f092242320bec01d0156009c08085e701b602640a0834d00f609bc00381432086382c3c0871f022209b402b917d138d050e013801d0202179c06d80990282050a080c0db003a02640a0834d004e15640ee83fd02022f640d18fd302f90776109801704f203cc013801d001202dc4a086cf032a10c419491fa8203084c00b827901e6036c00e809902820d340038009020212142348e0b0e3e13b40ee80b7027245d20eec01d01e60d9c03d85570356107c8218fff052616040cb80ab0b2d04061098369002e09e401a80f301b6007404c8141069a01ec01380070aae06ac00481dd06ee1b340e5874902e6376c05b810103b6123c705871f1c0e0a4c02d858115ca22f447d8a011389084e013801718e20b4c1ee41dd84f20cf20edc1db0b72410c33941db81b60d3401381ab0c3e382c08785e7039f0a4c0cb4141803a002407d8fb3016d03ee07d801c81d314e4234407b803a01ec07480fb8a72050423440e9803a026406d8dc0813300242268de480f7007406d8009016e21b40988e332119009e00e826f01b60024013807b01d20264336866f01f6420c1a681cf11ba16e405b86cf092e47fc8d141cf80f603a406d8027013219b400e80fb21060d3414485590b92171420f817d87ee119a07dc07b004e0264337866d04de03a42d4801d012a036c00485590b7e16ec10a88dd02fa468c04180fb23fe02a41a687e5039e216c0ed856911a2) (ReplayFast.packedGroup 6 0x13242638067004e015444688bb015a014202ac0db0a6a0d34261805508ce13242638557000e381c03380170356052c599807b03da04e40568321024504e64478801111620c41408a2480f745cc3228b011111015606d8535069a130c26484c70aae001c7038067004e124c31090f9111a223c4458f2b00aa16e42bd883080cf06ac14989310c3604e42ab844d0826019a013c55703560b0c013807b052640e430d80fb021204e42268067889e45bc2bd8f9b15d2019a09cc1ab052614d490d412395d247e40334109835640e4149861b01f6183430e8095002e04d40038d8100b6015c71d87b7055e07ac22790e5113a2004450883d0ac623a41558fed0f6618aa07dc53501b6001c2ab81ab099224c4158834d0192113472d805880f70b0c013853507fa005c06d80070aae01ec264834d1c6612ac20a844d0892113c1b180fb111622f446488bf0fc643e405786830c42233c71d8841088214ac22f803b0726230a07dc053006a001c13c8d09196233f4681806901f601640e581bb0e0e19446d640fb8aae11046f480470af60aec485407b804e14d400b80db000e155c03d834d082a1134224844f06c6015c061804715d23e6c3b440c3800e015c2ab81ab111622f440287e3186600fc42c857f14e2287a03dc02700a6001c0d584c70986015444588bd100a02b432280570fc63e7c0f6803f00cf0a5450f405580a202b4055880101ea20f2029cb8f17020b545d44051800e015c0238ae9127e45cc322888901de2c02023ca0704f226c2013c0db003b1234822401781b6001c0d58017003a009c109807b040a011c1fe80ad00a2179c13c805300aa12147598bd9208a104c24984c90526015c3f188bd100a00fc0b74055804e01442f3801d00f6011c05680af01b642342328e33099e01543db819680a7084c00b802700a2179c13c807b003a011c05783fd040a036c0d583811c3e3b145ec8423208a109414184d31f9e073a028c07b003a011c05783fd040a084c01380db00a20e0470f8113021e09c42698ec5208a2f62028c01d00f6011c05683fd02f608141098027000e1dd45ec8051090a2a2c0e581d100b205ba028c051003a01ec02380ad015e43e406d80090226043c36f861f064e13541a684ef12d245ba028c027003a011c3ba8bd900f602b405783fd040a084c0038557084e14d40898327038247e402c857f02de2fc407d404780f6009c00385570356048c023837b17b20144193805300ce030c25481090f720a4402d808302de16041c680fa8187002400e812300a6063c0598051004e011c1bd8bd902f6084c08782b1226e277c0e880c302dd019e00e80510246014c0c780ff0b5203cc1388027008e0dec5ec851700f608141098095108a239c384830f02fe121437886df0fa218343368de30c1d014e03d8051064e009c023837b17b205ec10980070aae467c3db80830562016c2c0816f01f607448fe40518426009c023837b17b2048c28b807b040a007404a80170012156402885e704f223040d484850a6e14b46ee88cf07a2231c187864f027e1c2c60486f107fe1f443bc4051824600740c7849d0225011e091817b0426009c00e801700120e0402381d303a203ec0b783ab1fc22b945ec805104e209e42f3818f11ea013c0594051842605ec03d82051b0e1c1c39f8ecb08d61952023c12300f600740048067008e1edc34c818f1d6d011e033807b0476014c1c0812302f608141098027003a025400b88f50bce00d413c81b9100a1bfc3bd8139052e020c15a88cb1146130412e804702de047c0f380510daa03ec3f186a30c6215b2023c1390426005c013806700f608ec029812311ea179c13c8205006a06e438386ad070205ec00e803b0022167c02380b913d904e60bd802700ce01ec11d8053024623d42f38213002e09e41028035037217d437f8805070206ac70481eb00763f841d5857917b22b9446584870e123f9c2598db080a70aec02940678246084c013801d012a005c430813b028616a409c883b061e019c138827904f61efc2f386f102261f4429b8de310dd019e004801d024604e405980b90276050c03383810a9205ec03d82050426009c06d8859027a179c2538bd90e12372c242816f009e043a09ec07b040a084c01381ab01e600d4149919f037242fc33680830e0e2f6430f874b027904e61098027003a005c0c785390bce04e413c88588287048c03d802708622d74883853f028104ee03d8027002e0d041a1832710b20934135885680cf217c0048559079a2184091854902f601ec1028213004e005c09d8143032a0b5c58f8cd3002a0ef4033818c832b05ec03d82050426009c5788bdb002a0ef41df818da386219c5ec85eb1f41050e09d885f001215641e68861024615240bd807b004e005c2ab814305ae2f6c1de88670bd61c947d0853116ba170423291ef08d60e646da90ef1cad050e0bd807b040a084c013855717ce334c1de806710ce17ac7d08bd923de18dc8e1413b90be00242ac83cd10c2048c28b807b004e007404a8017059a0b4c16a8c09077a219c2f587250a622d7441d886f0b521c2c8908a80824705ec1098027002e036c00485590246050c07d81d310c204ec0ed82d305aa06541e6885f09da063460441db827605ec09180fb0426074c00b814310c2009c06d80090ab20de416b8195079a))) (q (q (ReplayFast.packedGroup 6 0x170c033c48d085d011e2ab853501b606ac14990390c360abc0f5857b089a37ba00ec1ab003a0a4c81c861b01f6011c1578f6903d1011e0d5801d0526186c81c80fb0a6a036c6f780278aae1604003805b089a113c14a8ae9214d007629a80db000e011c2ea8047004e081429a80db003a026409d401d808e019c29a80db0aae00741a684c7099215ec58e401d808e00740338027040a005c2a8841520c6061c7dc86210c7a113c224800700120794028d06905c1011e00e8067004e155c00391db0a6a0ff406d800900a203d42638617069a38cc8228415089a11242278047028709d404640478aae06ac2bf8ae9214e04f40238c711352272c4f189e713ca3b6c0348f20808f155c2bf90a7040a06dc023885d1e7e0e1450c413d917a21642b488c881eb00740338027040a155c31092070b0203d408d8295214d046e04c85b90bda0d1434940f58aae019c903858100a200740138205000e476c06d8ae9032a113c055849301b2046442e883b01ea2e7c418411980862c2c07a884481b3155c2c081ab1012205c30087fd0ad632141c38c8a803b019c01380950aae14d406d8143069a12b426384c9098604f4903858102de00740c781950626036408c87fc81b3481c0ca85570b02005c09a912b0342218c41d80f502ee1bb4369811b01a6036417988568343010c896419591f620120c7c5570b02048c42c920f118905be03380db0a6a050c1a684c7027a481c2648027012a155c00391db01562ba40b7836902462164114818e824706ac1d1812313c1063e45e88cb10b21afc3f1416f898e155c90385810986132400b800708ce05245998208803b04f406d853502860d3426184c9098e019c0138205002e00242ac80b11c76054400e84eb085205bc33b85c3049606360b482e082df002400b81510aae481c2c080db000e15641a083330b72422403f8081052a09a44418d710b4a05bc32e89d705d2045c585417f8b7219ca09ec0db0a6a04f2098c80f0c0a11ca033c027040a14d406d83430106019c098813d828604ee1a684c91ed1019e09d808300a2019c40b88051e0a201c1a18027040a14d406d86770286206c1a686110986203c09e82b5100609343048d2e827b155c0d585810c021ff483289ee80cf014478280830a6a005c06d80070aae019c2c0813b027a050c1a684c3211205ba0bdc14908cd05be0d5866b10b6216409c807a828714d42a88413095504f603380830aae160402881ab01a60b0209dc0830686009c10281318a6a036c3108fb9210637ba091c1ab07462c9c4d440ef8106155c2c083431f721a4c21282951216282a033c0511e0a020c1a38343004e081429a80db000e155c49f82b50ac615ec04c8693069a188425684c301de197c0338131074604e4091811716fa08340f98acb172504e647e90f518a104c606d83470106197c7828297119622ec45188cf1186233417286090c8613e475741238c96048c45188b9116e09e413d86431781048e12680d91185019e0d5806700f622ec45288d701b2058a03dc06718e206ac4b282d516f6045c58a406783562db44f081171619009e2ab81ab00ce223c013807b00a22004098888b024624fc09c834301060ad4782889d0af622244468693049a228431086468247223c29a80db000e155c0d58009125e048c02184c7069a113444d857f0ad227a209cc1ab1bf20d141a4824705ba1f7c446803f12ca2782098c1ab052640e430d91670247223c0038557035600244978581160a010c4f441099e0a0c7c8cf407b80ce223c04a8017026a001c0d5803b00f6360402d8801107a12fc061888b02120c7c157828e81870c5407a8ea50de501ee01d8067012a14d400b813501b6001c26480c3069a2234084844d0892113c445889b11221f7c02c8683046e18c40d081a70d6e1a8c0698705053240a444480e31041009e0138535090a0ff406d80071516072c2ea848507fa009c54581cb1d66019c447853501b6155c028880100f6113c055834d107a131c07a8581161501ee02184bf033e0a6c04a8017001202c43ef8187088a08cc05f86b90d7a1b4c08e827904fe28544f98951067e0b8c16582dd1119019e0138535090a0ff406d80070aae43e405680671d662a2c13881cb00b201440ea83a30c42131c1a6844d0afe256c13c8b0a80cf02b40d5807b00a2015457490a913c101560d5893f0476191404181e880a324c4091402780a201ec013805100aa04c420f8559034602b40d58067024627946198ae88263135c63883fd01b606ac00e8c75192244bc6444055815e005c02a8e3a80a3009c06d888f00a2019c4458123100200740d58b7113ca03d401f883d01561f7a091c53501b613242208de9069a41142558343082a1b72028c02718e2036c0d580510992030c822888d22a231d2028c027000e06ac6c08131091a31d42fd8c90804f0144013807b111a3da4061c0950a6a005c09a80db09920d34098844d0892113c0c3814f028e226c3ef82dd1132208441582e30dc901ee00b80db000e06ac00480af015a015c02c84c9034e08ec277821f06420282028c0270a6a001c2ab806700a2154420a844d0892104c22784ab06c601ec87c8c330c4211040618ae9008d01ee446888f11161f7c7958047088200fc40040518a6a036c1a6848d00a10156057819080a3036c29a834d0986) (ReplayFast.packedGroup 6 0x164227834d0a5e14f402381531e0a05940974067804e382c00e80270a76019c056834301b6001c057c34d1e7a37a2056c679015a468c158919e815b036c26a8441244e0d32033c53b004e007406d81ab0576019c71684d5015a0a3c8d140ad8a76155c0d58345065607ac311817f0af502062c9815080cf009c2a8806680ab06ac5d68b78804f009c2ab8081015a0154226844f24210156040801d004e02b41578623056a0154234801709d63ecc1be80db08560d343c08f6902460462056c081003a11a400b84eb1f66009c1be80070aae06ac9038b1d00ae15ec227842b085236042dc861f0526065c49486588103009c00e80070012020c07a8449089e015c0a14055803a009c00380090076015404180f504ea1124227808c80ab009c01d8055127e0074234801709d611947d981cb06fa036c2ab92070af60d0c1a382af1e0a11343498623069a10a4494878108ea175c09585cf13b6020408b8099969617ec597408195d62e845de8ba7129a2da2013c01d06fa005c06d80070aae06ac004855900b60264061829302121834023846908ca13ac0138ae9089e02b4055834d01ea10a43058151014205a425684750b02187c337807f0102197c136890b02360a3c2d28b43052e21c41748235161619ac07b8117061a202440b880302b23132013c0c3013200742ab80af01a2160401340d1810603d48cf832720c5009e00e84650186042402381ab05260264003805b01b6009c821861f069a19bc87c811b0f0211d4147829501de09b406840af803a11a4061810903560a4c04c800700b6005c2ab8187015e02ac0a4828f01060ab42c0861f01d6046c14a857301a3478c51b89fb05aa2292061c099012a001c02d801d002e04d4068844f0156065c07d8b0b0ffa216441d89470186047c07a8622823f0074432885d06fa047c30980f510d5047e5d9838d174d03ee00e80d1089e155c2c080f581b63ecc28140d18132001c02d801d0aae002457480d10b0215fc07a80b1032e43e44de86250bee26ea07ac44d0106005c06d8007030e0624349816e81a32ba404c8095000e016c00e801701b6002486880d10162061c0c480f50c46189404186931f7216a4841834d051233c413691e31146215c45388890f4a22ca07acae923e6001c02d81231ff6216444588bd119e20144ad8229054e12fc222867d063602fc35c86bd0da60cfc08f82e301a60b7445d891f058a1ccc03d40d18132001c02d801d21f202bc7cf8625032e048c09e89b48133001c02d801d0aae06ac04c8ae901a2088487c836f0b7a18942bf8123027a0372068c00700b60264574801d0aae034422680f501f616040bb8197135a17ec4de41778106036c003853d1fae05be1a68625099a048c678826d0233478c45140fb81ea0344226800700b60264574801d06fa036c2ab81ab01ba03ec0ae8197024614f442c920f117a0d34266836514e103ee574800700b606ac4ca89ab13521fe44bd40f581a211340d5801d06fa036c1498109008e0d3421785b92366187a068c00700b60264574801d06fa155c0d585590afe03ec06e808301ea03442a884490c760d8c08c815d021218648cf85c306520f1c07b86c9150a259409889f682bb18947eb819682332ba4003805b132a26c47a989ae81eb020c2a4853b008e18ec084862481a3001c02d809901f6007406d8502813300741be80170012113c068834506920b74023842b033213ac0ab4047802e0024297853d02ad007600b80db000e155c0d580090ab214d400e804701320d3426384c90986160402d815d0d8e03441db9089068a0d24121903920560a540cc82dd1ae203740ab865f032a03d42d0811905d105760d5801d008e001c06d853501320d34264805b0aae131c2c08ae901f63e7c06e8b050d9227fc0d586c9215204c60d586c90416264206ec1ab131627a406e8a0a81f72ba4003805b0aae16040d58573052a262c4f480dd946e27ec51989b48133001c0048449089e022c023844f0a6a155c00391db003a154422684490132037457480590afe005c0d5800902ca41a43b481fb01f604c483090e10406066434682dd069640ac0ab845f0b6a18f48f1850b052a22a409dc3d9145d04c606d865e81f706ac4c28a1713c627d44e890931fe103760038059002e37a409683431e0a066405040478a6a036c02384c9069a019e15d812f002e0594033409981b6005c004855909d6252a033c44909b9011e003853501b60024023834d089a112422780571f360232023c017000e130c84484c3098e12b4023801d0aae001c29a8017026a036c0048067240e00ec58e85630af602640cc834104d2197c07d8c5701ae03d404884f70b9e05742c5813b01b903ee0bd8016813314d42478557098e019c9038b1d0af605fc06d801d03ca158c49c803b0986011c04c80fb068209a432f813120de119a098c4c3098e12b400b81350012054c06b80f509ee04c40ae813ba256047a07dc017000e00241708fa705ee054c04880f5891a384a04cc01700120544199818c80cf123c2638551003a155c00391db0a6a005c06d800906860d2c78281990cee055c04c80d1127e15ec03385d715960fec04640678aa214d4033403f911e200401f87de8133036c1a385570cbe002400b8f0502a236141a58551000e14d42ac805703ce01fc04085a70bde)) (q (ReplayFast.packedGroup 6 0x226003847701d9011e0b780db013203641a6867702fa0a2402381bb233d011e06d816f013203641a6817d0996463433b80470012058400b816d02a205dc33c8d9d0302036c00380090cbe19741a4830322922c74044417d82de026406c86771f1e011c0b780db013203641a681bb01b219dc0d5828f091e468a0bbc1ab0992188c1588105051d05b606d817682bf218c42e835110bd036629f8531034502660b7804701b606e40e081db03ba14e41a684c50992124400e837b0a720acc3108161002e001c0cc8467029203b404c80d902be05f4134816d22ca016c0c7819504f6242a0afc00701da00741bd8621002e04d406d80d70cbe04e417183031182201446588cf118622f4451882510ea10dc89586810a4e182458084fb0976057c3da81ad1fc62cd206cc00701da06ac06c816d01ae43c20b6c17d056a09a206cc01d06f61884003805b031e065457481b7015201ec06c409982da02646248c3718ce069c16a88ba8133001c07686590132001c07680d702fa09a415a805b031e045c0e887fc83bb11940edc1c10372005c06d81db03ba061474d811083bb070402381b903b624a47e8862102de05840ee8bc117122e5c16a8b9b114907760e080470372076c494801d06fe3f4431080db000e06ac7ea834d0996133c32f830501d6073c0ee916303ce3ebc64041e7827209e46978265189107760d58ba7191e09e468341cf803a0dfc45181a91676341c12e8c54838306e40b780470382073a0edc5392319073e0d58291233e042c30f41c181b606ee1a3865e837305bc0b0801701b600240bb8150836f237c30888e282db06ac0b68c80834f09e432b41a3802e00240a98157060a0b720d0c0c31e1e09f452941938356043c30f82930325056600b80090a620c940ab4143803a002405b88a323f646a40ac40c391422274308888a814b09f412e88a280ab050c00e81ab014a015408080c3190230a412e8b12832748d447a8143032e24a402a416f81b60d0432f40e3802e0024071815102a63844296811282b348b45254143803a0d7207acd591571029e00e8017001206240594047802e036c004865f060a0be40a881550a66370200ec01701b606ac2ac801d014e020c0238143032605bc07a8159069a131c1be91e9021e044432f865d085e37fc5a08619204615342e140f5832605bc0238143014e020c00e801701b603d40d09061069a131c087818303fd06860c9816f008e050c0538083003a005c06d81ab0ab243840ac834d098e0df48f4810f022210bc3468b410c3218bc86785c282b3064c0ac40f5a2de064c0b780a701b60d3426380f4832706840538193003906860238143003a005c087814908d1011e05380db1c3e011c1414143814e00740a181938946404a0bfc5590b860e441c38d511b2e3cfa0bac5590b86155c2bf885d208215c20a1c0a709aa036c0ba834d008f011c0a182f702dd05d60ba8017000e0024224844f00b205fc0c6d2310ed105fe0ac80db20c205de182865e82eb05d4232416f803a005c004816e82eb029c7c484d5003a005c06d800901ca05641a6816f830a14bc0a94159800e00242874143803a005c0c2804702260c7c16e413d83562a142b88119131e0e4442e412b800e155c1b28009111e24bc2da8f6c81df181407788ac823f06ac3c58a4d04162c4207dc2af240d029e00e80a70922029c07d801d002e0df408f91e91d7e37f208fce0b014d046e8f38156823315c45188d39208e3542053c01d0aae03ec06d8017023206141a6844d0af60ff40b98181089e029c003844906c6041c1be81050c46060c8d189290a9e155c2bd800703560a5402c8c5d193634f46aa8a3503a2411a053c5570af6001c0d580570ae624fc14a8ae913d228dc4fd898b18b20b5401880a68233005c06d8007001204641a583471e0a011c0a88157069a0e6c227808d0cbe4184101411981f6007400b80db0aae002408c804702a2055c1a6839b089a113c2bd811b023e001c02c82950aae15ec1b180170012055c087857315d228dc4fd8a1705aa2344469845f02e9047e07d800701b60464023834d089e005c2ab844d0af6046c02c80a10265046e07d801d240e153c58e411981f6007406d85570356046429a834d089a1124227857b0236043408f81eb02470d141a482dc823f005c003855900b204cc08f82f701c6052c16e8191064a170c368411f800e0024045411b863e18d416e4119803a036c003800902260c7c63082dd0c3e0bdc2878e2c81f7007400b80db1c3e112c38f8e2d069a187c0c28ed5008d03be30285070c0e243a068cb1b1976097461a40679a5e35fc16a8ce8804f2734638401d803a112c06d8067004d02be0cb865880cf1c7c00e40279f660d3200ec02700ce0aec00b80db003a1124057812f069a141429e916c815f382c013401d815e009c03382bb226e00741be8017000e00242ac84dd0ed2051c0a581651c2a02c41e78dfd025d02be01380670576005c05784dd02ca415a057c047004e036c2248c30815b0a4c084828f0c3e0ca40508f8480cf009c06d80071c16019c08482b1008e02ba033c0ad00ce00743128633004d030e3448d1303261ea2056c067003a18940138e0b06fa036c2ab8581125202b46f4812d1e0a011c1a68d6f089a063c14a890b0bf635d2056c0271c16005c06d80070012) (ReplayFast.packedGroup 6 0xac402d801701b606ac004832b051e049c082834d0a62055c0a981230aa5016e03d84650186014c06d84cf00b60d32061c07b00a6005c06d80b7099e0d340618185022626241588c6101ca0262061c4cf1efa37a47828098816f01ec23240af803a005c0d58559030a060c5d840a9803a15642e285c11ff61b7a053cb75223901ee06d805309920d3424e8053002e036c264834d0a72002429681571e0a054c8d0846680e3014c00e801701b6002403d84c9069a14e429680710322055a03dc053003a005c06d800700120dfc03d84d3069a06240538071009e08f40528ebb0dbe36744c4909501c602840b280f105ea069404840a5802e37a40968f05014101ee00b807b00a6036c0048e0b069a0624274815680f7029403d8088814b014c00e801701b6002405b818918610226091801d06422c8c5ae407b80f6007400b80070ab202240848623014a171c19082dd05ee0bd405780a91c0502be00e855900f602240848623014a171c029801701b606447058ef8814b007400b8ffb1f8e0644038408980f60074029801701b6060421686df0322187c2988c3080f7048c782809500a6011c00e8017026a036c26a834d0a2e01ec0c4857500e20c845ae85bb05b60b742d482e305ea02240848c6101e61834057867f01a2035405288a7108a23cc42e80c310f1035600e8017026a242442488ab10c2030c43d40d1802e04d44258919115e21fc43280c3833605e418e82a1045e3b8a057c01d120e23c448b80a58962081a044c05309aa46b203dc01d002e00242ac8189016601c4190819116ba14c47c94067803a29fc53a8a7b14f20ffc449405b9d56005a029c05300b6005c06d846709d248bc232405b8106036c266805b069a0ee431c405b802e036c2668ef880a7011c00e801701b6001c2ab81ab0112014c033832900f60424149828f0c1a0abc15680af03120d3425680c301de130c2658fd30b02016c07588190cd62c2c08b91eb116a229c2b580a4818712b42ab860d003a001c06880c30986132c7e9858100b603ac40c8b0b022e47ac8b18a2281a306ac5968b1b16222d2458482d511be201c42d81d11b61030e00b817b01ad02be0d582931f563f5c30f407b80ce014c085846500a6005c0c280db069a0224265826d00ce01ec143860d01b6005c0298185069a12b400e810b06fe06041948089008e001c0d58819015e37fc82e917f1c42015c574829523c60292057c01d00ce014c085837f0112011c40c8329002e061403d861f0cf2036c1a684ad030203cc00385590b8a02bc02d80eb076e0a9c0ea811d23c61b5445588890fc21a8c61140af803a019c029810b06fe0224023881900f60a1c30680db002e06141a684ad01e60ca409a81ab01f61f14789803b0ac605a40528b01054620a408e80d50dc225ba052c01d22c622ac45a88a7055610dc3a8407b81b6005c0298185069a019c08581810112007400385570ab23fec8be8b410e3a0d2c2e384650996160402d80eb0bda2dd42b8406780a60224023801d002e036c0d580090ab201ec0798185030204441a684850986125c24a82b31ff609b438e80ef0b8e02940a4814707a20ecc057813900ce030c0688cab05de35ea057c1ab16362c445a48a4d078a2d1a052c26d01de035c9098b3916362c245968b35168e25cc08f407b80a6036c0528533069a01ec05780db00a60294299834d002e05247cc8089008e3fec06c90e501ae03da06cc01d06fe24a42a184cb103203b40e780f911b2245448b88af0c0e019a057c08904d9029602980e901b60e741a6407b891e188a029c089003a005c06d80090ab2014c0a9815703223c1417b80b719460b74192831f0c42171c086807b00aa0d3490b80ae80f700742ac85c7001202dc0d580c31506050c0d0827b23ba309428c81e080a7036c029852d069a124402980db0a5a0d3403d81ab243d01ee02990e5008e022413680ef00f62d242fd8b2c80f7011c044805321ca036c06c852d069a01ec0868557000e317c13680ef218e00741bd8485002e035c0a58139091e09b400e80090f46019c05b80a5021e03445ca8d0515660a0404e40d1821e09b413d82d501a2228a087c1ab02a231c203dc10d04da03bc25689270c4201ec07b810f0271054616a8c7e8273192c403410f80ce17dc052cd31177e029463240f78c4209b407b81391196233445d88cf1146181c3218b4881ef06ac6388b11161a2c5416a920280f709b400b81ab0296035c03d813902c62c3203dc01d1182233446788bd104a0bc42808527086e3802029c0470112119400b810f003a0dfc0038557035600240298109052640e40a8861f02d20cac79a826d10320b84157858100b603ac585866b01ee47ac08b807b123e458c50f8c1112b503ae136801d06fe215c4ef8b0080a702242328017021e00741bf80db0012065c311805302a23c147e3819312520d345d38aeb172e2da4265825d05e6458a029c623032e02242328017021e00741bf814b02d203ac2988f3523460d0c134816d00a625e20b6c01d035606a48b182ed239a3d5c0b140ed803a0dfc8f840eb8c46065c087801d06fe011c06d819312520d345d38b8917822e5c26582d507de23441b588d88113005c0b2808881b314b43864089802e036c00380eb01120d3404c8e0d23ee0c940c5852d0325026600b800922c1)))) (q (q (q (ReplayFast.packedGroup 6 0x1c60d58221008e152c00e867916ea263c4f589d9141e27f452182d5041622344888e0d11110156023801d002e001c0d585590b821714197804f00aa060485180a880b71ffc3ee803d10a5015600e80470a9615642e085c5009a005c00385570356114422a8db700ae369c2bf8ae9010204441388e3f052a15cc03889e9146e0d5c4fd404f8dfa0136023801d000e156402a805b024a0134228845308aa016402785c10b8a0cbc57d404f808e01342a8854b07d6011c026845500aa007400480b30356088404b855101b6129c22980a72269013602d8047000e155c5da805500b604940578009003a15641e680470356013477b804f074203441109135012e029e0538055008e152c33986790516128c08940d1803a005c00381ab0ab217042e2832f01531a343b4404d801200742ac83cd008e1174064804d00ce17042e2832f244d019e2ab857f003a06ac0678a8500ce241447388610ad231f44114067819e155c2bf801d06f6030c033885d10760e1405180a880cf06ac110801d06f603444228ea301462a340e9806681a30e142b480a90146213a067c1ab0442155c2bf801d06f6224c44d888f10aa15a4061d02d0186357c2008d50818710142018d4c815f00240238017000e06ac835845b1e2602662f1818c80b7015402d8099094602ba05bc01d001202cc2ab800706c60dec0d585990256057c54240af801200742ac804708a602bc22d80b3000e115c2a88e690a96005c0d580b70bb217845d890e10ed102de004801d0ab20f340598557000e0d8c1bd84850356088489a913b012e019c0618009003a15641e6837b0356088489a8557000e0d8c8fd80ad112616d48d7827b157502b600e837b035605c40548981015a2a12057c45f008e154400b800902ae054c78285108133011c06783f1015e06ac04c822100aa007402380cf08aa025c2a880db094e11442a58017001203440ab83eb016d03460d58221008e152c00e855702463ab43e08b750afe05d44c7817f1571033e02a80470aa2007400b80090ab20f3405b815702a63c140b28132816f02bc0d580990442011c2a8805b1cd2121402a801d000e155c718845f094644d4240913b16ea02dc04b806701872a344c78ac101ea2b6205bc047003a155c22c83f501060afc89b857e815f016c040c0470a9600742ac85c10b8a0cbc251867680b7015402385510a9600742ab855906fe044c4c482b100b6115c04085c11c7e41dc8ce4081808e115c228845900123bdc158854b035602043e083db068a464c1484081803a0dfc0048559079a06ac110809700ce011c2a580810b32168c7c08e3f16e9020600e8097008e10cc00b8135000e002449787db10c220ec432822b0a424094377918e80b70154089805b056200741bf8047000e155c0d580090ab23af422d84530f8202cc1e683630832025c0408067015e21543ef851b111e01044c340af803a0dfc0d58a8502e202a44ef85a3130202b61ff838711cd02a654c8ac08143007404b800901660dfc0038599125e277c54c813c810306ac20c8007008e114c22d801d001215642e3832b00a1016e02a8113008e15444c4801d002e06ac004855900b6171404c84190246020204cc01d008e005c0638db680e30a5400e837f0fb2277c55f405b80aa044c15880470aa2262400e854b035603fc110805b051619e45ba807100f72b6c2fd8ab080e300742ab8097226e15fc827857110a9016e00b8c61014101560238551002e06040828183020e015402d834b1d7a04cc0388ffb015200740d5822100f501c6023854b003a005c0d585590c4a19e485185c50d1a24ea02dc01d020e005c0c181050302011c2a581ab043a016c31286230cf21c9c7c1405b802e060c0c081ab043a01543e0801d020e0dfc08280471ff602bc02d807115222a345498a870cca2dd4484845709e901c600b8181020a041c0d58183043a3fec05780712191016e02d8071013202b48af820b184a09ec4fe81d110b102b64508277111502665208ce5241a318a038c01d06fe011c004855916ea47ec28c845708a6228444988970a360f3420186151a9d016e00e837f008e00242ac805b16ea47ec22b8453079a0ecc13d8ac31546083428d405b931e2b6453f8ab103a209ec42c4055803a041c00b8183020a060402381ab0242049402a862500b6087405782e100e224a474c807b96ea4322038c01d008e001c004807116ea116c229906880e306ac038405b8c4a011c00e81ab0ab23af42e0822116ea016c15f892900e32d146528d7d15b234ac6728c63002a43da02dc047019e001c0f2907880ab0074023854b002e001c0d58559234619e474c90a30b8a0874346823b244e014e2288768808f005c06d805300f6016c05680470226049c785404780e2014c06d8099008e3f5c618854921d6030a023c0b700f602b402980991f0a188c038801d01b615642e38929008e0d3409782b700a9011e03d80ad00a602647c28623008e06ac26784d304da03bc07681cf195209e469740b780a602640388d8520ad026606d805b00a604a41a68009016e005c04c84e902a5026606d805b00a604a41a680b7013201ec00b814f08d102de02980e5016d030e00b800902b214c471c40ad80f6014c00b81ab0562030c056801d0186014c02d807b002e036c0938105069a13a42a040c380a6) (ReplayFast.packedGroup 6 0x1464529809b16ea3f5c339867906860d141958e09032e185c64b409b8a3200bc00e8205008e013439380070aae00242ac845708a60f341b180ac813300fc02385511bd2110415d8c96805f011c0268017000e0024017845b08a60264835402f809a029c0268557008e0eb42bf81cb0af600747f082050e4e00fc2a8854b000e015c08a802f16ea146454c8679242a0d048ab8a8f22c500be00e8205008e01343938a83007e152c0d58067012e05cc1918081076200bc63882d5194d020600e88d501361f92017c067005e00741028047009a1c9c07e8a8280cf00741028047009a1c9c040404d840a00742ac804d00fe1714033407f808e001c0d5845708b641ac02b82bb1e25019e026803f008e154400b80070356019c228845500ae016415d81eb025e090449d4067809a011c03f80cd00cd01fe004801d0ab20f34541804d040a00fc02381ab1fae2dd403b845d07020e9c1d08a85223a06ac612801900fe082c64683d5192501fe66383d5199901de066804680cf007454182050356025c88e85fb05de2a4a026c205007e011c00e81ab001215640f6804d00ee01fc033845908a20f3405080970b3229d40b88a5310be21a44308011077e16bc5468f3715050286023806708a21164102804d00fe01dc01f85510a96007400b800703323f5c1a18b751bd201c43b44067840a013403f8077035607b401f80470aa2152c00e806708aa2ba46f48441068606641524067803a0dec102804d00fe01dc0d581ed007e001c2ab80090ab20f341b18067150a3f5c0bf817480ff01dc0d581ed007e011c2a8854b002e001c2ab800908ae116c2298ae906c637a41a18f050332055c050845f016d01de0d581ed007e011c2a8801d0ab217142e3845708b63f5c0528ae8809b0814023801d03561564364807f009e171422b84530099013e01f81ab131e27ac4fe8a43146626da026c01d06f600fc06e81ab000e155c0048559079a0d8c285922b0262278c4e589e512fe00641c283d4807f011c00e8017000e155c0d5804d007e115c22d845306f60d8c02b8db7009e17740f68ae9015201dc05780d510ba1f6c430809b130e0e144c240d5815e011c01f845b009a001c22b8057003a005c6db80090ab2114c1e681ab009e17740f68ae9015201dc28585d90aae0d8c1bd897514e2239c3f388e501362632057c0a900ee011c01f845b009a115c0d5800700ae013c2ee81ed15d2007400b8db718b227a2054c04f003a005c023803f08b636dc02685bb0e3901de023803f08b6013422b81ab000e015c02785dd03da2ba42ec8009003a156422983cd0aae0d8c1bd880110aa22444478f5913aa29c409d404f801200742ac8047007e114c1e6801708b636dc026800708ae015c1bd81ab044201dc0278ae900fe224c42a89d30bc61794048cefb167901fe28c8980809f01dc00e8017008e00fc22d8db70012156422983cd08ae0dec0d58221226a013c026800700ae092470482af056a3c148fd8101049a2bb446a4077802e011c01f845b08a6001c3b48047007e116c0048453000e41a400b8047007e116c00e8db703560884026800708ae015c1bd8453001215641e680d5012e060c122820305c2178c871857100ab02bc3ed403f809a011c2a88433003a005c0038557035600242ac8055009e00fc22c845506f60d8c1e680a7015210b45ba809103f601fc06681ed0ae204640ba80cf00ee207442f886910c221bc14a84bf033e13fc34185270636020c31d860d1c45024600e8055009e02a45ba8017085a00fc05380090ab2011c22a83cd08b20dec003855703562b5c04880cd1c8e07b42b88f6f019e2b4464f8cdc815300fc02a804d003a06ac1108ee901fe0432053c04708b2155c0d5857f0af6091c04180cd03d100fe02a804f009a011c219801d002e06ac004855923e636dc1108b75007e01c42b180a708a20e7c1d683cd226a02a406a8097015e060c3f587db0fbe1fdc3ea87f1205e08a4293831b054e1e5c36587c705c619a416e82c90fc903560d58221223a44d2057c01d015e224c42a88391442100451440af803a06ac04d880d10c200f44f5820b13f902a602a801d002e36dc023804d035608840278b75007e01c405383ad04ea15e415786212191029e003855700ae3e6c2bf40718356088400e8007001201c402b81ed0ae22ba43ed8861125e026c4c740718356088400e8007001201c40f685710fb62184497809b010344745414071801200742ac804708a20f341c08433000e06ac01d867b20e201ec3948241246207ac2c58f05055e45044be82371fde174201fc01d00aa06ac00b8db70442013c5ba804d008e001c038803f010224fc0298056810306ac11080070aae020402b857b131e27ac50789fd1486020c10582d503d2048c4464081808e00742ab80090ab20e04228839f074a0eb41e685a5144228644c78a29184e28e203dc047000e06ac1a183451c12352c0f5404f808e152c33c8331009d00fe0d58055003a005c6db822116ea01ec00e80550356005c6db822116ea01c401d81ed009a011c2a880db000e002401f8b3d094e11ec04181e90692048c1f983e30cc2327c6738cc7199a10041f7403f835608840238017000e014c01f4071802e0134023800700e2014c5744071809a011c33d80550356007400b8db7044201c40c1804f05bd)) (q (ReplayFast.packedGroup 6 0x154402c82bb025e034c00e837b08a600ec2a58017026a036c0d580090ab2025405a80b304760cb452f81eb05c216a42e0856308f60b8c0b3921500a21974341859b0fce1fac3fa87d70fda14040ce815b0dd2403a01ec01d000e002402a805b007a162c0298f030121014e02d801d00a6156402a85c50b820cbc00381ab0012469a02dc01d00a6156402a85c50b820cbc0138b0f008d00f600e80530ab201542e285c1065e16a400483cd004e011c00b8007035611741c083ad074e2cf40fd82390d1a019c04a80b303fe00f404580830292016c038846708d601dc126807b0fd61fc43f987ef077a33bc68591430ace1ef203dc017003a00240d580530ab201542e285c1065e2cf434680b3000e022c0a485a9012a00f4013803b008e10cc05d90370d6a241448d876112b101de2ab855900a62cf400e80550b8a08e403385a1002e00240d585c1065e1a340598007011605242338fd1012a16a445990370fc101c600e80530ab201542e28b3d0472019c2e0832f03fe01c40d5868d012a16a446490370fc501c6013803f008e0ac43db867a80b70074029855900aa17142e0832f0aae2cf411c80670b4205840d5868d012a16a446e90370fc901560138047003a001c0d5800900aa088406480b3065a25a4046405580b6014c013803b005e00fc02385510866007400b80070012226c03b87df016a220406086bd0f422cf4045816500aa01c42e8812f0b160d2c0334055805e226c44087df003a224c023854b0866005c09a8b7500aa3ab441e8097111a14a405e407780ee009a02dc053003a009c02383ad019a1172029c009004e011c003845b20d601fc2f19231011901460138047075a158c01d8433003a23b4482891308121d8c1ca404f803a011c22985590b8a115401787df1136009c01d803f0a96066433c809716ea166a026cf7f0441009e023800700120134013845b08a617642f08090804f01342d480470a9610cc00e8017000e155c0d580090ab217142e087a30c1a009c49f8da70476158c04c80951c12020c23d857b08b23bdc8f98769011648c40a4858b007a013c2e690370f361f5486b87f2809f3e940238433003a20544828923110e246a01ec8f9206e1fa2013c01d0ab201342e085c5065e011c912803f004e013422080470aa237a478282b7056204b400e85590b8a152c2e087a30c46005c7ae845f1c89009e00e8559009a17042e2832f007e011c2a581ab004e419c1b7868d009e00f43fe89a708a22cf2027c04715d21144068403d835600742ac804d0b82171419780270d1a011c00b800700a6016a013c047003a00242ac804f004e0f342288ae900b5009e027801d001202cc023804d019615642e285c1065e001c2ab807b15d21144028803f002e001c0d58009004e2c2c581808104f2022416a89b9007902260d58088810306ac581803f008e1cbc0848081007a0b54044cc9d03b230aa01ec7e5007a201a040c1ab160607440eb90c480f7013c023805b08a201ec4ea802700d2256c01f8b0b004e06ac462808104f242a2040c1ab215200bc01a81d3123e366203dc047009a032c00e85590b8a170419780070aae0024028c57d0106014202dc01d0ab201342e0803f0aae15fc585895b214a00741bd803f008e15442a58a2700b6485471f8815119203e4489405b803a0dec01f80470aa2152c5138569242a38fc40488bd01f223aa027c047009a032c04a801d0ab217042d4803f0aa2152c21988690fb608dc027859b017e1ad435e87610f4217442c5808108a20dec14a90e9242a2192027c7db10d2011c574845110be164402d90f300cd0136023801d002e001c2ab81ab00120134044807b0afe1164228804f044202cc0c389690ed1013e004801d0ab2011c0268557011201ec2bf8451079a116464b8099014200bc01f85510a96215405a8839226a013c5ba80550ce6485471f809702ba25ea03dc089009a02642b18047186601ec22c80a680f700bc44d803f008e152c00e8017026a002403d87df016a066433c883d012e2dd43b988a081130134023845b08a6178c2f28081967a019e00380091df501360178047003a001c2ab81ab001215640f6804d08ae116c229837b06c60f3403388930fbe215444780b5008229c40614067808e116c00e8017035600241109107030e02ca026c1ab03da00bc01f80470aa2152c00e8017000e002402680670ae224bc3ed886110d20884044905b012a02cc0c3885b10de2c8c4b48311069640e44298de910b2164417387fd10be0a742288dfb15d22ddc5074067835607b401780470a960074003800900ce24bc82d814080cf01340d581ed007e011c2a8801d0b320154591834b1bd2019c2288ae9214e18f414a4067803a06ac02a8221164645c459e4055807e0074004910516e901360d581ed005e011c00e80090ab2116422a83cd018e033a017c047003a0024102802f018e02d2017c205007e011c2a5801d035601343938a83005e026404d804f0142019c61280a508b2015404b81d1064631c465382d50101029604c803f008e152c00e80a5014e025c03d8198814f011c2ab845b048e15ec0418e08814b011c2ab857f08b62ba202ac03f008e152c00e80090ab211642288097079a066403d805480cf026c03340a1808e007477e409b809a00bc04c801d040a011c393803f0a96) (ReplayFast.packedGroup 6 0x1dc6628387012e038458f40e78296054402580450346049474381cb00fa01dc049809701ce01a408f8da481cf28b469b8b3f070e0382025c04b01360642022c08b0bf60112061c0c3224901160a5804502a205d42fd83bb01ce01dc04981a300d2023c1ff8a4301fe3512070cf5f218501160de8c4f0bf6052c10b80df008a05d206fc07302f101162fd914b001a00dc0a88077038201940228d43147a304c1c3802f89d600ba022c0972296003404a85f5179a29145a4838703fa00dc12e81b30dee1bec37c8d950d561b1439f878321b2165408b907d01c23edc06f8375008a10d4290846d08de0cdc73241c1806e033c6a180ff1479033e34d80ce837b052c0de911901cf011c073807e82f316146ec84e309ce05e433c8551091e06746f841bda296012c09341bb805a258c1b941b9805a03fa0dbc69b218102fe03480be83630f6470e413b82763e348e840eb805a03aa0d5c46b007906a60328dd1215901f603e914a834f17ec6ad41a5860e0b820d1c02d006e26f20d0c06521ba3a0c67d419f83fa437473e8d3280fb01cc20f821900fa3f3205ac217050a07248ca81f1048e02d203ec07d01690676266861e83370e14763418988fa06246dd419987c611820cbc08b09463e3c0c080970ea506562758dd883273ca47f9813f18da10ba0c8c047009601fa051c0a30135012e251828d038e012c073418fa2ba02b2049c097012504861c3802f88d200bc23341118242128c0c591e509ce0732025c04b022100be242802e814713ac0518e3681cf128c0738f8e8147028c0b58ebf1d261244719417b806605ea0c6c0332179062e2518468819701a40654189a1120adc744418788fa157c6e3415182a206162fd85f518c9060e037847e82ff0fa423b8df082fb374c6c5896a82f71014857417787ce05da0bcc58500e638cc1f083cc82ef38cc1e5401d80d2019400e41758bea33aa0b8c2d91be505be85c8b2482db17ec2fa8d7a82d30b4c076416785aa03b2007c00f1332004457e400f802a003a049c0d90125058e0b180190026273a0b1cc3b002228120b0c5fb176d057e67d85f319ed057666185f31989056e5cc85f31729056669485f31a59055e68f85f31a35054e65d85f3197d05468508c468227044c840414f893e052e62191088293349c2f98d22825317ec094414783fa1bec38b81af1d0238620a2c06322b1050e23a83c8823305a408c414187ca3a8209fc3e503dd04f67df85e882770f9477940098a52002209cc0631c8504ce032887c8263004c5b3412f8bf6336a096c129190504ae55085f3154904a62fa8caa824f17ec092c5f5177d048e2fd85f515bd047e12e82d0823b17ec64e411980da18d40aa411585b20512089c06d0a8e05ac2728c56801f003c4e7410f8e420952033c1d300cd04360458a068217022c4fd406780d2019a084c6fb1e9633da07ec74b0e7e03f472f410788ca121472f4105a1ba358a018c20b00c200c44bb825322190406036808281ff0e1c008869d1cce1d0407ec4851e2200f2015c01103a200ac03340fb8ac247ba07cc0f5141103de23e8697038a119207ac401011d03be018805f041603bc4bb813f1b7103ce2b0836081e3157c1d48cc0814701fc04280a281df0184018820b0d6103b603091ca81d70e1c60140e9a01240f2072c55d00e1038e2f1842e81bb022c4cd40db83a236f474a40d98032424a06bc9f303a2253206ac1271b41034e0e984a4800f0084003409f8062027a05fce91017d03461ff808e80a30e1c066400b803e002a026c04d00a1033e0fe8250819b3b341b9846b0e8e119c3ab8ee081970ffc75c8ef5246503266ca907c81873bd46dc40c19dea4622023c4a3008d02fe0ec86fb0f120f5c0d840bd802a41fa013c02508fa1a5c7c78465174a126c01340bb8a623eb205bca7301162722059cc0f0bf62fba057c9c90bf6270a056d115015317ec2fa8c1c80930e1c02440978042025a003c0071ca1029e0038e8c814b001c8c840a3800e1a82050c0070efd026e0038e6a8133001c7274097800e367a048c0071dcd022e0038ff48113001c6fa4083800e39e2040c0071c3501fe0038e2e80f7001c7454077800e1c62005c007001501c6003855a80cf1a6c6d287070379016e5f185f517a901560fe805480b30f4c72c4057800e37aa02ac06912e1014e10683ff00a6193432885b70f264622029c3ff041a077c3c681f880a3307c2f98c1a809f0f6471e404d8bf2440a023cf8f051a11a431285311e4900fe29991e4807b0e1c765402f88d63932013c50909d900766038bec8037001c00d4017979217cc5e340098146463a003c559001206ac003801d008e10cc2a58551007e009c01d803d08a2114c22a837b00ae016415d802f002e025405a80b300a608ec52f81eb0b5217048a48563242a01442cd85cd0fce1fac3f690cd0f2d005e023854b007a15441fc804f004e011c01e8451000e115402b803f0aa2016415d812f002e24ec1208202805f009c0038047007a114422a805908a600bc06d858b00a6013c330804d047609042c7404d81b6162c029804f0cc2009c023803d08a2001c22a805700b20aec229802f003a06ac2ac82e1040601342c7404f804e011c01e8451000e115402b8059057606ac1a083491bfe07ac2b1804e80a7009c023803d08a2001c22a8057007e))) (q (q (ReplayFast.packedGroup 6 0x330a00fc05f031d003e007910f003e4574003401f801e037c01080ad003e43fa010c01b000d003e09180df008e003a00fcffd1dea3f7a007c00f00ae001c06f801f031e3d0438b85f5020a333a00fc01f013200cc2fa85fb015235e40708cea801f037c0038079003e0da40078c0b004e17d40c780330041009e8dd8e1707ca04ec8d8850d0cbe05041a4813c801f001c8ae800f01bd008666781691ac9003e2fd85f50066003c08f805a801f00cc0078ce301c235da007c03302d233aa003c027000e00f40b18021001d00f60138007007a01ec06c403d800e009c008801500423982013c043221e010c06f8033004e00f4031840102be01440b5403d800e010401380df0086023403e90ff0b0a00f43cf873b07fa032203ec07d19dd02360038a0900fb01d42c281948083037c02380410086001c03e90fe8083010c06f804102d5009e06f8047000e037c0218369011a009c87f408d8086037c003808d00660104047814900fa344405081fd017a00840b740418292054c020815881430184047c0bd1965023600380bd1411009e03a802680fb2d9405040438246037c02180478802018c019808e8087313c00380df008e048c09b85f509d6406c030803300fa00cc7d180430e8200f203ec4eb2036352405a8d40807b13ac736803c808f02f4003404380c200cc2fa8a45016a28ea013c0fb0325001e00380270022260c0b1800f01be055407b8a08805b05fc6ec4027815a049400380df00fa009c0328aab130600b455981b50d3a1d042f88ab5008e295c0218f09154e3aa405f8131155e2ab40448ab0808701943488d9300061bd4559895512ae0344558816700ae2aba013c07d024a001c06f802700ca42c43a6875b0e82010c046840101ce0dc467d408d808600cc03280ff19dd010e019806501f1009e03e8125000e037c8588f410eb61bec38b808d0086056c2f8802701c603a42b0804701222e4c68781151a5903a669980e71a25038e68680e71a4d009e0fe819f1cfa366c0138b30811b42c43ad8a0901ce285203ec007221e049400380df00fa03c4046803306d242c47a0874d0e821c5c0a380e902ca16142ae8f3320360fb429780e303f6080473e9031110a34b2071c55d0b4a06fc071416599e63484693803d209617dc2358df11a4903a6037874d06d203a479983fd037503a66798d211a2e161c0744147806603b40a38ae481e3037c09281fd1e8202e637d8717035e3a04381408d940a02345068f410e2e02e473e8a1481733d0438b8585006607ec03783ed01d2282c50a81bf02e2283a046c1fd0066019478a82d9142901f606f8125000e01f40b5404183fa3b946ea81650e2201047b9407d806605cc03e808d01da01bc15c83e701e227e4690408d85722f7a03ec1731e821c5c032807d1d2e39f468f407d806601940fd806f05720f9c011808d1a2e02e41c6807c82e73d0438b86fb006607f48428ea71cfa34c46cd8d1f030e0b420b5d0991421059e03281fd210a07dc0fa81af0542098c16782291ce105960198405041e1acc772415ba1621d6c68880e71a61010e06f8f410df6017c01983690b5210140bd818d044a3cbc24291c704da056c04783811a162c941328f4b0396010c8db8f891265056e02f803301a23442092c00702a503ee794813f0bb6175c2de81f0800f001c00880ad1322001c06f815b024a004400c909f002200540b285f501f626820b2c011002a00048f08401190e17d486e89a10e2e46e434b415b8022005400c85f5143626840aac06f014d049600889fe823717ec56a40078246037c00380ad00be17d408d803301ea03fc515411b9e821c5c09290dd05a600cc2fa8169201a1d6c02f811b02aa07e420080e7035208145228d7903f61a547978d7282ab34d402b8d62824b00cc806875b0bea333c0738cea800f001c054411f982a059c60e400781be04dc003811f00be00cc07f411f9e821c5c86e80330bea05a408f85fb1a92015c6bc411f8bea04946a240079e8200cc02f8723023e001c8ef41378bea04da0a3c40520f9047e08f82050265049615c8d76823f09540e18da4823735940738d7a823317ec5a441178bea426a084c0270295039e2008ec281bf053c061c0b100db34242f98d04804301b40b28021031102c60a780b0817b13ac5b28ebf0e1e34ec7fc40b585aa07f478a40b18bea069a055c14f196101f60ec91c4808b01140a9814b0096011403e806900ee054406f82191f7a3a1c13881cb00d6022c04b80e7213a045c05580bd0212022405a81f107fa091c0588173018504265948a0d070e38d205ecb21017a042208bcb8d15ce26b44a68b9481bf054403b807d012e01a40a5804b008a022c073909d01be33d407f8a0e81bf427406840ab80d2051c39f8759017a0f0c590407d82960114055807d187e01dc6778097009601f45c88e8703963ef41388b25011628241c386a91f6a121435584650e7606aa055c045015643fc0328135008a05440a5804b042e452c06f800d00ee045c01b80030d361bd438b8119238239f410281fd15c633cc07f8a0c8233068469340ab808a43fc0a58077015a025c10b84eb08d2123c039811b08ce0ee41f58483079605ac055815502320b7208bc04b02b5039e00c801500220372070c1fd035101162fd808b029605440258045024a3a1c0e580e71406) (ReplayFast.packedGroup 6 0x10c058400980ee001a000c0b102a204a400b8025024e016401180010012053c03e80a9016a00540394017824e016409480230002002401a85f50bf606140a7807d011a30746bc801900a5002605e84eb02a201d409a803504f200ac2fd846708d211ac24280170d3a3b0479b8eb91da2399c892874103a60ff421b84bf00120f2c37683d30e9e3b241cb40178032005405f40018252016409382790002005c00f8ebf090a02740618044803f04dc03280a8802f008c0948127002e05442fd8001006a09e46a18cc503fa01847208abd03a2007a00bc12900b2049c00b807d00c213ac000803500f605442fd8121003e293c0528992803f022c0474017804604a4014813700ca022c00b85fb015e304c0fe801e804704a402c81270b0a0fb47aa8063004600a62fd8050804705442c283ed1eaa008c13c85fb005200646628ae51dbe2af2031c0590252049c2fd827902a217d4011806f0b0a020c0e88f070e0e018c6a4408381162912014d07f0e0e16142c582791e8a17d4014807080b302c409b8127025201640a885f5006e17ec6b480831af602246bc80bb003200546a480250169020e2fa85fb1ad202840418015015a01ec05a4059824e00dc0a885f50e7a17d403485fb1ae6031402c802500320232062cb49152e35ca060c019006102fe03d8b36817701a406740a78042308202ac14f00a901ce010803900a6058401081a900ca09e403940a5814e029400a8031197d029600a803102e900ce019814480cf17cc096404f809e04b202cc067004101262a4804880a3016402840a1a1f60082018c0310041020e6c7802080ff17e4010407380e606b479b407380ca043a036c0430251015602a8cb08007000c616401d803a01fa02fc0a1213a31d202ac02118e9013e2f98027825231fa002c0050b0a0f9423c807308c2475c09f834d004e013a011c1830ac2008c05d82b880a707f40d4800280a32f9c02f8aa4804f0ea4013404f87ca11d407940498922035201ec0150032004450e8025134500be2fd8020805b08540624021829e000e001806c803f07441c38e950f7a1bdc2358d95020d000e00f805502a2006401c814b00de000c016815900420114202803d090a11942359097014a05aa010c14b00de00b40ac820d003200e4041802f02d602b403286528007052c1dd801900720d3c0108003008a01841058049015a3d6c04f897703fa074c16c84f102ae44f4072404989d6119c0c5811308d1000e00c8039005e02b403280030092022c0b5402f805e022c1c3816a803f01540a88019009e01a400f805102d604040568053014f022c0224051803200e45b3838700a203f40d8815907fa1c1c3c481490112160c38a815680a71004077401f82a2013c0348055003200e4053804504161004060801f0d3e055c70c81490aba014a053c08b037205aa02cc06100ca29ca02ac08d00da031c02a8059014e158405f8004814f082c03081510ca605240b584a51ee2074c0ab4059818e009402a815100b21584029c20b02a206d4136804f014e10040488053044208945988d3104ca252202cc20b0292013c0fe84a50802036c0e983c102d601640ab40c780aa011205cc06f0059015602a814a805b161c016405580aa02340128023017602e42aa81991be1030e23c807309d6119c23a817680ab015403b8cef19da33ec0298cf480af3e3c251818b1bee1d4c0c08f2480ab015c04581510292013c02a816a80af015c04640c188021d343ad80c11c5502fe2d480a68177371c05cc475017a11e41f38e331ff230140638eb4816b17d408c40a781220562050c0391e31004e00983b88133117c0ce8482811f045c0b5408d979a057a01fc0830316128c01f814d23c900fe0c58f8f094600fc792402da09600b2009c5490a5a02ea007c0390026003c81a407fa1da016a03cc20b22a5011e0238dbe80c7004c075402580c6009403f807880fb04dc0a9407980c601e4084808b00c501e603980a680c705540a791c7090a1a5c26b8045009e36a4061404f989e43fa023cdc91e85009e0138fbf0692197a022c123221d010e02280068083161c03880411be215441ef89f8808311d41af89f8801f373c0074005829e16140c9856107ca001474f8e8518da050a01ec0610319009e8e88c6d0275007e1c280cc800f001c0a8400f8e821d340cd4007800e443c0918007801e006400f815f003e003c00a800701be006c87f80f700432cb42f98b30803f003c00c8bcd001e005406f801f0bea17ec07b8b48803f0084627400f801e443c091800f800e45740078027003e010c06f808902ae00cc020869d0e8200f2007c043001e057a00fc0630086009c06f8033000e0da400d801f155202b434e875b008e078c8398fb10aba0c9c111823f0afe0e040bd8d2d01ce343a023c0330d1e1abc34e875b0e9a011c3a283851a32013c68540638086003c67a80df0086003c5f48f410e2e32bc0b88cfa8087008406f8033189e018c07a4027804e037c019800f000e006c00f804301ea3432027c20f027203b2021c0330d3a1d6c021804f036e32ca023ccb91b7e32d2021ccaf00c207f48e480b88083018402f8bd4807b0e146208e66804f009c2fa85fb1af1009e013800701be007c2fd85f52392430467540278bea003c6a080df000e003c00f85f523921c5c8ae80ad21ba)) (q (ReplayFast.packedGroup 5 0x32ba006c08b012e024c02b8009029e000402f801d00aa1a6c37d800d002632ba006c009000a00840538c7b161a42dc013400b8012013a003c00701be00a400780098086037a003c14f001a001c02a800b18d5001e004800d000a053c00b8019003634046768d0319fe30f4003877d0219006e00b800d00a9006600b800d0155005e058800d8086005c033800c802f00340088016801b054401380170032001401c8021001a006c2fd8d431a7e034c55e401b804200940228061005e031200bc151003600640218017004e074c0028ce319be172c2d98045001a32ea00bc02b0046019c2f98039154a0bbc00b84051ad9008e03b815c803733642fa8cb48033053c0118031006a335c0218c6f02a200640198ccb006e088454e82110076006c4fd403b869e00ec0e88387076a07b44a24037806a00c40068cb480670f641ff80331e5a042c54e4035808600d40188151006e006c08e801f001a355a01bc02302a207f400c80350062047401c800d1eb602ec5624035806200840218c788063008c01881510086009c01c81d3211e1bfc7a6800f00fa003403c4031808617d40074023869e00140a88019008600c4011812918f5008e0028035004632da01ac1d3000a0084006809f023500c60028cd51a2e32540068031159100ae2f98ce6802700140098cb7196600dc8ac4017800a3382009c00116f9002e2fd8054800b037c0a8800b005604dc00b800b000a17e42fa85fb000202246a48d7f006a3e3c0c58013032e040c79240178bf6002c00280170046074c0068035157a007c0be808115c900d600c80310089008e0e9800d0bf604ac662804719cd005e014812f005200342fd8d3f01822b3a005c043009d0016004804f000a01f4010800b00ba037c01c802502a215841a785fb0bea03140488016800b00d4002800902a204a40118122800b001401ac009001d00ae0108152800b00040a5856123de02440028056802317d4010400f80fa0084027400d98860004014816d0056054403b8035001e003400c8011002a024c04d803f01b9003e0008f8f08d601dc00780391b12022c04b85fb1dde331472a8b1e806b065c000400f812a016c10685fb17f602cc00780b68057000402581288053005c0368151003204dc018816d008a17e42fd85f5026e01b40a88017003200e4000820d019604cc014804d014635aa014c1971839005e0218129026e00a403b8151007200040148017012617ec6a38a1d041a194c099806917fa028c69b4029824605440368017004701f400fc0310bf600f200bc08b0002005c04080491756128c82f8111007d005e2af801b1c0a162403840018002) (q (ReplayFast.packedGroup 2 0x1c005800519be00bc6bc4007800a001c2f98ce0800f0044005400382960024027800d000e3fdc275800504de138c05c806b0082412c6f880990cde0fa41449059083e3f34045800304da000404d8287010e021401681a4801b01dc045800d032e01ec000800b00070084004814f00aa000c65d8b1701ae) (ReplayFast.packedGroup 1 0x1f400580210bea002c0028151004200bc00081fd0006011403f8f5b229e007c6bf801504e2128c72e8b48800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32106 : (runProg 6 (evenMask 217) (s32106,get4 s32106 0) p32106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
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
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h67 h70 h73 h82 h85 h89 h105 h115 h122 h125
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s32106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4066,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u70 Z1141 70),(R Z6827 u85 85),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1990,Z7456,Z1990,Z1990⟩,(R u57 Z2952 57)⟩,⟨⟨(R u70 Z288 70),Z4354,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1380,(R (R Z7092 u82 82) u122 122),Z1380,Z1380⟩,⟨Z2180,(R Z7586 u89 89),Z2180,Z2180⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z536 u9 9),Z4626,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1559 96),(R Z7206 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z7700 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨Z761,(R Z6736 u85 85),Z761,Z761⟩,⟨Z1818,(R Z7334 u85 85),Z1818,Z1818⟩,(R Z2678 u115 115),Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4134,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1197 u85 85),Z6852,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2020,(R (R Z7490 u82 82) u89 89),Z2020,Z2020⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z316,Z4418,Z316,Z316⟩,⟨(R u32 Z1424 32),(R (R Z7115 u85 85) u122 122),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2230 105),(R Z7624 u122 122),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3333⟩,⟨⟨Z593,Z4706,Z593,Z593⟩,⟨(R u96 Z1600 96),(R Z7238 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R Z7723 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3559⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6761 u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1851,Z7360,Z1851,Z1851⟩,Z2781,Z3831⟩⟩,⟨⟨⟨Z160,Z4206,Z160,Z160⟩,⟨(R u96 Z1238 96),Z6879,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R (R Z7516 u82 82) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3108⟩,⟨⟨(R Z379 u6 6),Z4482,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1463,Z7141,Z1463,Z1463⟩,⟨(R u48 Z2261 48),(R Z7648 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3413⟩,⟨⟨(R Z640 u9 9),Z5235,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1643 96),(R Z7280 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2453,(R Z7760 u122 122),Z2453,Z2453⟩,Z3641⟩,⟨⟨Z967,(R Z6781 u85 85),Z967,Z967⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7397 u125 125),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z2834 u115 115),Z3877⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4282,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,Z7066,Z1317,Z1317⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7558 u82 82) u122 122),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z483 u9 9),Z4546,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z7172 u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R Z2318 u41 41),(R (R Z7681 u85 85) u125 125),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3452⟩,⟨⟨(R Z695 u6 6),(R Z6307 u89 89),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1759 u97 97),(R Z7312 u82 82),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2554 113),(R Z7805 u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨Z1015,(R Z6807 u89 89),Z1015,Z1015⟩,⟨Z1953,(R Z7430 u85 85),Z1953,Z1953⟩,Z2876,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1159,(R Z6831 u89 89),Z1159,Z1159⟩,⟨Z2002,(R Z7467 u125 125),Z2002,Z2002⟩,Z2962⟩,⟨⟨(R u70 Z294 70),Z4370,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1404,Z7099,Z1404,Z1404⟩,⟨(R Z2212 u41 41),Z7597,(R Z2212 u41 41),(R Z2212 u41 41)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z548,Z4646,Z548,Z548⟩,⟨Z1572,(R (R Z7212 u82 82) u122 122),Z1572,Z1572⟩,⟨(R u112 Z2378 112),(R (R Z7704 u89 89) u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506⟩,⟨⟨Z765,Z6740,Z765,Z765⟩,⟨Z1826,(R Z7341 u85 85),Z1826,Z1826⟩,(R (R Z2731 u85 85) u125 125),Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4150,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1206 32),Z6859,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2024,(R Z7499 u82 82),Z2024,Z2024⟩,Z3075⟩,⟨⟨Z334,Z4434,Z334,Z334⟩,⟨(R u32 Z1431 32),(R Z7119 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2234,(R Z7630 u122 122),Z2234,Z2234⟩,Z3351⟩,⟨⟨Z606,Z4726,Z606,Z606⟩,⟨(R u96 Z1604 96),(R Z7243 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R (R Z7727 u89 89) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3613⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6766,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,(R Z7369 u125 125),Z1858,Z1858⟩,Z2787,Z3859⟩⟩,⟨⟨⟨Z165,Z4222,Z165,Z165⟩,⟨(R u96 Z1245 96),(R Z7042 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R (R Z7520 u82 82) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3115⟩,⟨⟨Z386,Z4498,Z386,Z386⟩,⟨Z1473,Z7158,Z1473,Z1473⟩,⟨(R u112 Z2275 112),(R (R Z7659 u85 85) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3424⟩,⟨⟨Z648,Z5513,Z648,Z648⟩,⟨(R u96 Z1649 96),(R (R Z7291 u122 122) u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R (R Z7767 u122 122) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3647⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z6792 u125 125),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1918 u97 97),(R (R Z7410 u82 82) u125 125),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2840,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4298,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z7071 u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z7567 u85 85) u89 89),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3235⟩,⟨⟨Z501,Z4562,Z501,Z501⟩,⟨(R u32 Z1522 32),(R Z7185 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2334 105),(R (R Z7685 u85 85) u122 122),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3458⟩,⟨⟨(R u70 Z705 70),(R (R Z6521 u89 89) u122 122),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1765,(R Z7318 u82 82),Z1765,Z1765⟩,⟨Z2647,(R (R Z7816 u122 122) u125 125),Z2647,Z2647⟩,Z3708⟩,⟨⟨(R Z1036 u82 82),Z6812,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1958,(R Z7434 u89 89),Z1958,Z1958⟩,Z2888,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z6836 u89 89) u122 122),Z1167,Z1167⟩,⟨Z2009,(R Z7480 u122 122),Z2009,Z2009⟩,Z3006⟩,⟨⟨(R u70 Z298 70),Z4386,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨(R Z1408 u89 89),Z7105,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2219 105),(R Z7604 u125 125),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3321⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4666,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),(R Z7224 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R (R Z7709 u89 89) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3517⟩,⟨⟨Z769,(R Z6745 u122 122),Z769,Z769⟩,⟨Z1834,(R Z7345 u89 89),Z1834,Z1834⟩,Z2750,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1215 32),Z6870,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,(R (R Z7506 u82 82) u85 85),Z2029,Z2029⟩,Z3087⟩,⟨⟨(R Z347 u67 67),Z4450,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1445 96),(R Z7124 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R (R Z7634 u85 85) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3385⟩,⟨⟨Z616,Z4979,Z616,Z616⟩,⟨(R u96 Z1608 96),(R (R Z7247 u89 89) u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7731 u89 89) u122 122) u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3617⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6770,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1865,(R Z7385 u122 122),Z1865,Z1865⟩,Z2807,Z3863⟩⟩,⟨⟨⟨Z186,Z4242,Z186,Z186⟩,⟨(R u57 Z1261 57),Z7053,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2067 112),(R Z7533 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z3124 57)⟩,⟨⟨Z404,Z4514,Z404,Z404⟩,⟨Z1481,Z7163,Z1481,Z1481⟩,⟨(R u112 Z2285 112),(R Z7665 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3433⟩,⟨⟨(R Z665 u73 73),(R Z5987 u89 89),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1723,(R Z7296 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2481 112),Z7783,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨Z992,(R Z6796 u82 82),Z992,Z992⟩,⟨(R Z1923 u97 97),Z7421,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2864,Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4314,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,Z7080,Z1360,Z1360⟩,⟨Z2156,(R (R Z7575 u85 85) u122 122),Z2156,Z2156⟩,Z3256⟩,⟨⟨(R Z510 u73 73),Z4582,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1535 32),(R Z7190 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z7691 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩,⟨⟨Z720,(R (R Z6530 u89 89) u125 125),Z720,Z720⟩,⟨(R Z1787 u33 33),Z7323,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2665,Z7838,Z2665,Z2665⟩,Z3724⟩,⟨⟨(R Z1041 u82 82),(R Z6817 u125 125),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u70 Z1963 70),(R Z7439 u89 89),(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R u57 (R u49 Z2895 49) 57),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z6844,Z1193,Z1193⟩,⟨Z2016,(R Z7485 u125 125),Z2016,Z2016⟩,Z3032⟩,⟨⟨Z309,Z4402,Z309,Z309⟩,⟨(R u32 Z1414 32),(R Z7109 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2226 105),(R Z7620 u122 122),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3325⟩,⟨⟨Z586,Z4690,Z586,Z586⟩,⟨(R u32 Z1580 32),(R Z7230 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7719 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3525⟩,⟨⟨Z775,(R Z6753 u89 89),Z775,Z775⟩,⟨Z1845,(R (R Z7352 u89 89) u125 125),Z1845,Z1845⟩,Z2762,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4182,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1229 96),Z6874,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R (R (R Z7511 u82 82) u85 85) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3101 u122 122)⟩,⟨⟨Z353,Z4466,Z353,Z353⟩,⟨(R u96 Z1452 96),Z7133,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R (R Z7639 u85 85) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3394⟩,⟨⟨Z622,Z5055,Z622,Z622⟩,⟨(R u32 Z1636 32),(R Z7262 u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),Z7755,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3632⟩,⟨⟨(R Z957 u17 17),(R Z6776 u122 122),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1869,Z7393,Z1869,Z1869⟩,Z2821,Z3873⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4266,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1313,Z7058,Z1313,Z1313⟩,⟨(R u112 Z2074 112),(R Z7553 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3184⟩,⟨⟨Z475,Z4530,Z475,Z475⟩,⟨Z1486,Z7168,Z1486,Z1486⟩,⟨Z2303,(R (R Z7675 u85 85) u122 122),Z2303,Z2303⟩,Z3439⟩,⟨⟨Z671,(R Z6221 u122 122),Z671,Z671⟩,⟨(R (R Z1736 u33 33) u50 50),Z7305,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2517 113),Z7792,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3668⟩,⟨⟨Z1005,(R Z6802 u82 82),Z1005,Z1005⟩,⟨Z1930,(R Z7425 u85 85),Z1930,Z1930⟩,Z2869,Z3982⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4330,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1374,(R Z7086 u82 82),Z1374,Z1374⟩,⟨(R u105 Z2167 105),(R Z7582 u89 89),(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R Z3261 u125 125)⟩,⟨⟨Z522,Z4606,Z522,Z522⟩,⟨(R u96 Z1549 96),(R Z7202 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R Z7695 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨Z746,(R (R Z6708 u122 122) u125 125),Z746,Z746⟩,⟨(R (R Z1812 u97 97) u115 115),Z7330,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2674,(R (R Z7847 u122 122) u125 125),Z2674,Z2674⟩,Z3759⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6821 u85 85),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u70 Z1970 70),(R (R Z7443 u89 89) u125 125),(R u70 Z1970 70),(R u70 Z1970 70)⟩,(R u57 (R u49 Z2908 49) 57),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4070,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z6828 u85 85) u125 125),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1993,Z7459,Z1993,Z1993⟩,(R u57 Z2953 57)⟩,⟨⟨(R u70 Z289 70),Z4358,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1383,(R Z7096 u89 89),Z1383,Z1383⟩,⟨(R Z2188 u122 122),(R (R Z7587 u89 89) u125 125),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z538 u9 9),Z4630,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1560 96),(R Z7207 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R Z7701 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3501⟩,⟨⟨Z762,(R Z6737 u89 89),Z762,Z762⟩,⟨Z1820,(R Z7335 u85 85),Z1820,Z1820⟩,(R u113 Z2708 113),Z3764⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4138,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1198 u85 85),(R Z6853 u122 122),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2021,(R Z7491 u82 82),Z2021,Z2021⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z320,Z4422,Z320,Z320⟩,⟨(R u32 Z1425 32),(R Z7116 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2231 105),(R Z7627 u122 122),(R u105 Z2231 105),(R u105 Z2231 105)⟩,Z3335⟩,⟨⟨Z595,Z4710,Z595,Z595⟩,⟨(R u96 Z1601 96),(R Z7239 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R (R Z7724 u89 89) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3560⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6763 u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,(R Z7361 u125 125),Z1854,Z1854⟩,Z2782,Z3832⟩⟩,⟨⟨⟨Z161,Z4210,Z161,Z161⟩,⟨(R u96 Z1241 96),(R Z6880 u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3109⟩,⟨⟨(R u70 Z380 70),Z4486,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1466,Z7143,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R (R Z7649 u85 85) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3417⟩,⟨⟨(R Z643 u9 9),Z5241,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1644 96),(R Z7284 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R Z7762 u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3642⟩,⟨⟨(R Z984 u115 115),(R Z6782 u89 89),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7399 u82 82) u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R Z2835 u115 115),Z3878⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4286,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1325,(R Z7067 u125 125),Z1325,Z1325⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z7562 u82 82),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,Z3211⟩,⟨⟨Z497,Z4550,Z497,Z497⟩,⟨Z1519,(R Z7174 u82 82),Z1519,Z1519⟩,⟨(R u105 Z2326 105),(R (R Z7682 u85 85) u122 122),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3454⟩,⟨⟨(R Z697 u6 6),(R Z6345 u125 125),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1761 u97 97),(R Z7314 u82 82),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2628,(R Z7809 u122 122),Z2628,Z2628⟩,Z3683⟩,⟨⟨Z1025,Z6808,Z1025,Z1025⟩,⟨(R u70 Z1954 70),(R (R Z7431 u85 85) u122 122),(R u70 Z1954 70),(R u70 Z1954 70)⟩,Z2878,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z4086,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z1160,(R Z6833 u89 89),Z1160,Z1160⟩,⟨Z2004,(R Z7476 u122 122),Z2004,Z2004⟩,Z2965⟩,⟨⟨(R u70 Z295 70),Z4374,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1405,Z7101,Z1405,Z1405⟩,⟨Z2214,Z7599,Z2214,Z2214⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z557,Z4650,Z557,Z557⟩,⟨(R u32 Z1573 32),(R (R Z7214 u82 82) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),(R Z7706 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3510⟩,⟨⟨Z766,Z6742,Z766,Z766⟩,⟨Z1827,(R (R Z7342 u85 85) u125 125),Z1827,Z1827⟩,Z2734,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1209 32),(R Z6860 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,(R (R Z7500 u82 82) u125 125),Z2025,Z2025⟩,Z3077⟩,⟨⟨Z335,Z4438,Z335,Z335⟩,⟨(R u32 Z1432 32),(R Z7120 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,(R (R Z7631 u122 122) u125 125),Z2240,Z2240⟩,Z3352⟩,⟨⟨Z612,Z4730,Z612,Z612⟩,⟨(R u96 Z1605 96),(R Z7244 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z7728 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6767 u85 85),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1860,(R Z7374 u122 122),Z1860,Z1860⟩,Z2795,Z3860⟩⟩,⟨⟨⟨Z181,Z4230,Z181,Z181⟩,⟨(R u96 Z1247 96),Z7049,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z7521 u82 82) u89 89) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3117 57)⟩,⟨⟨Z389,Z4502,Z389,Z389⟩,⟨Z1475,Z7159,Z1475,Z1475⟩,⟨(R u112 Z2279 112),(R Z7661 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3427⟩,⟨⟨Z654,Z5592,Z654,Z654⟩,⟨(R u96 Z1652 96),(R Z7292 u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R Z7768 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3649⟩,⟨⟨Z989,(R Z6793 u82 82),Z989,Z989⟩,⟨(R Z1919 u97 97),(R Z7412 u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2841,Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4302,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z7073,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2136,(R Z7568 u85 85),Z2136,Z2136⟩,Z3236⟩,⟨⟨(R Z506 u73 73),Z4566,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1530 32),Z7186,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2339 105),(R (R (R Z7686 u85 85) u122 122) u125 125),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3460⟩,⟨⟨(R u70 Z706 70),(R (R Z6522 u89 89) u122 122),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1770,(R (R Z7319 u82 82) u125 125),Z1770,Z1770⟩,⟨Z2648,(R Z7817 u125 125),Z2648,Z2648⟩,Z3716⟩,⟨⟨(R Z1037 u82 82),Z6814,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u70 Z1959 70),(R Z7435 u89 89),(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z2890,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1173,(R Z6837 u89 89),Z1173,Z1173⟩,⟨Z2010,(R Z7482 u125 125),Z2010,Z2010⟩,Z3009⟩,⟨⟨(R u70 Z299 70),Z4390,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨(R Z1410 u89 89),(R Z7106 u125 125),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2223,Z7608,Z2223,Z2223⟩,Z3322⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4678,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1577 32),Z7225,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R Z7710 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3519⟩,⟨⟨Z772,(R Z6747 u125 125),Z772,Z772⟩,⟨Z1840,(R Z7349 u89 89),Z1840,Z1840⟩,Z2754,Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4170,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1218 32),(R Z6871 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,(R (R Z7508 u82 82) u85 85),Z2030,Z2030⟩,Z3088⟩,⟨⟨(R Z348 u67 67),Z4454,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1446 96),(R (R Z7125 u89 89) u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R (R Z7635 u85 85) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3388⟩,⟨⟨Z617,Z4983,Z617,Z617⟩,⟨Z1624,Z7252,Z1624,Z1624⟩,⟨(R u112 Z2431 112),(R (R Z7732 u89 89) u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6771,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1866,Z7386,Z1866,Z1866⟩,(R (R Z2810 u51 51) u53 53),Z3864⟩⟩,⟨⟨⟨Z187,Z4254,Z187,Z187⟩,⟨(R u57 Z1267 57),Z7055,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2070 112),(R (R Z7536 u82 82) u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3163⟩,⟨⟨Z459,Z4518,Z459,Z459⟩,⟨Z1483,(R Z7164 u122 122),Z1483,Z1483⟩,⟨(R u112 Z2286 112),(R (R Z7666 u85 85) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3434⟩,⟨⟨(R Z666 u73 73),Z6111,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1725,Z7297,Z1725,Z1725⟩,⟨(R u112 Z2487 112),(R Z7784 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3660⟩,⟨⟨Z993,(R Z6797 u82 82),Z993,Z993⟩,⟨Z1924,(R Z7422 u125 125),Z1924,Z1924⟩,Z2865,Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,(R Z7081 u125 125),Z1362,Z1362⟩,⟨Z2162,(R Z7578 u89 89),Z2162,Z2162⟩,(R Z3258 u125 125)⟩,⟨⟨Z512,Z4586,Z512,Z512⟩,⟨(R u96 Z1546 96),(R Z7191 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R Z7692 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3467⟩,⟨⟨Z724,(R (R Z6532 u89 89) u125 125),Z724,Z724⟩,⟨(R (R Z1788 u33 33) u51 51),Z7324,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2671,(R (R Z7841 u122 122) u125 125),Z2671,Z2671⟩,Z3741⟩,⟨⟨Z1044,(R (R Z6818 u85 85) u89 89),Z1044,Z1044⟩,⟨(R u70 Z1966 70),(R Z7440 u89 89),(R u70 Z1966 70),(R u70 Z1966 70)⟩,(R u57 (R u49 Z2898 49) 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4118,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1194,(R Z6845 u122 122),Z1194,Z1194⟩,⟨Z2017,(R Z7486 u122 122),Z2017,Z2017⟩,Z3035⟩,⟨⟨Z310,Z4406,Z310,Z310⟩,⟨(R u32 Z1418 32),(R Z7110 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2227 105),Z7621,(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3326⟩,⟨⟨Z588,Z4694,Z588,Z588⟩,⟨(R u32 Z1581 32),(R (R Z7235 u85 85) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R (R Z7720 u89 89) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3540⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6754,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,Z7353,Z1846,Z1846⟩,Z2771,Z3828⟩⟩,⟨⟨⟨Z141,Z4190,Z141,Z141⟩,⟨(R u96 Z1232 96),(R Z6875 u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R Z7512 u82 82) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3103⟩,⟨⟨(R Z375 u6 6),Z4470,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u96 Z1456 96),Z7135,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z7640 u85 85) u89 89) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3395⟩,⟨⟨Z628,Z5158,Z628,Z628⟩,⟨(R u32 Z1638 32),Z7263,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2435 112),(R Z7756 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3633⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z6777,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1871,(R Z7394 u125 125),Z1871,Z1871⟩,Z2822,Z3874⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4270,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1314,Z7059,Z1314,Z1314⟩,⟨(R u112 Z2076 112),(R (R Z7554 u82 82) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3204⟩,⟨⟨Z476,Z4534,Z476,Z476⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7169 u125 125),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2304,(R (R Z7677 u85 85) u125 125),Z2304,Z2304⟩,Z3445⟩,⟨⟨(R Z692 u6 6),(R Z6223 u122 122),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7306 u125 125),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R Z7795 u122 122) u125 125),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩,Z3670⟩,⟨⟨Z1008,(R (R Z6803 u82 82) u122 122),Z1008,Z1008⟩,⟨(R Z1948 u6 6),(R Z7426 u85 85),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z2870,Z3986⟩⟩,⟨⟨⟨(R u70 Z285 70),Z4338,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1375,(R Z7087 u82 82),Z1375,Z1375⟩,⟨(R u105 Z2169 105),(R Z7583 u89 89),(R u105 Z2169 105),(R u105 Z2169 105)⟩,Z3262⟩,⟨⟨Z531,Z4610,Z531,Z531⟩,⟨(R u96 Z1556 96),(R (R Z7203 u82 82) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R (R Z7696 u89 89) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3495⟩,⟨⟨Z747,Z6732,Z747,Z747⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7331 u125 125),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2675 u115 115),(R (R Z7850 u122 122) u125 125),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3760⟩,⟨⟨Z1095,(R Z6823 u85 85),Z1095,Z1095⟩,⟨Z1971,(R Z7450 u122 122),Z1971,Z1971⟩,(R u57 (R u49 Z2911 49) 57),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R Z6829 u89 89),Z1148,Z1148⟩,⟨Z1996,(R Z7460 u125 125),Z1996,Z1996⟩,Z2958⟩,⟨⟨(R u70 Z291 70),Z4362,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1395,Z7097,Z1395,Z1395⟩,⟨Z2189,Z7591,Z2189,Z2189⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z544,Z4634,Z544,Z544⟩,⟨(R u96 Z1561 96),(R Z7209 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R (R Z7702 u89 89) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩,⟨⟨Z763,Z6738,Z763,Z763⟩,⟨Z1821,(R Z7339 u85 85),Z1821,Z1821⟩,(R u113 Z2713 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1200 u85 85),Z6854,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2022,(R Z7497 u82 82),Z2022,Z2022⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z323,Z4426,Z323,Z323⟩,⟨(R u32 Z1426 32),(R (R Z7117 u85 85) u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,Z7628,Z2232,Z2232⟩,Z3337⟩,⟨⟨Z599,Z4718,Z599,Z599⟩,⟨(R u96 Z1602 96),(R Z7240 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z7725 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3566⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6764,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,Z7364,Z1856,Z1856⟩,Z2783,Z3854⟩⟩,⟨⟨⟨Z163,Z4214,Z163,Z163⟩,⟨(R u96 Z1242 96),(R (R Z6882 u122 122) u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R (R Z7518 u82 82) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z382 70),Z4490,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1471,Z7146,Z1471,Z1471⟩,⟨(R u112 Z2273 112),(R (R Z7651 u85 85) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3418⟩,⟨⟨(R Z644 u9 9),Z5330,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1645 96),Z7288,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),(R Z7763 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3644⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6784,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7400 u82 82) u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R Z2836 u115 115),Z3879⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4290,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1327,Z7069,Z1327,Z1327⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R (R Z7565 u82 82) u122 122) u125 125),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,Z3222⟩,⟨⟨Z498,Z4554,Z498,Z498⟩,⟨(R u32 Z1520 32),Z7175,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2328 105),(R Z7683 u85 85),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3455⟩,⟨⟨(R u70 Z702 70),(R Z6347 u125 125),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1762 u97 97),(R Z7316 u82 82),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2645,(R Z7812 u122 122),Z2645,Z2645⟩,Z3684⟩,⟨⟨Z1034,Z6809,Z1034,Z1034⟩,⟨Z1956,(R Z7432 u85 85),Z1956,Z1956⟩,Z2885,Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4090,Z35,Z35⟩,⟨Z1161,(R Z6834 u89 89),Z1161,Z1161⟩,⟨Z2006,Z7477,Z2006,Z2006⟩,Z2999⟩,⟨⟨(R u70 Z296 70),Z4378,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1406,Z7103,Z1406,Z1406⟩,⟨(R u105 Z2217 105),Z7601,(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3317⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4658,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R Z7216 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R Z7707 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3512⟩,⟨⟨Z767,Z6743,Z767,Z767⟩,⟨Z1828,(R Z7343 u89 89),Z1828,Z1828⟩,Z2748,Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1210 32),(R Z6862 u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2026,(R (R (R Z7501 u82 82) u85 85) u89 89),Z2026,Z2026⟩,Z3078⟩,⟨⟨Z336,Z4442,Z336,Z336⟩,⟨(R u96 Z1440 96),(R Z7122 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R Z7632 u125 125),Z2242,Z2242⟩,Z3357⟩,⟨⟨Z613,Z4924,Z613,Z613⟩,⟨(R u96 Z1606 96),(R (R Z7245 u89 89) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R (R Z7729 u89 89) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3615⟩,⟨⟨Z894,(R Z6768 u89 89),Z894,Z894⟩,⟨Z1863,Z7375,Z1863,Z1863⟩,Z2796,Z3861⟩⟩,⟨⟨⟨Z184,Z4234,Z184,Z184⟩,⟨Z1255,(R Z7050 u122 122),Z1255,Z1255⟩,⟨(R u112 Z2064 112),(R Z7525 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u70 Z392 70),Z4506,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1477,(R Z7160 u122 122),Z1477,Z1477⟩,⟨(R u112 Z2280 112),(R Z7663 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3430⟩,⟨⟨Z659,Z5800,Z659,Z659⟩,⟨(R u96 Z1658 96),Z7294,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),Z7770,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3651⟩,⟨⟨Z990,(R (R Z6794 u82 82) u85 85),Z990,Z990⟩,⟨(R Z1920 u97 97),Z7413,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2861,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4306,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z7074,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨Z2151,(R Z7570 u85 85),Z2151,Z2151⟩,Z3254⟩,⟨⟨(R Z507 u73 73),Z4574,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1531 32),(R Z7187 u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2345 u125 125),(R Z7688 u89 89),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3463⟩,⟨⟨(R u70 Z714 70),(R (R Z6524 u89 89) u122 122),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1774,(R Z7321 u89 89),Z1774,Z1774⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7834 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3719⟩,⟨⟨(R Z1038 u82 82),(R Z6815 u122 122),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u70 Z1960 70),(R Z7436 u89 89),(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2891,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4106,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,(R (R Z6838 u89 89) u125 125),Z1184,Z1184⟩,⟨Z2013,(R Z7483 u122 122),Z2013,Z2013⟩,Z3018⟩,⟨⟨Z300,Z4394,Z300,Z300⟩,⟨(R Z1412 u89 89),(R (R Z7107 u85 85) u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2224,Z7618,Z2224,Z2224⟩,Z3323⟩,⟨⟨Z565,Z4682,Z565,Z565⟩,⟨(R u32 Z1578 32),(R Z7226 u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2399,(R (R Z7711 u89 89) u125 125),Z2399,Z2399⟩,Z3521⟩,⟨⟨Z773,(R Z6750 u82 82),Z773,Z773⟩,⟨Z1843,(R (R Z7350 u89 89) u122 122),Z1843,Z1843⟩,(R (R Z2756 u50 50) u53 53),Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4174,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1219 32),Z6872,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),(R (R (R Z7509 u82 82) u85 85) u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3098⟩,⟨⟨(R Z349 u67 67),Z4458,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1450 96),(R Z7126 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R (R Z7637 u85 85) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3392⟩,⟨⟨Z618,Z4985,Z618,Z618⟩,⟨(R u32 Z1629 32),(R Z7254 u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R Z7745 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩,⟨⟨Z936,Z6773,Z936,Z936⟩,⟨Z1867,(R Z7389 u122 122),Z1867,Z1867⟩,(R Z2812 u51 51),Z3866⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4258,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z7056 u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2071 112),(R Z7537 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3181⟩,⟨⟨Z471,Z4522,Z471,Z471⟩,⟨Z1484,(R Z7166 u125 125),Z1484,Z1484⟩,⟨(R u112 Z2287 112),(R Z7673 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3436⟩,⟨⟨(R Z669 u73 73),(R Z6125 u89 89),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1727,Z7298,Z1727,Z1727⟩,⟨(R u113 Z2507 113),Z7785,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3663⟩,⟨⟨Z996,(R Z6798 u82 82),Z996,Z996⟩,⟨Z1925,(R (R Z7423 u85 85) u89 89),Z1925,Z1925⟩,Z2866,Z3974⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4322,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,(R Z7082 u82 82),Z1371,Z1371⟩,⟨(R u105 Z2164 105),(R Z7579 u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R Z3259 u125 125)⟩,⟨⟨Z518,Z4594,Z518,Z518⟩,⟨(R u96 Z1547 96),(R Z7199 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R Z7693 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨Z735,Z6695,Z735,Z735⟩,⟨(R (R Z1789 u33 33) u51 51),Z7326,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2672,(R Z7842 u125 125),Z2672,Z2672⟩,Z3756⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6819 u85 85),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u70 Z1968 70),(R (R Z7441 u89 89) u122 122),(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u57 (R u49 Z2902 49) 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4126,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u85 85),(R Z6847 u125 125),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2018,(R (R Z7487 u122 122) u125 125),Z2018,Z2018⟩,Z3044⟩,⟨⟨Z314,Z4410,Z314,Z314⟩,⟨(R u32 Z1419 32),(R Z7112 u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2228 105),(R Z7622 u125 125),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3327⟩,⟨⟨Z590,Z4698,Z590,Z590⟩,⟨(R u32 Z1582 32),(R Z7236 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R Z7721 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3543⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6755,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1848,Z7354,Z1848,Z1848⟩,Z2775,Z3829⟩⟩,⟨⟨⟨Z158,Z4198,Z158,Z158⟩,⟨(R u96 Z1235 96),(R Z6877 u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3104 u122 122)⟩,⟨⟨(R Z377 u6 6),Z4474,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1457 96),(R Z7136 u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R (R Z7641 u85 85) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3397⟩,⟨⟨Z632,Z5163,Z632,Z632⟩,⟨(R u32 Z1640 32),(R Z7269 u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2436 112),Z7757,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3635⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6778 u125 125),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1873,(R Z7395 u122 122),Z1873,Z1873⟩,Z2823,Z3875⟩⟩,⟨⟨⟨Z194,Z4274,Z194,Z194⟩,⟨Z1315,Z7060,Z1315,Z1315⟩,⟨Z2079,(R Z7555 u82 82),Z2079,Z2079⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z478,Z4538,Z478,Z478⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z7170 u122 122),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2310,(R Z7678 u85 85),Z2310,Z2310⟩,Z3446⟩,⟨⟨(R Z693 u6 6),(R Z6247 u85 85),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1749,(R Z7307 u82 82),Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z7796 u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩,⟨⟨Z1011,(R Z6804 u82 82),Z1011,Z1011⟩,⟨(R Z1950 u6 6),(R Z7428 u85 85),(R Z1950 u6 6),(R Z1950 u6 6)⟩,Z2872,Z3990⟩⟩,⟨⟨⟨(R u70 Z286 70),Z4342,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1376,(R Z7089 u82 82),Z1376,Z1376⟩,⟨(R u105 Z2171 105),(R Z7584 u89 89),(R u105 Z2171 105),(R u105 Z2171 105)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z533 u9 9),Z4614,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z7204 u82 82) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R Z7697 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3496⟩,⟨⟨Z748,(R Z6734 u82 82),Z748,Z748⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7332 u85 85) u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z2676 u115 115),(R Z7851 u125 125),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3761⟩,⟨⟨Z1102,(R Z6825 u85 85),Z1102,Z1102⟩,⟨Z1977,(R Z7452 u125 125),Z1977,Z1977⟩,(R u57 Z2947 57),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R Z6830 u89 89),Z1154,Z1154⟩,⟨Z2001,(R Z7465 u122 122),Z2001,Z2001⟩,Z2959⟩,⟨⟨(R u70 Z292 70),Z4366,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1396,Z7098,Z1396,Z1396⟩,⟨Z2209,Z7593,Z2209,Z2209⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z545,Z4642,Z545,Z545⟩,⟨Z1570,(R Z7210 u82 82),Z1570,Z1570⟩,⟨(R u112 Z2377 112),(R Z7703 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3505⟩,⟨⟨Z764,Z6739,Z764,Z764⟩,⟨Z1822,(R (R Z7340 u85 85) u122 122),Z1822,Z1822⟩,(R u113 Z2719 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4146,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,Z6857,Z1201,Z1201⟩,⟨Z2023,(R (R Z7498 u82 82) u122 122),Z2023,Z2023⟩,Z3052⟩,⟨⟨Z326,Z4430,Z326,Z326⟩,⟨(R u32 Z1430 32),(R Z7118 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,(R Z7629 u125 125),Z2233,Z2233⟩,Z3339⟩,⟨⟨Z600,Z4722,Z600,Z600⟩,⟨(R u96 Z1603 96),(R Z7242 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R (R Z7726 u89 89) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3572⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6765 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z7368,Z1857,Z1857⟩,Z2785,Z3858⟩⟩,⟨⟨⟨Z164,Z4218,Z164,Z164⟩,⟨(R u96 Z1244 96),(R Z7039 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R (R (R Z7519 u82 82) u89 89) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z383 70),Z4494,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1472,Z7148,Z1472,Z1472⟩,⟨(R u112 Z2274 112),(R Z7656 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3422⟩,⟨⟨Z647,Z5376,Z647,Z647⟩,⟨(R u96 Z1648 96),(R Z7290 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R Z7765 u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3645⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6787,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1899,(R (R Z7408 u82 82) u122 122),Z1899,Z1899⟩,(R Z2839 u115 115),Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4294,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1333,(R Z7070 u85 85),Z1333,Z1333⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R Z7566 u82 82) u125 125),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,Z3234⟩,⟨⟨Z500,Z4558,Z500,Z500⟩,⟨(R u32 Z1521 32),(R Z7177 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2332 105),(R (R Z7684 u85 85) u125 125),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3456⟩,⟨⟨Z703,(R (R Z6491 u85 85) u125 125),Z703,Z703⟩,⟨(R Z1763 u97 97),(R (R Z7317 u82 82) u122 122),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2646,Z7813,Z2646,Z2646⟩,Z3688⟩,⟨⟨Z1035,Z6810,Z1035,Z1035⟩,⟨(R u70 Z1957 70),(R (R Z7433 u85 85) u125 125),(R u70 Z1957 70),(R u70 Z1957 70)⟩,Z2887,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1164,(R Z6835 u89 89),Z1164,Z1164⟩,⟨Z2007,(R Z7478 u125 125),Z2007,Z2007⟩,Z3005⟩,⟨⟨(R u70 Z297 70),Z4382,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R Z1407 u89 89),(R Z7104 u122 122),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2218 105),Z7603,(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3319⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4662,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z7221,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R Z7708 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3515⟩,⟨⟨Z768,Z6744,Z768,Z768⟩,⟨Z1832,(R Z7344 u89 89),Z1832,Z1832⟩,Z2749,Z3821⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4162,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1212 32),Z6869,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,(R (R Z7504 u82 82) u85 85),Z2028,Z2028⟩,Z3086⟩,⟨⟨Z346,Z4446,Z346,Z346⟩,⟨(R u96 Z1444 96),(R Z7123 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R (R Z7633 u85 85) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3384⟩,⟨⟨Z614,Z4937,Z614,Z614⟩,⟨(R u96 Z1607 96),(R Z7246 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R (R Z7730 u89 89) u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6769,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1864,(R Z7376 u125 125),Z1864,Z1864⟩,Z2797,Z3862⟩⟩,⟨⟨⟨Z185,Z4238,Z185,Z185⟩,⟨(R u57 Z1258 57),(R Z7052 u125 125),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2065 112),(R (R Z7528 u82 82) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3121⟩,⟨⟨Z398,Z4510,Z398,Z398⟩,⟨Z1480,(R Z7162 u125 125),Z1480,Z1480⟩,⟨(R u112 Z2281 112),(R (R Z7664 u85 85) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3432⟩,⟨⟨Z660,(R Z5973 u82 82),Z660,Z660⟩,⟨Z1712,(R Z7295 u85 85),Z1712,Z1712⟩,⟨(R u112 Z2478 112),Z7774,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3654⟩,⟨⟨Z991,(R (R Z6795 u82 82) u89 89),Z991,Z991⟩,⟨(R Z1922 u97 97),Z7419,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2862,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4310,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z7078,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨Z2154,(R Z7572 u85 85),Z2154,Z2154⟩,Z3255⟩,⟨⟨(R Z509 u73 73),Z4578,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1532 32),(R Z7188 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,(R Z7689 u89 89),Z2348,Z2348⟩,Z3464⟩,⟨⟨(R u70 Z715 70),(R (R Z6529 u89 89) u125 125),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1783,Z7322,Z1783,Z1783⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7837 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3721⟩,⟨⟨(R Z1039 u82 82),Z6816,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1962,(R Z7438 u89 89),Z1962,Z1962⟩,Z2892,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4110,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,Z6842,Z1191,Z1191⟩,⟨Z2015,Z7484,Z2015,Z2015⟩,Z3031⟩,⟨⟨Z308,Z4398,Z308,Z308⟩,⟨Z1413,(R Z7108 u85 85),Z1413,Z1413⟩,⟨Z2225,Z7619,Z2225,Z2225⟩,Z3324⟩,⟨⟨Z567,Z4686,Z567,Z567⟩,⟨(R u32 Z1579 32),(R (R Z7227 u85 85) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,(R Z7718 u89 89),Z2401,Z2401⟩,Z3524⟩,⟨⟨Z774,Z6751,Z774,Z774⟩,⟨Z1844,(R Z7351 u89 89),Z1844,Z1844⟩,(R (R Z2757 u50 50) u53 53),Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4178,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1221 32),(R Z6873 u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),(R (R Z7510 u82 82) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3099 u122 122)⟩,⟨⟨(R Z352 u67 67),Z4462,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),(R (R Z7127 u89 89) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R (R Z7638 u85 85) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3393⟩,⟨⟨Z621,Z4996,Z621,Z621⟩,⟨(R u32 Z1633 32),(R Z7256 u125 125),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2433 112),(R Z7747 u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3620⟩,⟨⟨Z941,Z6775,Z941,Z941⟩,⟨Z1868,(R Z7391 u125 125),Z1868,Z1868⟩,(R (R Z2813 u51 51) u53 53),Z3868⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4262,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1312,(R Z7057 u89 89),Z1312,Z1312⟩,⟨(R u112 Z2073 112),(R (R Z7543 u82 82) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3182⟩,⟨⟨Z472,Z4526,Z472,Z472⟩,⟨Z1485,(R Z7167 u122 122),Z1485,Z1485⟩,⟨Z2295,(R Z7674 u85 85),Z2295,Z2295⟩,Z3437⟩,⟨⟨(R Z670 u73 73),(R Z6127 u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),Z7299,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2510 113),(R Z7788 u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3665⟩,⟨⟨Z999,(R Z6800 u82 82),Z999,Z999⟩,⟨Z1929,(R Z7424 u85 85),Z1929,Z1929⟩,Z2867,Z3978⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4326,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1372,(R (R Z7083 u82 82) u85 85),Z1372,Z1372⟩,⟨(R u105 Z2166 105),(R Z7580 u89 89),(R u105 Z2166 105),(R u105 Z2166 105)⟩,(R Z3260 u125 125)⟩,⟨⟨Z519,Z4602,Z519,Z519⟩,⟨(R u96 Z1548 96),(R Z7201 u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),(R (R Z7694 u89 89) u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨Z745,(R (R Z6706 u122 122) u125 125),Z745,Z745⟩,⟨(R (R Z1791 u33 33) u51 51),Z7328,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2673,(R Z7843 u122 122),Z2673,Z2673⟩,Z3758⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6820 u85 85),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u70 Z1969 70),(R Z7442 u89 89),(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u57 (R u49 Z2904 49) 57),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u85 85),Z6850,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2019,(R Z7488 u125 125),Z2019,Z2019⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z315,Z4414,Z315,Z315⟩,⟨(R u32 Z1420 32),(R Z7114 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2229 105),Z7623,(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3328⟩,⟨⟨Z591,Z4702,Z591,Z591⟩,⟨(R u96 Z1599 96),(R (R Z7237 u85 85) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z7722 u89 89) u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3555⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6758,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1850,Z7356,Z1850,Z1850⟩,Z2776,Z3830⟩⟩,⟨⟨⟨Z159,Z4202,Z159,Z159⟩,⟨(R u96 Z1236 96),(R Z6878 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z3106 57)⟩,⟨⟨Z378,Z4478,Z378,Z378⟩,⟨(R u96 Z1458 96),Z7139,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z7642 u85 85) u89 89) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3399⟩,⟨⟨Z634,Z5176,Z634,Z634⟩,⟨(R u32 Z1642 32),(R Z7271 u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R Z7758 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3639⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6780,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1875,(R (R Z7396 u122 122) u125 125),Z1875,Z1875⟩,Z2833,Z3876⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4278,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1316,Z7064,Z1316,Z1316⟩,⟨(R u105 Z2110 105),(R (R Z7556 u82 82) u125 125),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z480 u9 9),Z4542,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R Z7171 u122 122) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2315,(R (R Z7679 u85 85) u122 122),Z2315,Z2315⟩,Z3447⟩,⟨⟨Z694,Z6255,Z694,Z694⟩,⟨Z1755,(R (R Z7309 u82 82) u89 89),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7804,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3677⟩,⟨⟨Z1014,(R (R Z6805 u82 82) u125 125),Z1014,Z1014⟩,⟨Z1951,(R Z7429 u85 85),Z1951,Z1951⟩,Z2873,Z3994⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4346,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1377,(R Z7091 u82 82),Z1377,Z1377⟩,⟨Z2177,(R (R Z7585 u89 89) u122 122),Z2177,Z2177⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z534 u9 9),Z4618,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1558 96),(R Z7205 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z7699 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3498⟩,⟨⟨Z749,Z6735,Z749,Z749⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7333 u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2677 u115 115),(R (R Z7852 u122 122) u125 125),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3762⟩,⟨⟨(R u70 Z1137 70),(R (R Z6826 u85 85) u122 122),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1989,Z7455,Z1989,Z1989⟩,(R u57 Z2950 57),Z4062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32106 ok32106)
