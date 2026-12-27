import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s14700 : Store4 := (node (node (node (node (node (lf 2113540) (lf 12684992669) (lf 136904768684216) (lf 8560199055398266290190)) (node (lf 1252047977422454807) (lf 1663051) (lf 3342661) (lf 7231889378995314442276)) (node (lf 22542605918217) (lf 990910679573102740) (lf 7453160220494521352200) (lf 22542605918217)) (node (lf 8781505959783715651750) (lf 15638241445) (lf 1343524) (lf 8781505959783715651750))) (node (node (lf 40134926016521) (lf 1548465) (lf 140203706269886) (lf 93468420816916)) (node (lf 972878684850651272) (lf 130306155323589) (lf 3211625) (lf 8707745999584586399782)) (node (lf 128104984289417) (lf 14564368537) (lf 107761266884616) (lf 128104984289417)) (node (lf 1491124) (lf 16040960235) (lf 111063962566726) (lf 1491124))) (node (node (lf 909820593553129611) (lf 179225630408775) (lf 3293455) (lf 8560036930209727168534)) (node (lf 120958896808090) (lf 131405532717199) (lf 6420241642551826022428) (lf 108863060230186)) (node (lf 1053944578930204810) (lf 14698504347) (lf 108861181181966) (lf 1053944578930204810)) (node (lf 12819292327) (lf 139104127393965) (lf 7453151216593801478158) (lf 12819292327))) (node (node (lf 114910844559497) (lf 119310502125765) (lf 3227943) (lf 8781559988681230073878)) (node (lf 1026915284316102788) (lf 14027432081) (lf 93467615510536) (lf 8781713136357328388164)) (node (lf 61026049810471) (lf 14967038159) (lf 111060741341206) (lf 61026049810471)) (node (lf 12685107355) (lf 62129856946281) (lf 7231889366900686536718) (lf 12685107355)))) (node (node (node (lf 1409359877) (lf 12819325103) (lf 15772377275) (lf 8781695092272004923406)) (node (lf 118209782210711) (lf 120410416455883) (lf 3260743) (lf 8781532974780047196196)) (node (lf 97318121824421) (lf 14564384919) (lf 84671522357256) (lf 97318121824421)) (node (lf 7583703057) (lf 1062977070777794724) (lf 1359910) (lf 7583703057))) (node (node (lf 110510650499205) (lf 1459212463857270853) (lf 3227907) (lf 8707754996888236507156)) (node (lf 1270046982769180699) (lf 61028197556295) (lf 3342703) (lf 111061815083046)) (node (lf 8560118005452542083208) (lf 52232909840411) (lf 8781541966586139164680) (lf 8560118005452542083208)) (node (lf 12416622757) (lf 16040943819) (lf 1622086) (lf 12416622757))) (node (node (lf 87420906365067) (lf 117661570236615) (lf 3326231) (lf 7453250300183650320406)) (node (lf 855771350710796430) (lf 131406606491791) (lf 9150512888952648220702) (lf 111062083518506)) (node (lf 33538124898341) (lf 14832853197) (lf 90169885884436) (lf 33538124898341)) (node (lf 3825655833) (lf 1957999) (lf 8559964868217642598414) (lf 3825655833))) (node (node (lf 1220629) (lf 114912455614601) (lf 3162411) (lf 8781713111068560949270)) (node (lf 1324087980348211239) (lf 14698602709) (lf 127552476479496) (lf 111063962566726)) (node (lf 131403519221931) (lf 1585318752055656528) (lf 93468823470106) (lf 131403519221931)) (node (lf 1564859) (lf 132506789224625) (lf 8707628892800135020558) (lf 1564859)))) (node (node (node (lf 4630683653) (lf 12819292319) (lf 138554170359994) (lf 130851414065166)) (node (lf 117659959279767) (lf 1053962173263995018) (lf 3195211) (lf 111061680865316)) (node (lf 97318121824393) (lf 999917878962077846) (lf 7305676339897124077576) (lf 97318121824393)) (node (lf 16174686383) (lf 1621361843598065704) (lf 130853293113386) (lf 16174686383))) (node (node (lf 900812294652502148) (lf 125907840344261) (lf 3318163) (lf 130851816718356)) (node (lf 837756402579759242) (lf 114912858300615) (lf 3449251) (lf 130853024677926)) (node (lf 163830319906859) (lf 14832853195) (lf 8781559980984648679432) (lf 163830319906859)) (node (lf 12148056213) (lf 15772246187) (lf 129757942218856) (lf 12148056213))) (node (node (lf 927828394321764490) (lf 1646665) (lf 3391773) (lf 93468555034646)) (node (lf 999903581552427150) (lf 8781650092016033906830) (lf 9297933724652820332584) (lf 7453376426261984362564)) (node (lf 130304007577765) (lf 16980353237) (lf 111060607123476) (lf 130304007577765)) (node (lf 16711622839) (lf 132507191861423) (lf 7453223274187839537166) (lf 16711622839))) (node (node (lf 99516339626117) (lf 114912455598217) (lf 3326251) (lf 7305676349792728727578)) (node (lf 161631833538599) (lf 1744981) (lf 7231763262812585050120) (lf 127556905664586)) (node (lf 96218744414351) (lf 1810649) (lf 1261594) (lf 96218744414351)) (node (lf 8389107741) (lf 991319) (lf 7453367389375915655182) (lf 8389107741)))) (node (node (node (lf 13221568645) (lf 1564861) (lf 139104060407996) (lf 90169885884436)) (node (lf 84122774184073) (lf 59928551710789) (lf 3424597) (lf 8560054953404329705510)) (node (lf 128104447402121) (lf 16711885015) (lf 8781415865796572561416) (lf 128104447402121)) (node (lf 11879653521) (lf 1117024664621449384) (lf 127556503011396) (lf 11879653521))) (node (node (lf 13624270987) (lf 1026932878649892996) (lf 3211529) (lf 8707601875600417259542)) (node (lf 51129237069845) (lf 131405666967695) (lf 3441021) (lf 7453376411968333201450)) (node (lf 102816082649227) (lf 14967070923) (lf 82472901722126) (lf 102816082649227)) (node (lf 4228309015) (lf 139104396091621) (lf 1949806) (lf 4228309015))) (node (node (lf 1187857) (lf 57729259986953) (lf 3309861) (lf 107762206408726)) (node (lf 1315079681179164676) (lf 16174948559) (lf 9150512897748741242926) (lf 8560199085085080240196)) (node (lf 1062952877763674276) (lf 14967070935) (lf 84672461881366) (lf 1062952877763674276)) (node (lf 12416524441) (lf 1080995317913600174) (lf 7305658328797149446158) (lf 12416524441))) (node (node (lf 954862087519273109) (lf 128107132035209) (lf 3178821) (lf 7231871364596804927524)) (node (lf 12215189671) (lf 14564368533) (lf 8781289765007005958152) (lf 12215189671)) (node (lf 105015105872015) (lf 1925349) (lf 111061680865316) (lf 105015105872015)) (node (lf 16980091067) (lf 1040439) (lf 107761669537806) (lf 16980091067))))) (node (node (node (node (lf 1138821) (lf 16980091037) (lf 17114833115) (lf 8707773007988211138574)) (node (lf 1252047979033067543) (lf 181424653697099) (lf 3162439) (lf 7305676355290286866468)) (node (lf 57727112241189) (lf 1761367) (lf 8559964864919107715080) (lf 57727112241189)) (node (lf 8781442908838841073806) (lf 15906676933) (lf 107763280150566) (lf 8781442908838841073806))) (node (node (lf 9740205152083120300036) (lf 1515697) (lf 3162371) (lf 7305793440084505690132)) (node (lf 1269787) (lf 1062970472298815690) (lf 3244399) (lf 8781532975879558823974)) (node (lf 6789194545579406164104) (lf 16711885001) (lf 7453376393276635529224) (lf 6789194545579406164104)) (node (lf 1523892) (lf 1941739) (lf 127556637229126) (lf 1523892))) (node (node (lf 43433863553039) (lf 179226167279687) (lf 3277077) (lf 91269531746326)) (node (lf 120958896808084) (lf 131406606491847) (lf 6420241643651337650206) (lf 8560199070791429079082)) (node (lf 1053944579064422538) (lf 6241869853) (lf 111060204470286) (lf 1053944579064422538)) (node (lf 12819292311) (lf 8855504637150434525356) (lf 81373390077966) (lf 12819292311))) (node (node (lf 114358941237384) (lf 128106595147973) (lf 3260711) (lf 111060741341206)) (node (lf 1026919682362613892) (lf 16174948553) (lf 107761266884616) (lf 8560199086184591867974)) (node (lf 61026049810447) (lf 17114587351) (lf 130851950936086) (lf 61026049810447)) (node (lf 1548475) (lf 13577312604388730732592) (lf 7305676343195658960910) (lf 1548475)))) (node (node (node (lf 2483101701) (lf 12819325087) (lf 139654890078426) (lf 127552879132686)) (node (lf 100066162573463) (lf 1053962173398221003) (lf 3293511) (lf 107763145932836)) (node (lf 101716168335525) (lf 14967038151) (lf 7453232278088559411208) (lf 101716168335525)) (node (lf 11879702701) (lf 1908841) (lf 107763548586026) (lf 11879702701))) (node (node (lf 756688309946753156) (lf 1459208065542299652) (lf 3252619) (lf 8781541973183208931348)) (node (lf 1270064576834289691) (lf 43435743043599) (lf 3457393) (lf 8707908129171172032550)) (node (lf 8560118009301034107016) (lf 14832853195) (lf 108860778528776) (lf 8560118009301034107016)) (node (lf 12416622741) (lf 16040943787) (lf 127556905664586) (lf 12416622741))) (node (node (lf 96216999387275) (lf 13826064583) (lf 3408153) (lf 8560054944608236683286)) (node (lf 999886538786652302) (lf 8781650092566125297862) (lf 9371873817837565493278) (lf 8781695107665167712298)) (node (lf 59926403964965) (lf 16980353243) (lf 93468420816916) (lf 59926403964965)) (node (lf 12416639157) (lf 1648379043718479918) (lf 8707538820807587446798) (lf 12416639157))) (node (node (lf 10182981059645284720644) (lf 128107668906183) (lf 3195179) (lf 129752439291926)) (node (lf 1324087980348211239) (lf 1753300) (lf 130851011411976) (lf 8781713137456840015942)) (node (lf 97318524477583) (lf 1827037) (lf 107762474844186) (lf 97318524477583)) (node (lf 12550758555) (lf 1085498367919390896) (lf 8781415869095107444750) (lf 12550758555)))) (node (node (node (lf 4630814725) (lf 17114325175) (lf 139653681987770) (lf 6272568606372032331796)) (node (lf 1253401) (lf 1053962173398212746) (lf 3244363) (lf 7231889380094826070054)) (node (lf 128104984289447) (lf 8120901717) (lf 7453250292487068925960) (lf 128104984289447)) (node (lf 11879686313) (lf 132506789388489) (lf 1392682) (lf 11879686313))) (node (node (lf 900812294652559497) (lf 125908377247941) (lf 3326211) (lf 6272631657866327261206)) (node (lf 981886983952629915) (lf 131405666967755) (lf 3187075) (lf 7305793452179133595690)) (node (lf 163831125213227) (lf 14967070923) (lf 111059801817096) (lf 163831125213227)) (node (lf 846777897163456660) (lf 1941613) (lf 130857453863016) (lf 846777897163456660))) (node (node (lf 927837190414786698) (lf 48933166964805) (lf 3178789) (lf 7453367393773962166294)) (node (lf 1351717) (lf 7583965201) (lf 7600842277067709333544) (lf 8707755023276515573828)) (node (lf 130304812884133) (lf 14832803997) (lf 127553281785876) (lf 130304812884133)) (node (lf 12416622761) (lf 140203773255855) (lf 8707601871202370748430) (lf 12416622761))) (node (node (lf 117110136348821) (lf 128107668906181) (lf 3350935) (lf 8781415875692177211418)) (node (lf 100617059377319) (lf 48933972254741) (lf 7453124191697502322696) (lf 8781713139655863271498)) (node (lf 131403384971431) (lf 1810641) (lf 93469494558756) (lf 131403384971431)) (node (lf 12685107381) (lf 991287) (lf 8560172033800502018062) (lf 12685107381)))) (node (node (node (lf 11074183301) (lf 1564857) (lf 17114718431) (lf 7453232284685629177876)) (node (lf 828746454143238280) (lf 114912724082885) (lf 3318163) (lf 8707628905994274553894)) (node (lf 97318121808009) (lf 14564384921) (lf 7305793433487435923464) (lf 97318121808009)) (node (lf 16174686377) (lf 1080992018976014504) (lf 129755526299716) (lf 16174686377))) (node (node (lf 11476885643) (lf 1026937276696404100) (lf 3293449) (lf 8781388851895389683734)) (node (lf 1279072875734867988) (lf 131405532717255) (lf 7600842263873569800208) (lf 8560181056392919564330)) (node (lf 837765199746654346) (lf 1794251) (lf 84671925010446) (lf 837765199746654346)) (node (lf 3691307031) (lf 132507057627309) (lf 6051198666989325418510) (lf 3691307031))) (node (node (lf 97316511015049) (lf 57730333745221) (lf 3326245) (lf 108861718052886)) (node (lf 1315079681447600132) (lf 14027448465) (lf 78074452492296) (lf 8707773037675025088580)) (node (lf 1062952877965025444) (lf 14967070927) (lf 93468555034646) (lf 1062952877965025444)) (node (lf 16711622825) (lf 1144046262788145326) (lf 7453232281387094294542) (lf 16711622825))) (node (node (lf 954862087250813060) (lf 8560262142083443769540) (lf 3195205) (lf 7453232293481722200100)) (node (lf 12215238823) (lf 14832804037) (lf 78074452492296) (lf 12215238823)) (node (lf 131403384938639) (lf 1917156) (lf 127554355527716) (lf 131403384938639)) (node (lf 12685058221) (lf 712759) (lf 7453376396575170412558) (lf 12685058221))))) (node (node (node (node (lf 1130628) (lf 4228309023) (lf 16980336827) (lf 8781559984283183562766)) (node (lf 1252047979033116695) (lf 181425459003467) (lf 3211591) (lf 7453250307880231714852)) (node (lf 57727112241161) (lf 5839052823) (lf 8707538817509052563464) (lf 57727112241161)) (node (lf 8781505959783715618958) (lf 15906676901) (lf 129753513033766) (lf 8781505959783715618958))) (node (node (lf 9740205152083657170948) (lf 104466222612656) (lf 3195139) (lf 7453367392674450538516)) (node (lf 50029859676187) (lf 1062970472298815684) (lf 3285391) (lf 107763280150566)) (node (lf 8560118009301034123428) (lf 14564270233) (lf 8560181037701221892104) (lf 8560118009301034123428)) (node (lf 1523894) (lf 15906726059) (lf 129755660517446) (lf 1523894))) (node (node (lf 1216014783430656015) (lf 179226167328839) (lf 3211543) (lf 7231889371298733047830)) (node (lf 1302559) (lf 122609439662223) (lf 9150368773764572102686) (lf 8707773023381373927466)) (node (lf 1417261) (lf 8389369941) (lf 130851414065166) (lf 1417261)) (node (lf 12282290327) (lf 9298240007368015970476) (lf 6272568603073497448462) (lf 12282290327))) (node (node (lf 114361021636750) (lf 110514274869385) (lf 3309863) (lf 8781695096670051434518)) (node (lf 1026919682631049348) (lf 14027399313) (lf 108860778528776) (lf 8707773038774536716358)) (node (lf 61026049777679) (lf 14967038111) (lf 1228822) (lf 61026049777679)) (node (lf 12819325099) (lf 132507192107217) (lf 7453250295785603809294) (lf 12819325099)))) (node (node (node (lf 4630585349) (lf 17114325179) (lf 139654890078394) (lf 8781713106670514438158)) (node (lf 117658348617879) (lf 981897982156300426) (lf 3342663) (lf 108862657576996)) (node (lf 92919941079177) (lf 14967038103) (lf 91268592222216) (lf 92919941079177)) (node (lf 11879702697) (lf 66528037642313) (lf 108863060230186) (lf 11879702697))) (node (node (lf 900803498022609028) (lf 1459212463588810756) (lf 3260675) (lf 108861583835156)) (node (lf 87421711769739) (lf 61028197556239) (lf 3482023) (lf 8781695105466144456742)) (node (lf 1400875) (lf 1810651) (lf 8560199052099731406856) (lf 1400875)) (node (lf 12685058213) (lf 1925323) (lf 130855440597066) (lf 12685058213))) (node (node (lf 113809185431691) (lf 14362935495) (lf 3244315) (lf 8707628897198181531670)) (node (lf 999903581552459926) (lf 8191291231262545068174) (lf 7822194198753371848744) (lf 127554758180906)) (node (lf 97318390292645) (lf 14832853149) (lf 107762072190996) (lf 97318390292645)) (node (lf 12416639145) (lf 1648386740299874350) (lf 82472901722126) (lf 12416639145))) (node (node (lf 99516071190661) (lf 128106595147913) (lf 3244331) (lf 130851950936086)) (node (lf 161631296618535) (lf 1786068) (lf 1114120) (lf 130855172161606)) (node (lf 131403519221927) (lf 1827033) (lf 108861986488346) (lf 131403519221927)) (node (lf 1532075) (lf 1085498367650955440) (lf 93468018163726) (lf 1532075)))) (node (node (node (lf 10000343173) (lf 12819226783) (lf 208915598639164) (lf 82473304375316)) (node (lf 13745439023113) (lf 1679437) (lf 3293515) (lf 7305676356389798494246)) (node (lf 101716168335497) (lf 14564384981) (lf 8560054936911655288840) (lf 101716168335497)) (node (lf 11879686289) (lf 132506789388457) (lf 108864805060676) (lf 11879686289))) (node (node (lf 10403045515) (lf 1026937276964864197) (lf 3350935) (lf 7231862349700968775702)) (node (lf 981886983818403978) (lf 131405666967751) (lf 3219847) (lf 8560172049193664806954)) (node (lf 163831125229611) (lf 1827035) (lf 8781713103371979554824) (lf 163831125229611)) (node (lf 1499191) (lf 62129722466349) (lf 1900648) (lf 1499191))) (node (node (lf 927837191354318991) (lf 57729259987013) (lf 3195173) (lf 8707745990788493377558)) (node (lf 24741763391493) (lf 14027448525) (lf 8043564137036567134252) (lf 8781541999571487998020)) (node (lf 1062946280693907620) (lf 14832738461) (lf 130851816718356) (lf 1062946280693907620)) (node (lf 12416622745) (lf 1144046262788374734) (lf 90169483231246) (lf 12416622745))) (node (node (lf 810733705035423876) (lf 119310502109321) (lf 3473729) (lf 93468823470106)) (node (lf 100067236446375) (lf 1531274456747122708) (lf 8559928836122088685576) (lf 129755928952906)) (node (lf 131404458746027) (lf 1777873) (lf 107763145932836) (lf 131404458746027)) (node (lf 12685107373) (lf 8523817015) (lf 8707745986390446866446) (lf 12685107373)))) (node (node (node (lf 13221666949) (lf 1564849) (lf 17114718399) (lf 91269397528596)) (node (lf 972878684850667668) (lf 121509793849541) (lf 3539297) (lf 93469628776486)) (node (lf 128104984289445) (lf 14564368585) (lf 7453367386077380771848) (lf 128104984289445)) (node (lf 16174686353) (lf 1117020815994978472) (lf 130855037943876) (lf 16174686353))) (node (node (lf 13624369291) (lf 1026937276964839556) (lf 3211535) (lf 90170020102166)) (node (lf 121508719730837) (lf 113813078204559) (lf 6420178589958019465240) (lf 8707755008982864412714)) (node (lf 1053944579064430763) (lf 14698504347) (lf 90169483231246) (lf 1053944579064430763)) (node (lf 12416639143) (lf 139104127590605) (lf 6272559595874242691086) (lf 12416639143))) (node (node (lf 114908697059465) (lf 57729259970569) (lf 3162407) (lf 8560199059796312801302)) (node (lf 810742502202318980) (lf 14027432137) (lf 81372987424776) (lf 8781560013969997512772)) (node (lf 1433647) (lf 17114587355) (lf 107762206408726) (lf 1433647)) (node (lf 1531963) (lf 1144045712696787118) (lf 8560036925811680657422) (lf 1531963))) (node (node (lf 954862087519248516) (lf 7969930299079227113608) (lf 3227973) (lf 8707610890496253411364)) (node (lf 1384489) (lf 14832803989) (lf 5534689829625983565832) (lf 1384489)) (node (lf 131404458745999) (lf 15906709733) (lf 129753378816036) (lf 131404458745999)) (node (lf 12685058205) (lf 16712007896) (lf 8781541969884674048014) (lf 12685058205))))) (node (node (node (node (lf 1089541) (lf 12819325111) (lf 17114554555) (lf 111060204470286)) (node (lf 118209782161559) (lf 181425459019851) (lf 3227975) (lf 8781415881189735350308)) (node (lf 57727112224777) (lf 14564384967) (lf 82472499068936) (lf 57727112224777)) (node (lf 8781505959233624260750) (lf 15369543845) (lf 130853024677926) (lf 8781505959233624260750))) (node (node (lf 92918464454789) (lf 1613893) (lf 3219847) (lf 107762072190996)) (node (lf 50031738740763) (lf 1695823) (lf 3309935) (lf 8781559997477323096102)) (node (lf 8560081976655523119240) (lf 1794139) (lf 8707754990291166740488) (lf 8560081976655523119240)) (node (lf 1482805) (lf 1958123) (lf 130855172161606) (lf 1482805))) (node (node (lf 1216014783430770703) (lf 118211393167559) (lf 3277079) (lf 7305676347593705472022)) (node (lf 17044242358287) (lf 131405532684431) (lf 7896134291938117009438) (lf 8781559999676346351658)) (node (lf 26941055131685) (lf 14832853205) (lf 1163278) (lf 26941055131685)) (node (lf 855785096552431766) (lf 9298240007367613317292) (lf 7231799294908138962958) (lf 855785096552431766))) (node (node (lf 114361021636744) (lf 128107132035271) (lf 3326247) (lf 127553416003606)) (node (lf 1368103) (lf 16174948497) (lf 111059801817096) (lf 8781560015069509140550)) (node (lf 97318524510375) (lf 14966972575) (lf 90170288537626) (lf 97318524510375)) (node (lf 12819325083) (lf 132507192107185) (lf 8560054940210190172174) (lf 12819325083)))) (node (node (node (lf 2483200005) (lf 12819292335) (lf 139654889947322) (lf 129751902421006)) (node (lf 117659959230615) (lf 1053955576194228362) (lf 3162443) (lf 8781559996377811468324)) (node (lf 128104447402149) (lf 14430036119) (lf 7231889363602151653384) (lf 128104447402149)) (node (lf 11879702673) (lf 1621357445551554600) (lf 111062083518506) (lf 11879702673))) (node (node (lf 900812294115631236) (lf 1459212463857246212) (lf 3293443) (lf 111060607123476)) (node (lf 102814874558603) (lf 61028197523471) (lf 3252619) (lf 129753513033766)) (node (lf 1342104577880981547) (lf 14832853147) (lf 8707773004689676255240) (lf 1342104577880981547)) (node (lf 12685058197) (lf 1925291) (lf 1654858) (lf 12685058197))) (node (node (lf 783713206245908618) (lf 14362984647) (lf 3277083) (lf 8781415873493153955862)) (node (lf 999903581552459918) (lf 8781587041621250719886) (lf 9150359772062875484200) (lf 8781713122063677227050)) (node (lf 130303739125925) (lf 14832804045) (lf 108861583835156) (lf 130303739125925)) (node (lf 12416639129) (lf 132507192090799) (lf 7231862345302922264590) (lf 12416639129))) (node (node (lf 117110136316053) (lf 128107132035269) (lf 3309867) (lf 91269800181786)) (node (lf 161631833489447) (lf 1786070) (lf 6051171642093026263048) (lf 8781695125257353756746)) (node (lf 131403519221903) (lf 1827025) (lf 127553684439066) (lf 131403519221903)) (node (lf 1532059) (lf 1085497268139327664) (lf 7305793436785970806798) (lf 1532059)))) (node (node (node (lf 11074084997) (lf 1441185969646010416) (lf 16980484285) (lf 84672327663636)) (node (lf 10330573028832560971784) (lf 44535388921925) (lf 3342667) (lf 7453250308979743342630)) (node (lf 128105521160359) (lf 14564384969) (lf 8707628889501600137224) (lf 128105521160359)) (node (lf 16174686381) (lf 1117024664621449416) (lf 111063828348996) (lf 16174686381))) (node (node (lf 11476787339) (lf 954875284611965060) (lf 3547567) (lf 7453223278585886048278)) (node (lf 33537051025429) (lf 114912858267791) (lf 3416479) (lf 8781532978078582079530)) (node (lf 102816082665643) (lf 14967070875) (lf 81373390077966) (lf 102816082665643)) (node (lf 3825655831) (lf 132507057873069) (lf 1933420) (lf 3825655831))) (node (node (lf 927837191354310794) (lf 40136939708425) (lf 3227941) (lf 8781532967083465801750)) (node (lf 1315075283132653572) (lf 14027448521) (lf 8855364992568851546158) (lf 108864805060676)) (node (lf 1062952877965025450) (lf 16980353181) (lf 1212436) (lf 1062952877965025450)) (node (lf 16711622837) (lf 1144046262788374702) (lf 7231871352502177021966) (lf 16711622837))) (node (node (lf 954848893111279748) (lf 128106595131529) (lf 3522881) (lf 111061009776666)) (node (lf 11678318759) (lf 14564368581) (lf 8707502788712033533960) (lf 130855440597066)) (node (lf 131403384971407) (lf 122060556402896) (lf 108862657576996) (lf 131403384971407)) (node (lf 12685107357) (lf 8120885303) (lf 8781532962685419290638) (lf 12685107357)))) (node (node (node (lf 13221798021) (lf 1548473) (lf 140203773386943) (lf 7305676346494193844244)) (node (lf 972878684850667656) (lf 130305886871749) (lf 3178857) (lf 7453367402570055188518)) (node (lf 128104447385737) (lf 16711885013) (lf 8707745983091911983112) (lf 128104447385737)) (node (lf 12550856885) (lf 1117024664621220008) (lf 1605700) (lf 12550856885))) (node (node (lf 13624500363) (lf 1630279) (lf 3244303) (lf 7453232285785140805654)) (node (lf 120956816408724) (lf 131406606491851) (lf 6346436651858344083484) (lf 8781541985277836836906)) (node (lf 1053937981860438154) (lf 1794203) (lf 107761669537806) (lf 1053937981860438154)) (node (lf 12416639127) (lf 139104127590573) (lf 7231790287708884205582) (lf 12416639127))) (node (node (lf 114910844559503) (lf 114912455614661) (lf 3211559) (lf 8707773012386257649686)) (node (lf 1026919682631073957) (lf 16174948557) (lf 90169080578056) (lf 111063828348996)) (node (lf 25841409253391) (lf 14967070879) (lf 108861718052886) (lf 25841409253391)) (node (lf 12685107371) (lf 1974385) (lf 91268994875406) (lf 12685107371))) (node (node (lf 1237015) (lf 8560262142083443753096) (lf 3293509) (lf 91270471270436)) (node (lf 31338833174565) (lf 14295802005) (lf 7231799291609604079624) (lf 31338833174565)) (node (lf 7010555477762724118670) (lf 15638241477) (lf 130852890460196) (lf 7010555477762724118670)) (node (lf 16980091061) (lf 16711876792) (lf 108861181181966) (lf 16980091061))))))
set_option maxRecDepth 524288 in
private def p14700 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3b2430c1b5034e068242fc3a106f521761d2885290b7040c077485982ca03b224ac49508dd0f1e15483c690af043407b48558e0e04d2429c38506f521460c7806480c7000c0328063033200c2427c0bf018207f403d484d86a607dc060484b803e08e2424c31d062a0922423c33f05d9211624282408e07068c0d081dd036a1c0a421c18f00cd21061548282907f0a641178285850a0bc419382ec907b06c40d1483b85e20baa41cc33f05dd1f560a287d4906f033402b483583f6062c112481d882610341a5881c90671cf409842cd803e0e1c166819b04720b7c1f74831835a1f42417c321013920b60cb83ea90570b641254829821e03da166c01f070e0b340cd819701c1209e1c0811f04da0e6a1dac283076a0f2a412c43509511fbe13b87ee8efb0c3c3be824d05ae20921cac39507b1209612682ef04d62032404c429101211b425a482385da0bac183880c90430ad43fa481f88221034109879a83f3104c20581f9083120760ff8418903707441ff4819856a099c125480f85da0bac11b8335101d205e0538046902b1f74117481385fa0bb225ac25109692046193830305dd203e18b8310901b0cb419a83769017104420c8219084120263ee822a900f122c1224805801210b2401c2d907d520060b687ff822603da3fec44108dd1fee1ff83988ff306ec07847f78032099411d47f584be092a3f9c26304951fc60b181308fdf00643b347ed801610c23f5c327050d1fa60af80f08fcf098c12647e586320ffa396c72d02611f8e1bf837a8fc302643efc01500611f7623c80008fb70c9c14247d982be04c23ebc25904851f5607e80e08fa7043406e4083812a0024041844708591f460f181a286af0d5c10180c28f9f05b43e6c10901ed1f2e0a587c68f930b643e444b5896a092a3e4c19b07dd1f1e083800b01ad1f1621480010e0e114c3e1c13301b61f060ee849a8f7f05ec07b47bd838a06923c8c1310ebb03f40ae80f68d2b026403b44b5854e0a0a259c1ef0345129612882950471128621287090485127e132802c8937069c0d144778556091223ac01908e911ce0e9875c886711cc219444988e6112221dc49b0875113e252844e888712942214439896a128221bc4b50871108e259849e8003108c000443388660002212c42500010a261ad8288826f07d409b4369802e1e4210bc21706d210dc23b42d1858e093a167c16502c61a520c3c2d106de0b3a0c1c183043a061a3ddc70908a91ee601d81eb028510b621680008f6f05c407d47838f0609023dac013045908a612a82288f671d340784441893611023d8c255090611e411447af820a03ba19ec33d05251eb6009822e8f570914257c70908d5128e24384af094510be000842f08c91ea618287a7848a12160008485096a10923d2c2a7050d1e8e39c80f08f430434070479f83da1032392c1b10e491c7e063843f808e000438f843e8f3b0654032479b86ba10823ccc1c3034a082c045428985aa0a223cbc2dd06920dda3cac2e500c904de09b877288a306540ab444d80320dfc22840a9800211340544793863602723c8c05b023600ba233c46701dd0a8e11b823b07060a8a3c7c1c503411e360e2809080db01b4002478b8032099411c447584ca00c21f1c47507c51e2600a80048e2f00e400244b1810e027a24cc4b109310f1e38b82828177007411e4097812e0f1c05d44b78132023a228c2770471112e01b8004878f114425b844a878b0f1c1bc83c48f0f005c0024785823e03823c1c22d08f2120a3c0c069060112e6009822f0902116c06d447188e203ba23fc49b08fd12c625884b88eff07ac0d2473783de0692233c4670e6e090a3bec30f049d02be05780048ef707540d0449d86a612723bcc1f7040e08923bbc1d5039e06823bac38701c51dce0c58156859b0b8c1f7428985120b323b8c15f01d11dbe10781a487c30f841e5476d8422082c0d2449d80e6030a21bc43709391dae0e981cd03411da61a980c0888b12d4222476786fe08ea3b2c1e9038206923b1c1f503451d861d7837a8ebf0df41bd475d83f6064c112475b87460dea3acc321013d1d5e1a783008eab0c9404f40c98416032221ec43d096a12423a9c0470e96121a3a8c6ff09211d3e1d5837a8e9b011c230874b895e10fa3a4c1cb038d1d0e1d781ed028512b61d3837a895706d43a14475842e12ac25684748e8f0bfc176474582be1c4c23581308e8707740d2446388c6111e25284468917126c24547218e420a1a3a0c73d026910a621480008e7f057c09a447188a61172226c71f089910d621a84708e7b11bc218c001085f10c421747178e2e090239dc43508cd1ce623382450e6f10d42464735896a10f2399c30f01211cc600d800489270064002446d895e124a215c46d01ae10ac22b445b886a116a397c0db0e5b114c234470b80021c2c06d472b84c60e5a394c16102611c9e0b280f08e4b006c03e44538966114a391c01d05fe01f2390c00109261c7e25784288e3b004c06b4495850e117e24d8494884f109c22f87158e2a069238dc2a90e330a1c12287178e12124223cc4b308f11c560da80f08e27109c22f80ec8e2306ec077470f81b21c36000870b88a612cc2114709896a1212383c4af08d91c1618782ee8e071bec078870188d61bfe25a845e8dfb0aa412246fb82c204d237cc0f30249) (q (ReplayFast.packedGroup 6 0x1ce0cf82ef05da01cc05980b5006a02223b3c0b30e8707f41a94121839e048221dc16b0f99024e0e5876711661d0a012c43b08fe0094116809305e201ea258c0750ed201ea13cc1dd0345048618d84b080c30184090827900652356037809c82d305d40b44775803e1dd2149c8d50525252e0de83b703411d260d2874903450ede0df81d5011502c6058821103490e9608483b686cf013c1b380528287056c1d281429293071407a494783d600ec09d4829819a01521dbc16701ed064610781910449037e087838101be0edc414406b812a00240354293862a0a4a4a2c25910890d1e1a3831511ef0d641bb4797847608f43cb82ec910708ec11c8315110520ae133882b072d223635b81650d25159e01e856680e301c44464875875a21d23b3c3af11ed127e00c849e852300f4148433d807a0cf2192c3250ecd05a60b482249287009c47d4941820624b249fc2bb049d24f6171882c86e3027c1b880c09277005c07142bd80720af2251c3e109460902148c3ad05210cf61d6833c926f06ec3f442df85be24da49cc39d126f066c1f54935836a10b242cc46510b124ce08087138e261092498c199024924be2178726925b11c406b49298842102a216c0c7125210b2055c0c7015610b2495c0c100f124a622380848fab058409887d501d9221e4438857021a1e8407c80e30316083c493c89d04492496163889a9247227441a420d841a1082147c3a9051d240e15689028e7b1cf437d46e38dca0df437148938206224a023c165008d24860af871e923f0944178822c923b052c098490382c61c7a179c29905e523160b18134912710bc42c44b5858a0adc1bb42f388fe117c25a822a84b7096c179822c85230d0414848338862240a227c163106502ae22780aa857b224c15e824b118a093a48dc2ab0e41082e10580cc8e330aac38c4919860611da48bc6f106fe1b7a48ac497108115e600985789213031c484491386fa16d21b3c367019924460088548921f066403243d782f60f5a486c02b0f2a00c2485c2af02ca1c7a484c3050109241e005870c920b052c39747918296116423787910e39240e23787d892030abc3d348ff82961f6202cc059008923f61bc83dc872b0de40bd83950f7d23ee07b80fb039a04aa47cc257048123de0f6814083b3076401748f581e61f2e04d802a8e1b1c343e548f3831e0892478c7dd1185085610a80cc91df06f407d409b81360274192802e91db0c3c126480985322022475c255094123a60a5870a91cf075418d809e86030c5418048a5836607b445248b3841e20d21f6c3ed0789090e12b82428f93081c10480fa82a70c1c0a982ea85270a4c45987c891cb0dcc1ba830087730de41ea83b90815238e1af80ca91c30de41ea83b90819237e1bc83e702da0f6246ec1cf0139236617588d905dd236e15a83e5111123661a3830084d70c1c135824c91af05cc07b428f85760a4c447828e91ab0d1c1a7829091a70c7c1fe48d184aa090a467c30905d523360f681a290eb0cec384c70910ea0a4a465c34706ed2326136824c8fb711b43ed82ee918f07ac0d148c58f2e0a4a460c09f0eaa1d9e18d82488eb301d43ac807c8e0705843814157839a055a094c3a51181049e0948223024d09ce1398766876f062c1db4709875a1c2243cc38110f10f3e17383ce90970e1c42543f787ee0e42461c00d04ba08b20ecc1d90139019616d80648f470abc0b287a287c70c1412142d3831605fa0c4c18905a60f8a460c14f02791d7e1d0875e917f0ebc20848bd875a0dea0f0c1e1034509fe13f82e305ba0f1245dc17101ed22e61d583d88797058c1e5487d869a03021d8c3b110f922de0ca8066916b093416b824e8e5f1cbc09947fd8ffa04d2459c29105aa0a4a458c1ad034522be00c8236915b099412648ab855a1c82454c0170895229e0d188a583960692451c3ad03f121d616a887105de21d4176476785ee1d9a450c26306fe0e6a44fc1e3081922760e981cb01f1030e1a680c2913709b41254899805600c4172879c82b306840f981a482ab05541108158912f0aac3d341578446087c0e580e301ba0e140ab40c991320694064820b019e0c3444b489984220224067889786be0bba0a9c31d062a09320a8c15302a2089244ac21306c61082449c039057a0a3a444c3a707b10fb6444882b07d922461d482c1051d0fbe0868017070220a407187a101f2083c0e5883483a3043c0e880f887bb0f541ee819107dd223e125824f0f2f0d643cb488d86aa030a1a9c3530185222e17782ed062a0c42444c2e307d9221e00b810d110122160bd80fa91070d3c1bb488181c207ec071487f821e03e243ec03f051d1f4e00b87d290f70cec177486585ce06740324797862e1e5a068c2ad050d0226108808906ca034221ec2ad050e10f402341f5876221920c9c19303ea089243cc10f07390f4616c83d103220fb205dc01507060bfc05d823b05d60bb413a83590f2d21de1b280ca889302141228449091921d618a87c986c20dda1ebc3d707ba1f2407b470986760a421fbc6ff0e12090c1fb80ee86330c64200476383f61d8a1e7c19d00cd0ede1db83cf07d521ce19d82ec90e30d241a782ec90df0e8c3af486d803e0382435c00b0e1921a60a587c490cf0104002422b802608aa3fec7fd008d219601f81408f43005c3d048638206) (ReplayFast.packedGroup 6 0xac025818f0f290d060d28411081e0e9c44a4291843208840f181bf081e0e9c21040b592a607fc3e84071800607bc2598291068201c405a47438222233a1abc37903de0d5c01a8766835f06bc0f0407385da06940d180b500e61d0a1abc74d03de0cfc208835701691eae15787ab118926b618183270e31261e40f8986815f000c0d8807b034602bc03a476785da0bbc0d281a3011201cc3b349a98866125c14388110f4d126e218874108b2077424d80d88003000421284530dfe26a406c49ab82be10c4232897381e206d44b981a48fdf03f4486445b8e76116c3f749a990c203ba489c9130b6d269e0098999885210cc236883f890220fa091c1cd024521ae10e886a9327045407b471382be1c4a4c1c37903da25c609e8473034524e617f838891071f440d081bd044906fe0d28411034607fc0e582248357268c11281ab037e0682130c261060e0932402c0c7012a264c40242bf857e0dda435c19906cd0f8615683e0888721ac441406b900a110c03542df873a0b7c1cb488d92720e5a356c88d0d5a175a446c88d02be058c3514043808601f24a7c259020a10e41fb4123831a03cc09140e381c6068a441c107001603620f3c1cd110502c60f380b08633214418c48b586fe22d23b4c0170ed122c60ef88b0910f005c443425b8022096a479c1cd11e524a6163824a91ef0c744c148a7801a23c2037c1a100de022a41ac7e712511f0e00780110ae91ab62fb81610bc117662ec81610bc5123e0af81630d590d7640682ee841b0d8c106434988220d742064209841220d21a2c34911ed0bd61a282f4866f267c19b8376886b125c21a848f08a6052c3e140938172024c4664141807607ac3dc88a70281010e02182ea907710cc2508481107502860b280a0924f0eb419d828a902f0ab440b80d091ab00e4147482583aa235223dc48108b611ec37f87ef81de21844b3423b823e09dc11d426384c61fba3f8c25112e1085604c892680a3014410a805287c3058c3f8882507c1249e001802c83fb0404287407183fa01c23e4c1c501f50d7e14d837686b7266441e434780060d6c1af8056849f0a2c1a3824e81f703ec0d0429385621fd203cc12100ea01e400182e9052507ce0f987c9129e249a4d2c37f0ff1268e0d787d0934300e443a408d861e0234175499f85de0bb44cec30b13370bec1bb49998362038e07181a0932f1084205499584aa20ec46847ef86fe093412588b506fe1fba4c9c4470101264604c808a92f30c5c17542c3858625e23bcc851036226440d181a10eb2081c07181f70ef20e1444183a501ba1dcc07b497d802625f24c8c1b10f1d21de43b82ee89470abc251498f8376021208ec11d01c125664ac898d8022003426e49598a9a00242714883838e04241124851837a256224cc1a91069105608c885085eb105424c82f486470c8c1ff47ef86c2220a072c37f003223243f7878b11360c541a78361116a0dda071c20701ca038c0e6819290a303dc13b8019089a00bc170800500962142467c16b01e90c864ab832111ba1dea40fc2f9119d12be3f882af095e0902076c19f103d008e01180ec93170b9c17083c4930f005404c898688e311c406c4989807e21d24c3c03100560b9413d483b860620ec1164985861e0c7a473c2ff108d213e42780768087239c03b40238086008a18fc31f05dd229e0d188a71069228601d87370126231a3f3c1e90826084c0d2472b84ca092a146c2fb05d908f6145828d06f2000c11e41db86fe1cac45081db0fca1f9a479c207032506760ce88f293070d3c16e83768f9b15dc2c6814b0b4903ee07d894f113a06940f9820904491dd600f80f701f21dd43e6820f1245260617b837692ff0b6c3c2497d801a137a4bdc2d706ed25e615a8376819f04040058712811f023c06747f9803a0bfc3cb474d867e1cdc03984b281431fe4063874c811b023404883210141118e1af836505dd02160788463010925de04c808c822b044408a822491970d8c18848b585aa10ae1378238826710ac099484b84da00ba15ec3ad05791e5e3cb82ea87771ce4076439f86620dda18fc24f06b622d41758153119508ee00f87cd0eea0e04425823b07760e7c18f81d707fd073e04680a1839e0282476c26511d921b61c3886c92eb0e0c42f47a5885211b43d2441987061062141c2ad0505084600b82108fb70a5440a473d8fb611f2213c73d02c210940ee842692e707743a0489180722242397c1dd0e5d085e17f82ea817307b40d240b7817202dc10b4971852a212a4b7c3ab0fc525b624884970dfe25ae21a873f8fd212ac39f4969802210ca380c7010e7d259e00980d882730ebc09c8173103d259600581010e1d119e07e825108cd1f663ec87018e021fa24b1c1dd0e9125861d0885292bf0e8c4294495892a04c213cc70704f204ca4aec2af0489256e0af80ec92b306a40d04957863602724aac2ef05da0c541b0831092a71064196835105d9100618888d88633100418c8951863e0baa4a7c0f9031a03ea444c3a3103d1e6e088816b01ed066e0b680f703362222210c4210f360d8c177431b86360c84175494d84d200ba46ac32111a91e160cc806684230e043c240cb862a0d441bb408f8422023c0654087810e071a479c18f07b502b605680ce9167083c47947cd870e0382057c0af10991da60a6811b01c1))) (q (ReplayFast.packedGroup 6 0x12dc1b28048880711ec1e24235846a208a1f9c3830eb50a8e13a82a287bb040c2b743d5828a04f209ac1dd026905d63b081ed075e26140ba87491112083c1df813c845f052c14c8013045d0a163e0813482eb07b41d7898502a61d240ba87e711b62032117c435050a08ba1b6c36d049903ce0d380f2879f1d840f683d10e910f160d081a5034e1cba026c017023e226c413884b009a219210ac2150fc206640e6812486b7006c1ad430984ae1ed20d5c75f095a0184465821a80c30c2415d81ab013201821d4c03701250e46418822486db0db41254355901a267a134c377058609a4125427584ea0d520eac48d0e76120c21181050f5e0fcc1c840f58e86045400c8005044a03d40ea804a83b307640164113844a044c0e3436d860e12d21aec73901dd0d364718876857f09a41bb42b38c661c14341425f8ede126211bc3a905160acc15f422383f606cc111815a80fb007417f8217046e099400e815305fe0c2c187823704be091c4cf8377069a01f2167c2cf02ca058c34b42cf8bb605842f2403f807200fc16785d8863b0c744bc420385f6080c1bb82d305dd073e4ce835c8123073c048402783320b84013806685bb1db4066427b85ba09ea14ec315133508f611e83070562267410182ec847b1fd41858307053a2674101823c86c30dac1b7836d06c202f202ec01904e2017401643b185fe0e8216dc2db0e5502563318533012a18ba1d0c01904ca0d6411b887105450e7e0a5874483370ad41e882d5034a068c3a4819b03960894410881910620e2216ac2b5074e101c1ea82e3049508d612f82d504690d7e0eb87e486b3097c45782d585aa1fd20fcc1f9041a202a1aac27106ed0cf614e82fb124e25ec11c433980f60832028c05100ce210c10e8836866706ec38043318376021214ec29d06bd0c9646e877b01390c5e0338785079e088c3fd42d386b20d84145428d851a0dda139c38304e60aec150842a85770ddc406830d05dd0a9645280b9051f07fc076424f87420f0c0a8820f04260f6a118c497107d05fe39d896a80fb01f40bf807684070ccc1cf41f5837610b203dc07b049e21ca05ec377054a0d64145407b8576092c49f8317075222f403d829304620e0c1ee828b08360e7a03dc2bb049624fc18b807b10e61d5c493407b85760ea446a807b017a0ec414583390662092c49f831706ee0b8c12f826707b20f5420e840306f607d41e281b1071108062ba81f78016138a0fac92305a505fe0ea88c081e704044b340bd857624fc1aa887280f70a3c15d833d0432088421c807b00fa0c9410081f7040602f40fa80f30496223c16e840f08360dda079c2bb064a0ea446a828b0672092c49f837705c609a41ec812102fe03cc07c433d851e0cf421cc2bb127e0d5449341318262052c2ba435584960c2c47b424f85760ea421c875f1032093c1a782a4851f000c147433d85760cf41d4807d018221f41aa828a88730aec3f94143841e081c10e8219028604ea084c1090216089213cc1bd11e908be11784b908fa069c13c40f381e60682202c18d0df10216063815f01090fb61bc881c87a30de40f481a50346084c40e420b88c6082a1c7c1df03f604f21abc42d102202aa17ec1e701b904de0a5872d01b5026e07d81bd0f921e1c42b810d002e26bc09b81b1035a22cc04d41378fa604dc0d1422b80361de20c9c06506f216dc429858080eb0134487406592260f7c21c806505da01d407e8107060e20344c284ed006709a412582db006600bc3bb819280eb0194176832d07be261403a822b0aca06ec2c4422b80ea0f7c21c830b060e0ddc48985b700ca0bb44c287670aca162400987110f2a24b4232845d034e051423f8453084606840d18207080a071c4c58777039a0bf41158295071d0bf63b3825104ba00cc276407587be10e4183830301f606d403a84b507be26143b385650a8e004c216845480eb0f7c07d81bd036a10e4185830706ee01941818985049609a417287550ece0d5c009856509da01d4001884f0523020c2ab418f91e60f12032c91307be115c21c89850b6e0e2c3b38565002601942c487dd031d01d62b2857100a201d20c7c2f10f5a1ed414a8251031d064e00a8792831f092c07d82e90616063c1bc84130822225415a80ca831f092c07d81bd03822614174830b060e0e0c0cf83d101960ddc14882fd0ec6064c41782251326063c01943d1849603ec0e088e505b60054017811111050a461e283d10522264a032c01305e20c2c4c283830716039c08181bb0e221e544a08465034e051423f81a103461eb43da8207052a09440e3824b04461ddc0e687df0066239403280cb12520fb222bc2f112261d9c276801311e111561ab857088730c7c1ef43f7834606943a481cb043206ca195c333065626041754357867e0d5a1f1c7bb0fad0f7e05687670026244c2d482550f92159424283e2871f004c06c871d071e069c0a283df034610141e240ad8b1216a448980ad10b61194245847f0ece004c4ca421b86f202d420540ad922616243b381b50159074e42a8456815b068408181a712ce11542d4843904aa0fda03ac42d0a8d012604c82150062066402481250436074c0568074935f215c086804a92a712ac074447b836a24b222dc1030026116c23d88c5891a26523cac103037611c23b3c5b70706167a025c0030062) (q (ReplayFast.packedGroup 6 0x10a438383cb086201e41be43cb846223fc359437d877a1af203cc433095210c41be818902ca0ab41e683f9125d01160738045077601142a780a30192018405c88cd034e07b41d780e70e92083c03c42a5919a0ebc3af82a4808b00f410280a3008a1df444d88c9054e0c0c1cf80710795029e3a080a70e410f2e0fa8612808b0814051839f0089028615680a080c3059c03040458c46187c11786290ebe18ac1568044840b08142d080e707771df443783ce80c302643cc806112ed08162148707007e1df4437889b11920a9c18183bb11fe08121ddc1f50c9100fe1c586b902be10a42188707007e2474371439f80821e2206ac2ab02be0352143c0410925035624a828701aa124437f895a86c70074024878880e3057c3908071014e1d02199c3a70fc50a6e30188690bc908de0da81a701e2057403c42059242197a101c6eb11fe1afa0c4c4ad077a1afa01fc4ad0dce24bc1de81b5007d04be0da81a708e101e61ea870a807f02e435c403d934200fc01e856710e900fe01f820300f20cec01e82ef05da0c0c17b82fb0536249c11b82a7040a15fa03cc203047e00fc19d803d01ce0ccc29e840b10260bbc176887506060bc418a807906c608040c48689025e0cc431a43638af60624468857f090608dc23c8295045101e619d803d06660bbc18187c30a7a080c11f803f0146062403c857e866700f4199868a80f31d7c256833b05de0bb418a80c9016a086c1a08363109a0c4430c833b075a1f9c17682ef102601e2199c39f0405081640380ce8407080c0fcc07b03f1080e01e8576807f00f44c48572807b268401e8205007e0f2c29d833b075a057c2b582ef05da21d414d8303047a0c54001856d124e080c15388b507ba0eea102c03d040a00fc208853b06760eb407385590fce1d240ee83328823104401f898909be19c41e481f8840b104410243cb807e10fa102c03d007e0cec382856c83131e8c25587aa81ff20cc157814b008b0584419807108661c4c2128893125e052410284a901fe1cd41e581890089137e338807b0ce510fe4c48568884706ec497407182be10fa01ec03d00e20012205c9110ae90f1626f80090a910d760b08972869f06ec182835c853f07a40d241318caa23fc2e3403f934200fa067c46f08ca058421186fa807f26242a380cf007e08fc2c98131117a0f7c0a587d9056206d414f800f07890a7e2a9833b0e8d04c62c9815f019e102c01f823f0b32218c230870702620f7c45e429d87060cec1e8821b10f621cc210831504650a6e14d834f053e0a72067c40b075a033c1b0c7e30bf106ae1d6833b01b60d82067c1ab0a8a033c1d687e2819f102c0af80cf09c5151620583ad0fc6162a0d5c40b03560eb44d5800f0fc6151214ec33b10f6135414e4545875a153419d887b10261f9c1818061066215720d5c40b007e06ac0078223134a152a0d5c3ad0fc606aa26ac363114506ae11f83ad06760bbc17687e706060c543d382a7055e249c35b887103560c02261c00b098304042188465093b03bc0da81a104af069c4b240238026040447c82570045123e49787e90a3111a618281f48823004c1cf440b80260e7c01f43bd88de119439f439f86760bb417882ef06061e9c40a82a7052a249a1b0c0b50fce265a19cc1f50c890836205820d08210af628786b7017e178213dc0130b3100060818000814b02944b2412f8006204c024827b046d01e6030806f033e01e206dc33b05de0bb418a83ad0e12000c14f82d3067902fe08087ed10b102960d38702807f02fc06d83c901ce0cec43789a110ea21cc4c4812f007e16343e6854102aa0f24073818309aa1f640da80a301921c0c0ac84c3093a0294260412f90e621ec19d83ad061604ba05fc0bf01b50ac6081839f032502fe1e481f9017d088e009858a83f322f443d830b067621cc1d68835016a032c1de82b1124d02fe45e8875131221cc4d0833b01ce00fc2c683c901ce060c05180c90e0602fc1c483b307bd02fe051874707e60bec05f82230f9a130426a80a50985036e1d682bd067621bc3f1887b10e6036c03d8361025f07e41a884110672102a06dc9a10a8226242c689890f9a0cec1d685950026057c05a841103ba04bc23584690dfe114c3f4886101b50af624782bd00f6261443d8989060615142c883310ac5123e24788bd134226242ff810301ce02b41cf858c846708cc17d8236891f168c073807b057a18244c2866510f6031c4c483030d96123c4c7447591da1fdc132801905ee0c840ec84750ed624c22ecc1ff036515be4a7842489730a9446644b7801e11fa0ebc3ff1036075c0d043e385fe0bac3a38303064e1c6a03ac00f0f5100c61f187c6805b03ec1308019051a099400288dd049600b403a8030896b208424cc99d104512160b587fe88ff0aa44d4447d8dfa20441434167865a204a09cc3a3012607b446680b90eca227409c80f708e604f209cc1670272105c112447b87460dec1d9819288af1d8405a809301721d9422a81391306235a22ac3af016a233407680b884cf0ddc133836c887309541208783090e0bc423687eb05d90ede1db81b2886b25b4143435982960d62215c81108ed108e0ee871486cb10cc48a435982c21ca423586ff10c50d160da80b8842b02d43cf4049842a0122146c07d05fe22b41ac815306160d1414640499322) (ReplayFast.packedGroup 6 0x21bc092800b0202039c1e7829b01d21fb405040e98b8e172c11785c481ab002c080800108621724050c4650e210116011804509b6003c00980230bfe170c14685f8808b008c27d8045004601a405180c9007a039c030878910de02361e78040808b011401180e701420354046854081ab011400c80a3007a219a050c37f095a0394092837f095a17f421385e2812710bc3884045804601142f78093000217ca049c0e710de1df42fa83cf10d21782022c023008a01a2046c0b9119a072c049800303da26143a48957043a07d2034c0010c150116022802301ce023403483af119a02e40e581b3043208841c781ff113e06141e9889b0a810236117886f0c1d01a62f1886f101217a2022c023007a17ec01e802301ce01144c28093119a07b405c800303961d240348957043a1fba022c04500021802022c86f0535008e022802301aa02340058013007a139c050820081ab008c022808d01aa059c0058007014603a417f82eb01de02e4090884e81df1fe427082b109d103a600981f681ab004c00580e7134a146c437877d09fe03541e7850e81ab21bc28f88ff08d61bfc49b408d808a008c03cc00f00161372034c8cd025e02e202cc1a1034a069c0ee81d301b10126373877d0cc100fe291877d0a01008e21286ff086e10cc2468049008a00f401f806900b20aac23b80710606085c0468023128a035435a4069884a1bfc0348101093901a60ad84290e0e01a40c4851280d303fc47f85310ebe14ba01fc049008a00f403c8101007e109437f800101aa01a44c28965034e06840d181b503ba03a41ab815f0c9501e601e8045009200fc07380010a4a26142818079017702e40ba83ce80f3109437f89370a2900fe4d280bb020200fc21286ff01aa01e4437877d01de057c4a9874081df0354214870712ca069c0d081a3036a07741ab81311332193206ac257119902ee4d2803f01ce02ec437877d079e035425683d1017e057c4b18740817f02fc28740d588620ef415e80bf9332145a05dc0790a3602e44cc81b50a4e24bc3af8528807f10a438380bb0202109437f803f0efa25940d381a1034623340da81dd01d20d5c0af8648807f10c422c803f0da203cc46640bb81ce148c437877d0a5e23fc1e78512809302ec0ad8048811b062400085148093011402480bf014603240008101084a1bfc21880d5011a25940d381a1034623340da81dd06ae080a06ac3bd01de0d1435d40bf8092011405180c900021494046850301ce06ec1ab81dd07ed02ee01e804500920166218845900b2040406c81a7084a1bfc00081a1119a06d43b886c280b3000429640498092056c0248045071600f42198425091a10dc37f8059095a245c011853280b301642148707007a02ec37980e511fe1b1a05dc03d01fe02fc072851280b3109437f803d00b2040405f895b054a1b1a02cc03d0a620a9407f85128093011401e80490176016406a812590de1f8c1bf83a7046a0bdc0ed81cf07d2200c3f940d588521c1c21286ff10de011407380d5095a04941e781310e2224dc0fe413182621912092c38b01e3266448940d590de039c1e784290e0e03c406a899911fe1912078c4250dfe06ec3888101091d035628280bf0cd102ee3be805980b20dfc2568045086203941de86bf017e144202cc03d008a012403c803d008a0f2c024c6e90efa21bc02484250dfe1c4408084e68093039c28083cf02021c4c324404580920114051803d01ce032405c805902ce268c06080d5002602ec2cb82ab01e209ec00a8103069e1572078c1b501ce0184078855d0b3a031c0b287b28177024c00182ff01761a541e740f180c21d7c1e740598092233405c81cb036a024c00181ed075e011401e80e701aa004c007854d0aa20aac452821904420e3c0ff81bf02ba06141a4832d01e225bc13a8465024a00bc220805881ab062402440a185fe1d1c4d682ea80930124050401581ce25dc00a8363061a09d2024c03d01a9005600a823f01ce25dc3c48991130e0c0c02481b508cd0356051839e8143011401e80a1001e154431080d5077a0c9c245891905dd0286022815b0142011401e842500021bfc36187e9036a06840ac827308d21972139c0a301920eda050c0450142056c01e84290e0e09cc3af86c911fe11a432f427388620ef4324890b0d8d028602280a102b70aac4d440a1814600f406484250dfe1b243f481b5034205641db4045814601140038013001e09cc14183af007a039c46681ed017226143a48219043a083c10987e7027a1034196815b077e054c45287f90b3a157405085968507039c2ca854f05fe02ec0b3884f01320f3a139c045014600f4134c00710cd08de203837511f907d6092890c808b01140c4c8cd017207b41d784250dfe08da022c045031200044c281f481a31c9c3a880d083eb10c410181f5040b0c0c18f4203877a192a047c705061e02641018335011d080e187897682a7054c18f830b04d106260228069886200041de86ba808b00f402289a506fe12b403480e5875e12e2034c37f095a1134438829501ca006401f84330852125c38380690506080a034c37f086209cc1de81890142191a022c03d01ce08140228339077601a41e5c2a50b2a26642d243398866081403c877d10de226c46482a7060601c41e5823106710f2e0fa864c86fb0fb40d140798866)))) (q (q (ReplayFast.packedGroup 6 0x1904355842d07ca06d41ec80b9034a057409a869882b70bac05882f90585050e0b1843c8187064c42f40b185d6247c124403b83d6231c01d81430e9201cc0d680c3016105560ab81c6828707ac3bf81430e910506126824b060e0b0a06cc821063e0364411413f8d4a1ac44ba86ae824f059c0a94125824e00a4092413390de04be41c80df867e07bc05a834080530e04087826b10fe03dc428837b005220ac1cc80df035a0642092c127070204944378761095a04bc2eb86a10d261ab435184310866113c15684a7092e0ed2097c86f0141013600b804d0009049e09381250efa04bc09f8133133218d2099c12f027e04944cc81330b9d04fe437877d0ba604cc31c412f825e04fc434812f027e21bc092877d1012115c322413f90de1df4335412f824a04fc0978999008a15c4098886f08ae178209fc86f0c1e04ce022857102630c7c07d8303126904be21880d78296116423780d70eba2472093c86f024a04bc092877d10de049c357822f0d49049e1e78126825f19f44cc8678824f1a6c4cc8692822f0bdc19e4113870a093a081c2f7046504060e6811281ff1f9c0df40f9831a21aa032c36b00c900a601483fc81df088c2b940db8706036a075c25f0345026e1c2809a81b30bdc4ce40d38eca220a067c0131221032e0e68404817f25f4100400181a60002012c00d0049028e18380a2803b0eac00e40a58efe050410787b8814326642c240698d4622ac2eb40658696032c17640598266052c0c9403d866e0cbc4cf402987fe206c08b80f88047008c05c401d88960b1c494803702ee22e4029813f05c600a445b4015856e1fd2000c015047e007403f80450002001c009800f0aae167c3a3833505fe0bac0b38069109d000600080ea802b016400e807f002a00f40228001000e004c007800b00ca268c0b380a50182028417f828d0085029601e8015000e004c007800b00ca268c02281670b2a030417f874700ee0bac19a806986360c42032c54f0a9a137413283a105f60db202cc069007a01940528059001609ec2d183b109d1029603480a5001e154a052c06900ca01662138869019d00c60a58030803b159402280150752016403480e701d6040c22d80ff01de029405f89a302ce207c3fc82ff003a03041fe87670706106434a814b02aa049c26784d1097e133418981f105e902fe07580ef0aad0296075845b0b3d019600a806907521b3202cc0d900b200542d48065014a158c49482d1063a12d42ae40a5802a029411780bf0ac502961d4865080cb26142d4405981d6040c07f835900d2039c05280590026003c08080650ff2167a080c54f00ca153423a84dc81ff00541d4859281d701a42da40d981fe00f40008013001e002c2cb855109ce0a342d0405982c201640da80eb08ba11842298707050a036207fc03d00d216aa06ac05d06ed033e2d8806510be16ca05fc065095902b6009800f0c49028e185826680d300541d48069001e001c01e80a306fe098c4d284ad0a9615442a780ad0aa9028e03480a18026167a034c015075200f40508069017e033c056837f0145033e05f837f095a11fc2c840bf86fe12b42c784270b590286034812506fe12b405084270b4d0286092858c80d300541d480a100d200f42cb847f017e162c434859a817f1d7c2ce40a1802a0ea405040ad8552033c245845f08f9028603480a1133211fc03280a3895a16e2050c069086208fc01e80a3014202b405f88690b1d02fe1ef84ac815b035436340a3886200f43af86f70143033c3644069802a0ea400a80a110de1df40568069017e148405183a7058e24a4256839307b2057449940a3820210c405184650e22191205fc4c110de0e2c4cc80bf084e14d448984ac814302b40348015075203fc28d86b3014a1b543af80a081ff03fc256838b0d8208bc48940ff81fe1afc117886f0dd503fe36080a50a5502b600a80ff0dae00541d48015015a03fe492889b04da232415b82c510de0db41838823065a0d44074c1d7106a0de444640ad80d2039c07484ad133202b2074c43108ca169c1ae858c80d300541d4803d0b1e01a443788690db501a601e801501d2163c07f886f086612040348819125209443da82f1104503fe2918101014a1b9c3af86e50296100a074c015075200f400a858f01d224942d040e9807a21bc03440d590d21bca02dc05b0055028e21388690dc1028643486d280d310c4434846506ba1bca030c47f0bd5005600a8571008b20e419f84b30e6e07bc3a6834103961762011c1b5125d005626180450046005406a8061000e004c034803d0c0e08fc07385f905fe1d1c3fc83e30c220e0c1e8833505d6203c1888749051208da034c0610026008c06a89a50bf1018601e8023008a035403489a50bf2028423f80e8802b03540b380450046028c06480ff0026018400a84fa80c3269403084f081ff0354051803d0192059c022802301fe005400084f481ff028c06489a500c213cc278847f133213e43af84f681ab008c079802301aa01a2077c00f000103560228023007a035407780f3801e14da077c0a308fe03a407980ef074e0d82077c5f708aa03ba079c75f054a17dc077c28709f103a64cc860f0ebe184206ac03d0046170400780a1831210c423285e505360d743af8604808b008c02285ff0142261406a40a1807a008c02285ff0efa) (q (ReplayFast.packedGroup 6 0x1d944af80df044a22540f3867701ee062c0528007019d029607080dd033e0df203dc07b01a202940118606814b01ec01180d10d2201ec05280d1852608f419582ee814b034403d80230f9201140528571019f04c433140a58016003c273828d0aa101ee0fc802300f617444c28637014a19ec4c28637008a15c405d8685040a0cc2052c04501ae15c203dc0230c0e008c05280cf008a15c403d8131130a198a052c985008a008c2b880a50d1e174431b80d70cf606ec01e892e81af00f409840a58ae20294068c023019f000435440a58046181c011831f060603ec0da86df002610b4331408d8ec204e40f6837c80f701ec009800b015a049c28e404386460e6201ec5790b2d008e0118007011a029402183870f2e0bdc01e808d014a0a0402183870e9e09a401140c38aaa002427540a58086008c003808d070e038c0d68985011e01ac4af812f014901ae0358454814b008c003828110cd023e3b281090ee9010e0468023000e2614061804300f102360528985011e258401180070502037c03e895901660234002408981120692019c35b0066026c11540b38136221a052c08f106202943a68847067e20e40f7873706a6022604480b2814b0a040478023000e261403e8959000a010422a838500d6053c3d0407d90620d6c0d8838507a20684466807d02ae079c3b980f7038d023e01180bf014a1e2400382811346059c3a680cf0082023c05d40cf863e03ec3b28307061606f44c9811506ee22cc4a6404382ce239c17f874705d6010c427830710fa087c04f40c3930a008c0038281051a09941d082f703b20b6c17b835480f301e41e240b7816e173c00785be816f004c00885ba814b1f0c067854c80e314f4031c0130a7d00b601684ef002613c2016c00b001a173a011c9850046018c2e64023804601fc031802d01ce029405b806b00e102de01680a508aa018c03840a580c6008c4b084ad070e04d4307407d8362006c17e81a080e3184421385ec80d3119423787d480c701c4011802d01ce018c034898500d602940b282ad086224bc253807c80d3018c038802d130a115403440a59356193a031c02d01ce008c03f806300d601c40dd892f08620ef42c8406b919a02e40f681a9038e083c0944063805a008c03f807108aa018c0dd80a5070e007c3cb80e305e20c840d38047125e18c40358431077a1462031c12f00c620f2052c42308620ef436789990d6d01f61fc83cc80e3008c01680e7095a25844c280df07a20f3c3a4806383ba018c034c431077a1942031c1bb0e020d5c33a404784ca1e2c24f800505c2018a019c35b036220f400d8379130a068410381c7043e1ddc0ab801b036202942584023805a00042ea8033005a00040238069008e0114064802d0ae2000411f82ad00e2008c31982b30e660c9c0da80d080d3261431d4047805a01142b880c708521d2c023843100fe00cc00080e7077a02ec3434047855a011a019c02d0002175401680010066039c4c280bb08620ef406c8680806700042198231018615f2016c06901f606f40e08985005a20c408480f7116600cc00b810704f100ce016806901f6070441881090eea257c4c2822b006619ac32c823112d21852019c069005a08ac07d81c1106204243ba895f01be06d418f8303006604fc03e40338c2e020c284402d816e01a418f830b060e261407d802d0746035c0908111006620341bb8065106904860de81c101a60a3c112410781f6070418f830b060e26144d18167022a00cc1bb40d780d200b409c80b7130a049406b85cd0cda18f4283865102c6041c24d40d7824a01a418f80fb024200b41f980df0ae206d418181310bf2175427d80830886229c2e181a705e2268c0b3892a805b01a406f8571016e261422b812500fa051c0988141005a17e42ea85ed05e6035a0a3c5cd0cda18f4328814b07c1050609885d50bda241c27d412580d2037c2b88985024a182c0988666827f01a40988135933217e207fc3a51162089205bc06901f606f40e0831f060e04941d384ad01b203c41c48135027e08840f18763082e03fc1968153016d04fe07d81bd03820c7c18382250366237c1f3816d03460ad416180f700ca21c40c74135895a03ec0de81c1063e0c1c4d18167044a0b0c46f40f18f9e0e4205bc27f02810286112816d132501f64c2860f026219aa01ec821007901a64c2807d00d204d432183a3016d01f609a812f00d203c43214069875e07b405c8749041e04f43f38327119a04d407681ff0142115409483c1114a01f403441358792028409a83b3027d04d632185df014212b405d83d10e92077406f869d0cde0d5c0da81a1034e1abc47486a5070e19fa05bc0b701e304d433740b7867e20e40f78737112a104a050c0df130a02dc3378643014203c409ac69d0bbe240c35840f182ea02e205bc0f101be04d44c283a702c20c0c0bb82f105d21f9c337874903ba07b4050895f0c86187434e85df0cfe031c055842d08661f1440a80a9065206e40db8481028e0a5c12d80b682ef261425682ed10460b540cd895f07ed0586113815b85de0bac46c83270f4a2122078c0f10959037e022883912be037a09ac98502ce054c3a684ad133210c4219857108de12040ad8303060e0c2c1618377026a0584176819b05aa1d2420e88e082c30bc4461850c826b26141d381250bba) (ReplayFast.packedGroup 6 0x1bd2026c08f0025010607e80588077004c074803b019e1f24328403b860a12b43e4803b007b005438c83271116255420d83b9043500ee07880cf0d91004e02280e900de15c4026812d019200f4009866d038a1e3c4a5808b02b206cc020806c80271d9421082af0076020400980a712020c0c17582f10f06095432e886f00fa197a040c081001e020c18182eb0cb20bfc30a408382c61eac4ae84870e9611b440b85608103029c331406f809a032401e80e9002a1d9419d8873075a21ec0148421041a0bc418a8413060601bc18881dd010a0b4c3d58295102a195a026c0e9007a0324026808101761f2432740818102004c05d80830f1a0c0c068408388fe1922040c0bb0f92192432283e3096e184a026c03d01920cec43983ad131221ec014820d00de156a01ec045009a00f40748571060a004c212844508661204063822700fe00542168081036a07240d081a5034e077438580ab01520524193834305de0bb444582f1062a0dac116830904a61e0404b404d808a03a418280e9007a02b42b8804d012a002c05e80830db902f60968041092613aa04ac12d10d2225c06e86f310de0a1c04a40ad820600f407483050eca0cec1d680290842104c0ee87ab0b3900f60748305007a0a04041c2ab08ee12242238015030e0c1403f80450eca0d342b88421018e242426584c7036a0fd40d0835f099100f601e810301d2004c056403d817a03bc07480ad007a041c1c187f9010502b618280ad01a1041e22a86c481df03a41828989005203bc48086b6817b03a405e8015030e0ecc03f80450eca0d342b88421018e041c22a86c6820f0c1415784cb07f2112205ec3b300fe005419d8873075a21ec014888b12aa0c541b5836f017903a608380e881b303640d04107895a005408380c5001e002c00a852b014218b2083c0cf0d8103c61d384ad0f92005419d887310f6023c4458955062a0dac1b7841b077202f2074c0e901e200543e4865a814f058c15680a7020d03c60228571018e1d9421080f1020e00543764107855a058c0a187fd064e07742078413074602d2078c0bb01e103a607480450192041c00a86e9044e005419d8873075a21ec106855f00df0d440e2806f0601041e00a86e9020701fc0098015067621cc1d6887b11160bc43ed82d281e300542c640e9802a1ba400a80290b2902ee3b28421011902b645080bb0171016e02d80a10159037644b89010db903660d281a703ba241201dc163055e1ef40ee87fd00761eaa06bc65f0a021c3432e40d1912e240436340959202225c25080950a6102863b289a301f606f405040cf8eca0e9c0b981ed12e2235a062c869032502ee49a85708167120446240b1934e17a2052c47f0c19028e17d833b10f6135408b409584b21bba049c60708fe1842047c4ad0676040c439408580261572041c00f0aa101f6218879080f7002c273405b8026002c28e4027804e1c5a01bc07b00b600dc0b887b7117623bc0e080f9044a077c0d181fb027501ee0e287b68087010c1cd402780720b040bd889100a6009c07b406b870a05441e14065802a1a3202dc1710efe231c4a381c108e622ea028c17f086a1234215404d818e0abc0b1875304890126001834705ba015a01dc0c506061e32019c4a5108900a614e81aa8047095441d401d8002160200ac9850046007418f8261002a126200ec0230092016c0738033006e0074454831f0e620c1c185803b00a200a2019c05b009200a40998064805300a402680490066263402d81f900d6198c0dd843108ca1bc43d7853280d715940248029009a00cc4c6805b010606ec14884ec80a30e04051885d06e6014202dc023009201ec2c44029809202cc014404d8046012404280e700b609ac1c0804d063e0d6c18580a306e601ac01b801d00762174028c051048e075c446406b80b604cc024808500b601960738023063e028c1b98065061601341c0826b106221bc256832d062e0d0407481e90416091c0288055000606043b9811c80b7016c03e8085009207e403586530db21474082809281070c0c0ad407d80b60124035807d02b6012403e805b010a0c0c32c81bb0c4e020c290407d803601f202dc08501ce0124014c023002e01f441888a9063e00a44af8307065a02d4192834103d205540d081a9044a046c02d40858092008c2c1807b906221443b2843b044901ae003807d12b1012601183a90b02164c2cf801310d2011e0c9875b0b6d00fe4bf804e80530c7c185830700460afc1b6402383f2008c3038023130a198c03d8029070e007c4c2879701c6209402381ad011e1fe401184ad00d6060c06f86770192031c37b8095059e12f2014c07b010a01341c08023047e1df43b084ad00520294024803f0ca619240068426814b00a403d8085009a0e04256876100460d6c0dd80a508ca10c44c686de8053021403d802900461a7c03d8029070212b401186a70ec21a5c0b1804d0a1600343be863f01be0d6c33b861b12d21c7c4028481054e0c0c05840a58e4e1fa436340858046261433180a501ce02144c2807b12c212b41e8874903ba02ec01181bb0e021b22042c0a501ce01ec011898501be19dc064806b0cc6031c0dd80e703061b240af808506060bac46983f10989029601180a500f6258425683d10d52214407840a580462614354807b1062008c428831f01f6))) (q (ReplayFast.packedGroup 6 0x160098011001e037c00f847b0b0200043b280150ff2008c0de81c5005600140038003003200cc013816b009e015c02f802980520cd4165402781a6069c07b815d004d00ce07c812a800b004c00080110eca007c2c0847b0ff2008c0e281bd084202d43cb800501960dec019819f0366103c1108335005e04aa019c0df0eca00ac0d180d3081206640148054800b00443fc801300021d9400f858108f6008c0e28797037a20bc00280330fa2011407b40338b02069c07b815d009601e4013c1370b6d008e23d81a102b203d403c80d90b6d007e3b2847b016a214400f83871062009c0718225021203b446740118022167a009c01d0b1100462da80470002007401185af045e014c2c0858701be1f2400980110aa9008e0238033009a008a019c001003a09542a380590b0e1f2401940018002164a02cc1630945014e14c8062806711ec01940518636027a026c0070e2d00fe01f8056808b05ac0bc8224805b0154015c4630199002644287bf02f600140e080f912860d9a000c02b00121604000802b805600b42c4403d86de016201bc2e307d500b601681c103ca0692015c0370b11005e00b8381021e010c49e802b1059005e1c0801703a224f443c4017821600f2006c017001900be17f802e807b07441cc402788760ebc1c3801f0eca03ec3e4883103ce009a015c37507fe21e2013c88102ae0892006c0e310a200343d0810d12920824075400d90a2043401387a103620032008c0111331004e418835b0136004a013c10d1275006e013800a801f003c4d0800a801f00ac007401390a2006c0d88012801b1f2c44c800d0f3900ee00580fb0f36048201bc037001500d601a805280670cec00a82ef10e60c54188836b09a90076004801c805f0c8417d82f701a9003e1c3803c801b0dd404e4009801a002400781ef108e0cfc41c807306a600d4044402583ae1f944a8400f835a0782004c069009a007c1c380e3035a1e5c17b800d01ce00240f680b90752217406480b5007622fc10982e900e202443a44009809a00342ab802f001a007c1c3803d0b5e164c2da8045001e16e42a38051004a13b4004856e805f003400f8387007a16bc199802f0c420114318402f803e0e1c01e802f06660e2c2d7806f006601b2028c3a3003e0e1c07181a9035a1e5c17b82fb00a20f9415082b900d6044c14f405186ee203423182c908361f9c0308224804b007c1c380e3035206b43cb82f705f600944ab805b057608941388368804b007c1c3802500ba0b3408d837700a20892017c387005d01be00f800d0012030c02284e0809b01bc0264071802e1da407181a9044901be41883af03da02e446681a910ba00ec1098225029a04f40b48454809b164c00a85a90b3e00340268433084e02cc036c5b90b6a0e042564069802a16a202cc37500b101860b7819d00a9016e0e1829e80b30054200405182fa0b2420f83da809b167c0088556805f08ec00b811f042209dc4408451005d00f606d80a310e500ce154803306c900ae0018874804b038444084510055004e01284b0801b039c1ad8379001a0cec43d801310e900961b88758801b0034073802500b60054272402586b60e04006803d036206840da801b002a168c3d7802508c900f6006804d002a1b5a006c059001a01a40b3835b00a200f44d1874d01821c94178806104520c0c39e403d86b60e042da400d80d20d6c1c280e700da00340d889a30e9a0f44299803d034101b61c085aa80d301342cf406384aa0f1a006c255001a07541fd824280c31ec4468401383621f9c05781a10eee021a006c00d00261eba02dc83d03d207b40d884b30342268c01e405983da20f201ec01b007a12c2028c29903250096082825d0049013600087f9070e1602022c387055201a4245845f04821fc4420403d8132055201dc3af042900c600a888a805b214407f4029802a2552009c73b0165003e155805080171604007800b0f9214e2007c0130076003c0058029006200b405080b6806312b421988690bf202cc4894029801600a4009803b001e018c2198869006221bc01e80b30c0211fc304403d8be211fc2fb4031814a180a009c029001e002c01e80130062033c2f085e5060a23ac058875f0bcd00c63b28421006100f600580708063023403085e48053003c005807100fe005419d8873075a255414582f1052a205429f400f80161f242e6803b005225d4007812d001601140788333050e0c14307860b006213ea01dc00b002500a600580290026150c308809307c603ca009c0150bfd003e0058013001e1f2406785c4801f004c005800f00761f242e2401380160054009897507061fe401e803b0bc617ac2de82a900e900f600989750052002c2f2803b87061fe44ba80e48027003c00580cf0bd9003e009800b007600f400784550bd60f8c2de403d801600ec22a80608077002c00a84550bc5004e005802908aa1792005c0450076004c3e480e9007a002c078804d0ebe021432c86630cce0aac21c404d8f9203c432c8663045e19aa005c03d0076004c074808f12ea04b43e484ad06660a1c026832700b20c0c17582ff00b6003c00584fc80b7246c06b40598e32198a026c0151116106c10d403d8076004c074804d01e20c1425687c9018a00f402d404d8076004c074804d025a0a1c1828975095a1f2401e807b10d2) (q (ReplayFast.packedGroup 4 0x268c028803f02020304001893900ed001e00083a7095a0014005817b003603ec0de87c908f6255c003837f00120f5c001841b00620cb420381a30366088447d805d005e0a8a003c001095a001400587bf01fa1f2423d8389100204641ca80d3017e0a9c0d380070e1e1ea431e40078e1e0192002c00501a61f3c000400581f6070400081bd035a1f3c1124001800206940d081f30025000600e85890002001c0de8005001612140694007800e06f40128001000a002c24281c10f9211ec00a837f082a003a003c1c1033e108423d837d037a00940008005001612140e087c908f6001c08c800c801f001c091801100ce037c0158367001e00e4014401180020dfc23d836f04de00c416f83970472200c17380350091003e3c28054801b0094112800108f6001c091800d111a0e5c01e82d905ce06bc016400d802a0c7413e82d705ca0dbc01a8828800f010c01b839c800b000423d801507020fbc0878043004a005c43c886d05c60c7413e400180d2004c002800b0b72000400a854702c60abc0088387001e061c3b28851063220c4084822510da06540c5800d028a065c25d84d909a6135c257838d004213a2002c0130022000423d80b501be1d94210801f0b0200141bc80fb06fa086c44f803b01da06f40ee887d008a1c8c07b80790081) (ReplayFast.packedGroup 1 0x1d0b12037c0008005001605ec3df80fb03821f2401581bd08f612b400380a102ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14700 : (runProg 6 (evenMask 217) (s14700,get4 s14700 0) p14700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h59 h67 h70 h73 h89 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u58 := (R u59 (R u57 (R u49 Z2895 49) 57) 59)
  have u61 := (R u59 (R u57 (R u49 Z2904 49) 57) 59)
  have u41 := (R u59 (R u57 (R u49 Z2907 49) 57) 59)
  have u16 := (R (R (R (R Z6089 u6 6) u58 58) u70 70) u122 122)
  have u80 := (R (R (R (R Z6090 u6 6) u58 58) u70 70) u122 122)
  have u64 := (R (R (R (R Z6091 u6 6) u58 58) u70 70) u122 122)
  have u128 := (R (R (R (R Z6092 u6 6) u58 58) u70 70) u122 122)
  have u105 := (R (R (R (R (R Z7019 u6 6) u41 41) u58 58) u70 70) u122 122)
  have u125 := (R (R (R (R (R Z7035 u6 6) u58 58) u61 61) u70 70) u122 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s14700 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u96 Z1559 96),(R (R Z3103 u123 123) u128 128),Z7146⟩,⟨(R (R Z534 u3 3) u9 9),Z1871,Z3641,Z7502⟩,⟨Z992,(R Z2188 u122 122),Z6771,Z992⟩,⟨Z1196,(R u113 Z2552 113),(R (R (R (R Z6956 u6 6) u58 58) u70 70) u122 122),Z1196⟩⟩,⟨⟨Z160,(R u96 Z1649 96),(R (R Z3262 u123 123) u128 128),(R (R Z7235 u58 58) u122 122)⟩,⟨(R Z617 u80 80),Z1962,Z3794,Z7592⟩,⟨Z1034,(R u112 Z2281 112),(R (R Z6845 u58 58) u122 122),Z1034⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u113 Z2708 113),(R (R Z7001 u6 6) u70 70),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3388,Z7326⟩,⟨(R (R Z721 u70 70) u80 80),Z2019,Z5088,(R (R Z7657 u58 58) u122 122)⟩,⟨(R Z1093 u81 81),(R u125 Z2341 125),(R (R Z6892 u6 6) u70 70),(R Z1093 u81 81)⟩,⟨(R u89 Z1397 89),Z2780,Z7045,(R u89 Z1397 89)⟩⟩,⟨⟨Z398,Z1846,Z3501,Z7373⟩,⟨(R Z932 u81 81),(R u112 Z2071 112),(R (R Z6719 u6 6) u70 70),Z7759⟩,⟨Z1161,(R u112 Z2432 112),(R (R Z6924 u6 6) u70 70),Z1161⟩,⟨(R u89 Z1498 89),Z2841,Z7108,(R u89 Z1498 89)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1600 96),(R u125 Z3151 125),Z7159⟩,⟨Z557,Z1899,Z3647,Z7527⟩,⟨Z1016,(R u105 Z2219 105),(R (R Z6790 u58 58) u122 122),Z1016⟩,⟨(R u32 Z1221 32),(R Z2574 u122 122),(R (R (R (R Z6968 u6 6) u58 58) u70 70) u122 122),(R u32 Z1221 32)⟩⟩,⟨⟨Z180,(R (R Z1733 u33 33) u50 50),Z3321,Z7260⟩,⟨(R (R Z639 u5 5) u9 9),Z1989,Z3825,(R (R Z7609 u58 58) u122 122)⟩,⟨Z1039,Z2310,Z6852,Z1039⟩,⟨(R u89 Z1335 89),(R u113 Z2719 113),(R (R (R (R Z7006 u6 6) u58 58) u70 70) u122 122),(R u89 Z1335 89)⟩⟩,⟨⟨Z328,(R (R Z1812 u97 97) u115 115),Z3430,Z7335⟩,⟨(R Z771 u80 80),Z2023,Z5289,(R (R Z7664 u58 58) u122 122)⟩,⟨Z1100,(R u112 Z2376 112),(R (R Z6903 u6 6) u70 70),Z1100⟩,⟨(R u32 Z1419 32),Z2787,Z7062,(R u32 Z1419 32)⟩⟩,⟨⟨Z459,Z1851,Z3517,Z7388⟩,⟨(R (R Z957 u3 3) u17 17),(R u105 Z2110 105),(R (R Z6725 u6 6) u70 70),(R (R Z7773 u58 58) u122 122)⟩,⟨Z1178,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z6934 u6 6) u70 70),Z1178⟩,⟨(R u125 (R u89 Z1505 89) 125),Z2885,Z7113,(R u125 (R u89 Z1505 89) 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1604 96),(R u125 (R Z3156 u121 121) 125),(R (R Z7167 u58 58) u122 122)⟩,⟨(R (R Z564 u67 67) u73 73),(R Z1922 u97 97),Z3663,(R (R Z7543 u58 58) u122 122)⟩,⟨Z1021,(R Z2240 u123 123),Z6820,Z1021⟩,⟨(R u96 Z1236 96),(R (R Z2652 u50 50) u51 51),(R (R Z6978 u6 6) u70 70),(R u96 Z1236 96)⟩⟩,⟨⟨(R Z191 u67 67),Z1750,Z3326,(R (R Z7287 u58 58) u122 122)⟩,⟨(R Z665 u73 73),Z2004,Z3861,(R (R Z7627 u58 58) u122 122)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u125 Z2329 125),Z6859,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u89 Z1341 89),(R u113 Z2726 113),(R (R Z7022 u6 6) u70 70),(R u89 Z1341 89)⟩⟩,⟨⟨(R Z348 u67 67),Z1818,Z3452,(R (R Z7340 u58 58) u122 122)⟩,⟨(R Z775 u80 80),Z2029,Z5325,Z7733⟩,⟨Z1134,(R u112 Z2386 112),(R (R Z6909 u6 6) u70 70),Z1134⟩,⟨(R u96 Z1446 96),Z2823,Z7087,(R u96 Z1446 96)⟩⟩,⟨⟨Z502,Z1857,Z3525,Z7425⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2136,Z6738,(R (R Z7805 u58 58) u122 122)⟩,⟨Z1186,(R u112 Z2477 112),(R (R (R (R Z6943 u6 6) u58 58) u70 70) u122 122),Z1186⟩,⟨(R u32 Z1535 32),(R u59 (R u57 Z3002 57) 59),Z7129,(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1643 96),(R (R Z3210 u122 122) u128 128),(R (R Z7212 u58 58) u122 122)⟩,⟨Z593,Z1930,Z3710,Z7572⟩,⟨Z1025,(R u112 Z2274 112),Z6825,Z1025⟩,⟨(R u96 Z1244 96),(R Z2676 u115 115),(R (R Z6995 u6 6) u70 70),(R u96 Z1244 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1761 u97 97),Z3352,Z7315⟩,⟨Z678,Z2013,Z3876,Z7652⟩,⟨Z1082,(R u125 Z2335 125),(R (R Z6885 u6 6) u70 70),Z1082⟩,⟨(R u59 Z1379 59),Z2771,(R (R (R (R Z7031 u6 6) u58 58) u70 70) u122 122),(R u59 Z1379 59)⟩⟩,⟨⟨Z353,Z1828,Z3495,(R (R Z7359 u58 58) u122 122)⟩,⟨(R (R Z907 u17 17) u50 50),(R u112 Z2064 112),Z5563,Z7742⟩,⟨(R Z1146 u70 70),(R u112 Z2428 112),(R (R Z6917 u6 6) u70 70),(R Z1146 u70 70)⟩,⟨(R u96 Z1456 96),(R Z2836 u115 115),Z7098,(R u96 Z1456 96)⟩⟩,⟨⟨(R Z508 u73 73),Z1863,Z3632,Z7491⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u105 Z2166 105),Z6744,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1191,(R u113 Z2507 113),(R (R Z6951 u6 6) u70 70),Z1191⟩,⟨(R u96 Z1549 96),(R u59 (R u57 Z3012 57) 59),(R (R Z7134 u58 58) u122 122),(R u96 Z1549 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1561 96),(R u125 Z3134 125),Z7147⟩,⟨(R (R Z536 u3 3) u9 9),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3642,Z7503⟩,⟨Z993,Z2189,Z6773,Z993⟩,⟨Z1197,(R u113 Z2554 113),(R (R Z6961 u6 6) u70 70),Z1197⟩⟩,⟨⟨(R Z164 u3 3),(R u96 Z1652 96),Z3317,Z7248⟩,⟨Z618,(R Z1974 u70 70),Z3821,Z7593⟩,⟨Z1036,(R u112 Z2285 112),Z6848,Z1036⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u125 (R u113 Z2712 113) 125),(R (R Z7003 u6 6) u70 70),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨Z310,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3417,(R (R Z7329 u58 58) u122 122)⟩,⟨(R (R Z723 u70 70) u80 80),Z2020,Z5208,Z7661⟩,⟨(R Z1094 u81 81),(R u48 Z2352 48),(R (R Z6893 u6 6) u70 70),(R Z1094 u81 81)⟩,⟨(R u89 Z1398 89),Z2783,(R (R Z7050 u58 58) u122 122),(R u89 Z1398 89)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z1847,Z3503,(R (R Z7374 u58 58) u122 122)⟩,⟨(R Z933 u81 81),(R u112 Z2073 112),(R (R Z6721 u6 6) u70 70),Z7770⟩,⟨Z1164,(R u112 Z2433 112),(R (R Z6928 u6 6) u70 70),Z1164⟩,⟨(R u125 (R u89 Z1499 89) 125),(R Z2866 u64 64),Z7109,(R u125 (R u89 Z1499 89) 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1601 96),(R u125 (R Z3152 u121 121) 125),(R (R Z7160 u58 58) u122 122)⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1918 u97 97),Z3649,(R (R Z7528 u58 58) u122 122)⟩,⟨Z1017,(R u105 Z2226 105),Z6810,Z1017⟩,⟨(R u96 Z1229 96),Z2628,(R (R Z6972 u6 6) u70 70),(R u96 Z1229 96)⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1735 u33 33) u50 50),Z3322,Z7261⟩,⟨(R (R Z644 u5 5) u9 9),Z1990,Z3829,Z7618⟩,⟨Z1041,(R u105 Z2326 105),(R (R Z6853 u58 58) u122 122),Z1041⟩,⟨(R u89 Z1336 89),(R u113 Z2720 113),(R (R Z7010 u6 6) u70 70),(R u89 Z1336 89)⟩⟩,⟨⟨Z329,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3433,Z7337⟩,⟨(R Z772 u80 80),Z2024,Z5291,Z7674⟩,⟨Z1102,(R u112 Z2377 112),(R (R Z6905 u6 6) u70 70),Z1102⟩,⟨(R u96 Z1440 96),(R (R Z2810 u51 51) u53 53),Z7063,(R u96 Z1440 96)⟩⟩,⟨⟨(R Z483 u9 9),Z1852,Z3519,(R (R Z7389 u58 58) u122 122)⟩,⟨(R (R Z958 u17 17) u51 51),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R Z6727 u6 6) u70 70),Z7787⟩,⟨Z1180,(R u112 Z2472 112),(R (R Z6936 u6 6) u70 70),Z1180⟩,⟨(R u89 Z1509 89),(R Z2890 u128 128),Z7114,(R u89 Z1509 89)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1605 96),(R u125 (R Z3157 u121 121) 125),Z7176⟩,⟨Z565,(R Z1923 u97 97),Z3665,Z7568⟩,⟨Z1022,(R u48 Z2254 48),Z6821,Z1022⟩,⟨(R u96 Z1238 96),Z2666,(R (R (R (R Z6979 u6 6) u58 58) u70 70) u122 122),(R u96 Z1238 96)⟩⟩,⟨⟨(R Z192 u67 67),Z1755,Z3327,Z7308⟩,⟨(R Z667 u73 73),Z2006,Z3866,Z7643⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u105 Z2332 105),(R (R Z6860 u58 58) u122 122),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1359 u122 122),Z2734,(R (R Z7023 u6 6) u70 70),(R Z1359 u122 122)⟩⟩,⟨⟨(R Z349 u67 67),Z1820,Z3488,Z7354⟩,⟨Z883,(R u48 Z2050 48),Z5332,Z7736⟩,⟨Z1139,(R u112 Z2387 112),(R (R Z6911 u6 6) u70 70),Z1139⟩,⟨(R u96 Z1450 96),Z2833,Z7090,(R u96 Z1450 96)⟩⟩,⟨⟨Z504,Z1858,Z3613,Z7430⟩,⟨Z967,Z2151,Z6740,Z7808⟩,⟨Z1187,(R u112 Z2478 112),(R (R Z6947 u6 6) u70 70),Z1187⟩,⟨(R u96 Z1546 96),(R u59 (R u57 Z3003 57) 59),Z7131,(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 Z1644 96),(R u125 Z3251 125),Z7219⟩,⟨(R Z612 u80 80),Z1951,Z3756,Z7573⟩,⟨Z1027,(R u112 Z2275 112),Z6839,Z1027⟩,⟨(R u96 Z1245 96),(R Z2677 u115 115),(R (R Z6996 u6 6) u70 70),(R u96 Z1245 96)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1762 u97 97),Z3357,Z7316⟩,⟨(R (R Z697 u6 6) u16 16),Z2015,Z4818,Z7654⟩,⟨(R Z1089 u81 81),(R u125 (R u105 Z2338 105) 125),(R (R Z6886 u6 6) u70 70),(R Z1089 u81 81)⟩,⟨(R u59 Z1380 59),Z2776,Z7039,(R u59 Z1380 59)⟩⟩,⟨⟨Z385,Z1832,Z3496,(R (R Z7367 u58 58) u122 122)⟩,⟨(R (R Z908 u17 17) u50 50),(R u112 Z2065 112),(R (R Z6713 u6 6) u70 70),Z7743⟩,⟨(R Z1147 u70 70),(R u112 Z2429 112),(R (R Z6920 u6 6) u70 70),(R Z1147 u70 70)⟩,⟨(R u96 Z1457 96),(R Z2838 u115 115),Z7099,(R u96 Z1457 96)⟩⟩,⟨⟨(R Z509 u73 73),Z1865,Z3633,Z7493⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u105 Z2167 105),(R (R Z6745 u58 58) u122 122),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1193,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R Z6953 u6 6) u70 70),Z1193⟩,⟨(R u96 Z1556 96),(R u59 (R u57 Z3015 57) 59),Z7137,(R u96 Z1556 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R u32 Z1578 32),(R u125 Z3141 125),Z7148⟩,⟨(R (R Z538 u3 3) u9 9),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3644,Z7504⟩,⟨Z999,(R u59 Z2209 59),Z6774,Z999⟩,⟨Z1199,(R u113 Z2555 113),(R (R Z6966 u6 6) u70 70),Z1199⟩⟩,⟨⟨(R Z165 u3 3),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3319,Z7249⟩,⟨Z622,(R Z1976 u70 70),Z3823,(R (R Z7594 u58 58) u122 122)⟩,⟨Z1037,(R u112 Z2286 112),Z6850,Z1037⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u113 Z2714 113),(R (R Z7004 u6 6) u70 70),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3424,Z7333⟩,⟨Z724,Z2021,Z5232,Z7662⟩,⟨Z1095,(R u48 Z2360 48),(R (R Z6897 u6 6) u70 70),Z1095⟩,⟨(R u89 Z1400 89),Z2784,Z7056,(R u89 Z1400 89)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z1848,Z3505,Z7384⟩,⟨(R Z934 u81 81),(R u112 Z2074 112),(R (R Z6722 u6 6) u70 70),Z7771⟩,⟨Z1167,(R u112 Z2434 112),(R (R (R (R Z6929 u6 6) u58 58) u70 70) u122 122),Z1167⟩,⟨(R u89 Z1503 89),Z2869,Z7110,(R u89 Z1503 89)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1602 96),(R u125 (R Z3153 u121 121) 125),Z7163⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1919 u97 97),Z3651,(R (R Z7536 u58 58) u122 122)⟩,⟨Z1018,(R u105 Z2228 105),(R (R Z6815 u58 58) u122 122),Z1018⟩,⟨(R u96 Z1232 96),Z2645,(R (R Z6973 u6 6) u70 70),(R u96 Z1232 96)⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1736 u33 33) u50 50),Z3323,(R (R Z7262 u58 58) u122 122)⟩,⟨Z646,Z1993,Z3830,Z7619⟩,⟨Z1042,(R u125 (R u105 Z2327 105) 125),Z6857,Z1042⟩,⟨(R u89 Z1338 89),(R u125 (R u113 Z2724 113) 125),(R (R Z7012 u6 6) u70 70),(R u89 Z1338 89)⟩⟩,⟨⟨Z330,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3445,Z7338⟩,⟨(R Z773 u80 80),Z2025,Z5320,(R (R Z7675 u58 58) u122 122)⟩,⟨Z1122,(R u112 Z2378 112),(R (R Z6907 u6 6) u70 70),Z1122⟩,⟨(R u96 Z1444 96),(R (R Z2813 u51 51) u53 53),(R (R Z7065 u58 58) u122 122),(R u96 Z1444 96)⟩⟩,⟨⟨Z499,Z1854,Z3521,(R (R Z7392 u58 58) u122 122)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R (R (R Z6728 u6 6) u58 58) u70 70) u122 122),(R (R Z7791 u58 58) u122 122)⟩,⟨Z1181,(R u112 Z2473 112),(R (R Z6937 u6 6) u70 70),Z1181⟩,⟨(R u125 (R u89 Z1510 89) 125),(R Z2891 u128 128),(R (R Z7115 u58 58) u122 122),(R u125 (R u89 Z1510 89) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1606 96),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z7185 u58 58) u122 122)⟩,⟨Z567,Z1924,Z3668,Z7569⟩,⟨Z1023,(R u112 Z2269 112),Z6823,Z1023⟩,⟨(R u96 Z1241 96),Z2667,(R (R Z6992 u6 6) u70 70),(R u96 Z1241 96)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1759 u97 97),Z3328,Z7310⟩,⟨(R Z669 u73 73),Z2009,Z3868,Z7646⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u125 (R u105 Z2333 105) 125),Z6874,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1360,Z2750,(R (R (R (R Z7024 u6 6) u58 58) u70 70) u122 122),Z1360⟩⟩,⟨⟨(R Z351 u67 67),Z1821,Z3489,Z7357⟩,⟨Z895,(R u112 Z2058 112),Z5426,Z7737⟩,⟨(R Z1144 u70 70),(R u112 Z2389 112),(R (R Z6913 u6 6) u70 70),(R Z1144 u70 70)⟩,⟨(R u96 Z1451 96),(R Z2834 u115 115),(R (R Z7092 u58 58) u122 122),(R u96 Z1451 96)⟩⟩,⟨⟨(R Z506 u73 73),Z1859,Z3617,(R (R Z7431 u58 58) u122 122)⟩,⟨(R (R Z983 u67 67) u81 81),(R (R Z2159 u41 41) u58 58),Z6742,(R (R Z7809 u58 58) u122 122)⟩,⟨Z1189,(R u112 Z2481 112),(R (R Z6949 u6 6) u70 70),Z1189⟩,⟨(R u96 Z1547 96),(R u59 Z3006 59),Z7132,(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 Z1645 96),(R u125 Z3252 125),(R (R Z7224 u58 58) u122 122)⟩,⟨(R Z614 u80 80),Z1955,Z3764,(R (R Z7575 u58 58) u122 122)⟩,⟨Z1028,(R u112 Z2279 112),Z6840,Z1028⟩,⟨(R u96 Z1247 96),(R Z2678 u115 115),(R (R Z6997 u6 6) u70 70),(R u96 Z1247 96)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1763 u97 97),Z3384,(R (R Z7317 u58 58) u122 122)⟩,⟨Z716,Z2016,Z4923,Z7655⟩,⟨(R Z1090 u81 81),(R u105 Z2339 105),(R (R Z6887 u6 6) u70 70),(R Z1090 u81 81)⟩,⟨(R u89 Z1388 89),Z2777,Z7041,(R u89 Z1388 89)⟩⟩,⟨⟨Z386,Z1834,Z3498,Z7371⟩,⟨(R Z930 u81 81),(R u112 Z2067 112),(R (R Z6714 u6 6) u70 70),Z7744⟩,⟨Z1148,(R u112 Z2430 112),(R (R Z6922 u6 6) u70 70),Z1148⟩,⟨Z1466,(R Z2839 u115 115),Z7101,Z1466⟩⟩,⟨⟨(R Z510 u73 73),Z1866,Z3635,Z7496⟩,⟨Z989,(R u105 Z2169 105),Z6748,Z989⟩,⟨Z1194,(R u113 Z2549 113),(R (R Z6954 u6 6) u70 70),Z1194⟩,⟨(R u96 Z1557 96),(R (R (R Z3099 u122 122) u123 123) u128 128),Z7141,(R u96 Z1557 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u96 Z1599 96),(R u125 Z3147 125),(R (R Z7149 u58 58) u122 122)⟩,⟨Z548,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3645,Z7508⟩,⟨Z1005,(R u105 Z2217 105),(R (R Z6776 u58 58) u122 122),Z1005⟩,⟨Z1200,(R u113 Z2558 113),(R (R Z6967 u6 6) u70 70),Z1200⟩⟩,⟨⟨Z179,Z1712,Z3320,(R (R Z7254 u58 58) u122 122)⟩,⟨Z634,Z1977,Z3824,Z7608⟩,⟨Z1038,Z2295,Z6851,Z1038⟩,⟨Z1307,(R u125 (R u113 Z2718 113) 125),(R (R Z7005 u6 6) u70 70),Z1307⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1796,Z3427,Z7334⟩,⟨Z735,Z2022,Z5286,Z7663⟩,⟨Z1096,(R u112 Z2375 112),(R (R (R (R Z6898 u6 6) u58 58) u70 70) u122 122),Z1096⟩,⟨(R Z1411 u123 123),Z2786,Z7058,(R Z1411 u123 123)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z1850,Z3506,(R (R Z7385 u58 58) u122 122)⟩,⟨Z936,(R u112 Z2076 112),(R (R Z6723 u6 6) u70 70),Z7772⟩,⟨Z1175,(R u112 Z2436 112),(R (R Z6932 u6 6) u70 70),Z1175⟩,⟨(R u89 Z1504 89),Z2870,Z7112,(R u89 Z1504 89)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1603 96),(R u125 (R Z3154 u121 121) 125),(R (R Z7164 u58 58) u122 122)⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1920 u97 97),Z3661,Z7542⟩,⟨Z1019,(R u105 Z2230 105),Z6819,Z1019⟩,⟨(R u96 Z1235 96),(R (R Z2651 u50 50) u51 51),(R (R Z6974 u6 6) u70 70),(R u96 Z1235 96)⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1737 u33 33) u50 50),Z3325,(R (R Z7269 u58 58) u122 122)⟩,⟨Z652,Z1996,Z3854,(R (R Z7624 u58 58) u122 122)⟩,⟨(R (R Z1063 u5 5) u17 17),(R u105 Z2328 105),Z6858,(R (R Z1063 u5 5) u17 17)⟩,⟨(R u89 Z1339 89),(R u125 (R u113 Z2725 113) 125),(R (R (R (R Z7013 u6 6) u58 58) u70 70) u122 122),(R u89 Z1339 89)⟩⟩,⟨⟨(R Z347 u67 67),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3446,Z7339⟩,⟨(R Z774 u80 80),Z2026,Z5324,Z7678⟩,⟨Z1128,(R u112 Z2385 112),(R (R Z6908 u6 6) u70 70),Z1128⟩,⟨(R u96 Z1445 96),Z2817,Z7085,(R u96 Z1445 96)⟩⟩,⟨⟨Z501,Z1856,Z3524,(R (R Z7420 u58 58) u122 122)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6734,Z7804⟩,⟨Z1184,(R u112 Z2474 112),(R (R Z6940 u6 6) u70 70),Z1184⟩,⟨(R u125 (R u89 Z1511 89) 125),(R Z2892 u128 128),Z7128,(R u125 (R u89 Z1511 89) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u125 Z3193 125),(R (R Z7199 u58 58) u122 122)⟩,⟨(R Z591 u16 16),Z1925,Z3670,Z7570⟩,⟨Z1024,(R u112 Z2273 112),Z6824,Z1024⟩,⟨(R u96 Z1242 96),(R Z2675 u115 115),(R (R Z6993 u6 6) u70 70),(R u96 Z1242 96)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1760 u97 97),Z3339,Z7312⟩,⟨Z677,Z2010,Z3875,Z7648⟩,⟨Z1070,(R u105 Z2334 105),(R (R Z6884 u6 6) u70 70),Z1070⟩,⟨(R u59 Z1370 59),Z2764,(R (R (R (R Z7028 u6 6) u58 58) u70 70) u122 122),(R u59 Z1370 59)⟩⟩,⟨⟨(R Z352 u67 67),Z1822,Z3491,Z7358⟩,⟨(R (R Z906 u17 17) u50 50),(R u112 Z2061 112),Z5562,(R (R Z7738 u58 58) u122 122)⟩,⟨(R Z1145 u70 70),(R u112 Z2390 112),(R (R (R (R Z6914 u6 6) u58 58) u70 70) u122 122),(R Z1145 u70 70)⟩,⟨(R u96 Z1452 96),(R Z2835 u115 115),Z7097,(R u96 Z1452 96)⟩⟩,⟨⟨(R Z507 u73 73),Z1860,Z3619,(R (R Z7465 u58 58) u122 122)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u105 Z2164 105),Z6743,(R (R Z7812 u58 58) u122 122)⟩,⟨Z1190,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6950 u6 6) u70 70),Z1190⟩,⟨(R u96 Z1548 96),(R u59 Z3009 59),Z7133,(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u96 Z1648 96),Z3257,Z7229⟩,⟨(R Z616 u80 80),Z1956,Z3793,Z7589⟩,⟨Z1031,(R u112 Z2280 112),Z6843,Z1031⟩,⟨(R u89 Z1281 89),(R Z2679 u115 115),(R (R (R (R Z6998 u6 6) u58 58) u70 70) u122 122),(R u89 Z1281 89)⟩⟩,⟨⟨(R u65 Z239 65),Z1765,Z3385,Z7324⟩,⟨(R (R Z719 u70 70) u80 80),Z2017,Z5073,Z7656⟩,⟨(R Z1091 u81 81),(R u125 (R u105 Z2340 105) 125),(R (R Z6891 u6 6) u70 70),(R Z1091 u81 81)⟩,⟨(R u89 Z1389 89),Z2778,Z7043,(R u89 Z1389 89)⟩⟩,⟨⟨Z389,Z1845,Z3500,Z7372⟩,⟨(R Z931 u81 81),(R u112 Z2070 112),(R (R Z6717 u6 6) u70 70),(R (R Z7745 u58 58) u122 122)⟩,⟨Z1160,(R u112 Z2431 112),(R (R Z6923 u6 6) u70 70),Z1160⟩,⟨(R u89 Z1497 89),Z2840,(R (R Z7104 u58 58) u122 122),(R u89 Z1497 89)⟩⟩,⟨⟨Z512,Z1870,Z3639,(R (R Z7498 u58 58) u122 122)⟩,⟨Z991,(R u105 Z2171 105),Z6769,Z991⟩,⟨Z1195,(R u113 Z2551 113),(R (R Z6955 u6 6) u70 70),Z1195⟩,⟨(R u96 Z1558 96),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R Z7142 u58 58) u122 122),(R u96 Z1558 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14700 ok14700)
