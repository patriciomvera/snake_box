import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s21930 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 6346391613663047041048) (lf 1597579) (lf 1597579)) (node (lf 135802505322663) (lf 1157562552718147598) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 9003056054142271029322) (lf 8120901719) (lf 8120901719)) (lf 139105067245757)) (node (node (lf 927837190414786698) (lf 9298239969427482083368) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819226783) (lf 141300398391364) (lf 12819226783) (lf 12819226783)) (lf 14967070879) (lf 3309863)) (node (node (lf 12684861595) (lf 8855274924974350483510) (lf 12684861595) (lf 12684861595)) (node (lf 119310502125765) (lf 91268860657676) (lf 119310502125765) (lf 119310502125765)) (lf 8255283307) (lf 3539297)) (node (node (lf 1342104577880981547) (lf 9298276019115222040654) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 122609439695047) (lf 107763280150566) (lf 122609439695047) (lf 122609439695047)) (lf 2023543) (lf 927848737702264884))) (node (node (node (lf 109962438312073) (lf 9371720694350722990108) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622761) (lf 141298384584742) (lf 12416622761) (lf 12416622761)) (lf 14564270233) (lf 9445881521099733975230)) (node (node (lf 7674638256168252850316) (lf 9297996777246626889772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105535) (lf 141300801044554) (lf 2105535) (lf 2105535)) (lf 1827025) (lf 3359031)) (node (node (lf 122608365592719) (lf 9298077849736501100602) (lf 122608365592719) (lf 122608365592719)) (node (lf 8560262142083443753096) (lf 7453376395475658784780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429734148749316948012) (lf 3482023)) (node (node (lf 26941189316623) (lf 9298276037806919712880) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448785) (lf 16509747242) (lf 5436448785) (lf 5436448785)) (lf 1117028513516011702) (lf 6420151563962208682000))) (node (node (node (lf 86321394720907) (lf 7600833264370896437278) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094124077) (lf 111061479538730) (lf 4094124077) (lf 4094124077)) (lf 6241869901) (lf 3449251)) (node (node (lf 14362591384) (lf 8855401020266358947884) (lf 14362591384) (lf 14362591384)) (node (lf 46734412161093) (lf 7305541231908302716936) (lf 46734412161093) (lf 46734412161093)) (lf 1876163) (lf 3293509)) (node (node (lf 125356406571176) (lf 9150503904843137646664) (lf 125356406571176) (lf 125356406571176)) (node (lf 59928820162635) (lf 108861181181966) (lf 59928820162635) (lf 59928820162635)) (lf 16175145169) (lf 3277179)) (node (node (lf 3288670225) (lf 1157533965012746248) (lf 3288670225) (lf 3288670225)) (node (lf 7718264917) (lf 13154222148) (lf 7718264917) (lf 7718264917)) (lf 69827377979507) (lf 9150359758868735950864))) (node (node (node (lf 25840603766799) (lf 8043618178033072422952) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091037) (lf 15570575464) (lf 16980091037) (lf 16980091037)) (lf 16980353229) (lf 3375385)) (node (node (lf 120407194837147) (lf 8855337974269622157364) (lf 120407194837147) (lf 120407194837147)) (node (lf 118211393167559) (lf 134149546344456) (lf 118211393167559) (lf 118211393167559)) (lf 1621361844068098120) (lf 3457357)) (node (node (lf 10920724719606218145800) (lf 9372062992111659581512) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8117504253868195217548) (lf 1261610) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867093) (lf 878287699444989976)) (node (node (lf 1387172460931514421) (lf 1157552656979132428) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1761367) (lf 134155988795496) (lf 1761367) (lf 1761367)) (lf 140204578660539) (lf 9371864802941729341456)))) (node (node (node (node (lf 40133852274697) (lf 7600842268271616311320) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655861) (lf 2105498) (lf 3825655861) (lf 3825655861)) (lf 5973385241) (lf 69827243728959)) (node (node (lf 44531361898509) (lf 9372080988917983051816) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 909835981346619425) (lf 516157) (lf 516157)) (lf 17114587343) (lf 3522857)) (node (node (lf 12684861581) (lf 9150539923744552026166) (lf 12684861581) (lf 12684861581)) (node (lf 114912455614601) (lf 909804095509184524) (lf 114912455614601) (lf 114912455614601)) (lf 8255266859) (lf 3260771)) (node (node (lf 1342130966965370923) (lf 9372026969911710318676) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14966972615) (lf 11140956198) (lf 14966972615) (lf 14966972615)) (lf 66528440148023) (lf 1135014320695902262))) (node (node (node (lf 13624254603) (lf 9150485866255372320796) (lf 13624254603) (lf 13624254603)) (node (lf 16711622825) (lf 1157552658723962918) (lf 16711622825) (lf 16711622825)) (lf 8255168603) (lf 1056889)) (node (node (lf 14295474329) (lf 9150485875051465343020) (lf 14295474329) (lf 14295474329)) (node (lf 2105533) (lf 141302814310504) (lf 2105533) (lf 2105533)) (lf 2105565) (lf 3350935)) (node (node (lf 270365) (lf 9298113878533520130106) (lf 270365) (lf 270365)) (node (lf 1486246156383649867) (lf 909804097791148044) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 17114456239) (lf 3277173)) (node (node (lf 11879702671) (lf 141300398063649) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 1126007667169984554) (lf 14027448525) (lf 14027448525)) (lf 66528440393833) (lf 6346391609265000529936))) (node (node (node (lf 112710479093899) (lf 9150395795362336374814) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094009373) (lf 141303619682346) (lf 4094009373) (lf 4094009373)) (lf 8389369941) (lf 3383707)) (node (node (lf 1253401) (lf 9298140892434703007788) (lf 1253401) (lf 1253401)) (node (lf 178126521466949) (lf 891797397742075912) (lf 178126521466949) (lf 178126521466949)) (lf 133056612303042) (lf 3227975)) (node (node (lf 1368103) (lf 8855392028460266979400) (lf 1368103) (lf 1368103)) (node (lf 59929625469003) (lf 134149948997646) (lf 59929625469003) (lf 59929625469003)) (lf 7986913395) (lf 3416479)) (node (node (lf 11879702697) (lf 1157560353292206088) (lf 11879702697) (lf 11879702697)) (node (lf 745559) (lf 111063962566726) (lf 745559) (lf 745559)) (lf 68727732068411) (lf 7822230214356251344912))) (node (node (node (lf 1216014783430770703) (lf 7527172394363048755240) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228309039) (lf 1319020) (lf 4228309039) (lf 4228309039)) (lf 6376087639) (lf 3490073)) (node (node (lf 120407194820747) (lf 9298077846437966217268) (lf 120407194820747) (lf 120407194820747)) (node (lf 117661570228418) (lf 9002902895471056437256) (lf 117661570228418) (lf 117661570228418)) (lf 132506789388489) (lf 3293523)) (node (node (lf 12416524455) (lf 8855401037858544992332) (lf 12416524455) (lf 12416524455)) (node (lf 990906280989720716) (lf 15570518120) (lf 990906280989720716) (lf 990906280989720716)) (lf 13724936103172250681428) (lf 878304192119652376)) (node (node (lf 16443187381) (lf 1157562552583929868) (lf 16443187381) (lf 16443187381)) (node (lf 7986733143) (lf 16509747308) (lf 7986733143) (lf 7986733143)) (lf 9372081034554964132026) (lf 9372026932528314974224)))) (node (node (node (node (lf 1188989886728962057) (lf 9372026936926361485336) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825639449) (lf 111061009776673) (lf 3825639449) (lf 3825639449)) (lf 14564384981) (lf 14093889002893308837950)) (node (node (lf 82209907429036952849055752) (lf 9150395803058917769260) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 466993) (lf 1044943973859000390) (lf 466993) (lf 466993)) (lf 761945) (lf 3309867)) (node (node (lf 1288081174635479071) (lf 9372080996614564446262) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 128107668906181) (lf 108861046964236) (lf 128107668906181) (lf 128107668906181)) (lf 16846250187) (lf 3211625)) (node (node (lf 59926403964941) (lf 9298239994716249522262) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 1044926380263669798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13798705064518622036022) (lf 918844288233209928))) (node (node (node (lf 909811796654784651) (lf 9298113862040845713436) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 138001394393243) (lf 1157562554328760358) (lf 138001394393243) (lf 138001394393243)) (lf 138003542139035) (lf 2105593)) (node (node (lf 14228357272) (lf 7896125292435443646508) (lf 14228357272) (lf 14228357272)) (node (lf 1450145) (lf 141303619682412) (lf 1450145) (lf 1450145)) (lf 1777825) (lf 3473729)) (node (node (lf 1319069) (lf 9150666026733141884986) (lf 1319069) (lf 1319069)) (node (lf 113813212455051) (lf 10335928334) (lf 113813212455051) (lf 113813212455051)) (lf 139654084542638) (lf 3424633)) (node (node (lf 12819226767) (lf 141304022384673) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 1098989367538040874) (lf 14027432137) (lf 14027432137)) (lf 113643749955258445145505848) (lf 7600770206279531741200))) (node (node (node (lf 112711552868493) (lf 9297978755151535980574) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107373) (lf 17248583748) (lf 12685107373) (lf 12685107373)) (lf 8389369885) (lf 3178765)) (node (node (lf 10330573028833030774792) (lf 9372080991117006307372) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1026937276696404162) (lf 9127149576) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16443547845) (lf 3490121)) (node (node (lf 161631833538599) (lf 9150548940839411433544) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912724082885) (lf 9002893891570336563214) (lf 114912724082885) (lf 114912724082885)) (lf 974963) (lf 3539325)) (node (node (lf 11879686289) (lf 141296639754252) (lf 11879686289) (lf 11879686289)) (node (lf 7852433477) (lf 135253218738246) (lf 7852433477) (lf 7852433477)) (lf 69827243696187) (lf 7600878292670588829712))) (node (node (node (lf 96217938927759) (lf 9371846801737359360040) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341871) (lf 16510099574) (lf 8523341871) (lf 8523341871)) (lf 8523604055) (lf 3473693)) (node (node (lf 981886983818403978) (lf 9150512901047276126260) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 57729259987013) (lf 7231763265011608305676) (lf 57729259987013) (lf 57729259987013)) (lf 132506789159081) (lf 3391835)) (node (node (lf 128104447402121) (lf 9150666036628746534988) (lf 128104447402121) (lf 128104447402121)) (node (lf 43435743043599) (lf 16778477690) (lf 43435743043599) (lf 43435743043599)) (lf 134706483601589) (lf 1135014318682636312)) (node (node (lf 2007221) (lf 141296773971982) (lf 2007221) (lf 2007221)) (node (lf 14564384967) (lf 137455463252086) (lf 14564384967) (lf 14564384967)) (lf 68727732084845) (lf 6346382606463792283672)))) (node (node (node (node (lf 110512261243017) (lf 6346436651858344083484) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639157) (lf 17248239724) (lf 12416639157) (lf 12416639157)) (lf 14564368585) (lf 17114816703)) (node (node (lf 97316511015049) (lf 9371765739143089799212) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564861) (lf 1157560357452955718) (lf 1564861) (lf 1564861)) (lf 729121) (lf 3391797)) (node (node (lf 12819095707) (lf 9298059835337991585850) (lf 12819095707) (lf 12819095707)) (node (lf 7969930299079227113608) (lf 134149814779916) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129722466349) (lf 3285391)) (node (node (lf 103365905588364) (lf 9298239996915272777818) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965263) (lf 13556596778) (lf 7583965263) (lf 7583965263)) (lf 136905775308983) (lf 1144052856904466556))) (node (node (node (lf 42334217707533) (lf 9372080982320913285148) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004373065261210) (lf 2105386) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1126021967399051466) (lf 3252619)) (node (node (lf 14429708441) (lf 9371864818334892130348) (lf 14429708441) (lf 14429708441)) (node (lf 1614019) (lf 1157560360539963508) (lf 1614019) (lf 1614019)) (lf 942187) (lf 3178821)) (node (node (lf 15369347241) (lf 9372062984415078187066) (lf 15369347241) (lf 15369347241)) (node (lf 8634004080183119200394) (lf 91268994875406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722695729) (lf 3187075)) (node (node (lf 7583703087) (lf 88519813185544) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 1126035154961088554) (lf 14027399313) (lf 14027399313)) (lf 9445854497302812229816) (lf 9297870661063897497616))) (node (node (node (lf 918828891648401546) (lf 9298239963929923944478) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685058205) (lf 13557309514) (lf 12685058205) (lf 12685058205)) (lf 14832853149) (lf 3408145)) (node (node (lf 14563877001) (lf 9297978767246163886132) (lf 14563877001) (lf 14563877001)) (node (lf 1468220762757857351) (lf 108860778528776) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 66528037642313) (lf 3244363)) (node (node (lf 12215189671) (lf 9150666034429723279432) (lf 12215189671) (lf 12215189671)) (node (lf 121509793849485) (lf 891803996019802150) (lf 121509793849485) (lf 121509793849485)) (lf 16846348531) (lf 3506559)) (node (node (lf 16174686353) (lf 1157532865769537548) (lf 16174686353) (lf 16174686353)) (node (lf 14832804037) (lf 134153975529546) (lf 14832804037) (lf 14832804037)) (lf 140204713140443) (lf 8855274904083629555728))) (node (node (node (lf 113810124955787) (lf 8855401018067335692328) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819325087) (lf 891820487016497220) (lf 12819325087) (lf 12819325087)) (lf 8523603999) (lf 3408159)) (node (node (lf 1279072873855819788) (lf 9150666023434607001652) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 99135164195684672269221896) (lf 882790198755753996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1080992018976014504) (lf 3440993)) (node (node (lf 15637881001) (lf 9372062994310682837068) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300615) (lf 1098987171065266246) (lf 114912858300615) (lf 114912858300615)) (lf 9298276040563618382004) (lf 1116999920441557020)) (node (node (lf 1396149973103861798) (lf 1157552657113350158) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16577650887) (lf 1126007667170312260) (lf 16577650887) (lf 16577650887)) (lf 114852675792889672658288700) (lf 7526974227183351070744))))) (node (node (node (node (node (lf 1589386) (lf 6420178589958019465240) (lf 1589386) (lf 1589386)) (node (lf 16577454263) (lf 91270270894118) (lf 16577454263) (lf 16577454263)) (node (lf 5973401625) (lf 1126010965705195594) (lf 5973401625) (lf 5973401625)) (lf 1153060609606779068)) (node (node (lf 927837191354318991) (lf 9372026945722454507560) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325167) (lf 1157559257807093828) (lf 17114325167) (lf 17114325167)) (lf 14967038159) (lf 3326247)) (node (node (lf 14832345243) (lf 9371864823832450269238) (lf 14832345243) (lf 14832345243)) (node (lf 128106595147973) (lf 9002758782482003574796) (lf 128106595147973) (lf 128106595147973)) (lf 7315742795) (lf 3162467)) (node (node (lf 10994736881380318609451) (lf 9372081009808703979598) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13893198023) (lf 108862791794726) (lf 13893198023) (lf 13893198023)) (lf 69827109511283) (lf 954870335466537012))) (node (node (node (lf 900812294652559497) (lf 7600842270470639566876) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622745) (lf 11141390374) (lf 12416622745) (lf 12416622745)) (lf 16711884953) (lf 2105473)) (node (node (lf 7674638256168252850312) (lf 9371783753541599313964) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548473) (lf 1157559258209747018) (lf 1548473) (lf 1548473)) (lf 2105567) (lf 3424567)) (node (node (lf 8191210140627843104910) (lf 8855364999165921312826) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 8560181039900245147660) (lf 1663051) (lf 1663051)) (lf 13429788191944845393964) (lf 3506545)) (node (node (lf 25841409253391) (lf 9372063014101892137072) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965257) (lf 16778215466) (lf 7583965257) (lf 7583965257)) (lf 1144050661371592886) (lf 6862873421732043227152))) (node (node (node (lf 95117487743115) (lf 7527082316872943042590) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094124061) (lf 141302814277674) (lf 4094124061) (lf 4094124061)) (lf 8389369947) (lf 3482023)) (node (node (lf 117659959279768) (lf 9150548925446248644652) (lf 117659959279768) (lf 117659959279768)) (node (lf 1459212463857270853) (lf 78074452492296) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1990891) (lf 3342661)) (node (node (lf 15302230184) (lf 9298077857433082495048) (lf 15302230184) (lf 15302230184)) (node (lf 51132458688581) (lf 111060204470286) (lf 51132458688581) (lf 51132458688581)) (lf 16175145137) (lf 3342715)) (node (node (lf 7583703081) (lf 909815644542287880) (lf 7583703081) (lf 7583703081)) (node (lf 745557) (lf 134153572876356) (lf 745557) (lf 745557)) (lf 69827377979483) (lf 9297933711458680799248))) (node (node (node (lf 43432789811215) (lf 8855274917277769089064) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341815) (lf 15570313320) (lf 4228341815) (lf 4228341815)) (lf 14832738461) (lf 3408153)) (node (node (lf 102814874558603) (lf 7822338320538517733428) (lf 102814874558603) (lf 102814874558603)) (node (lf 963883583378350274) (lf 135249057988616) (lf 963883583378350274) (lf 963883583378350274)) (lf 1621361844068098088) (lf 3359055)) (node (node (lf 89464347826477860678582280) (lf 9372081006510169096264) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 936861435992506508) (lf 13154598980) (lf 936861435992506508) (lf 936861435992506508)) (lf 68727597867061) (lf 878288798956634136)) (node (node (lf 169332575797301) (lf 141296640294924) (lf 169332575797301) (lf 169332575797301)) (node (lf 7986683991) (lf 135255500439656) (lf 7986683991) (lf 7986683991)) (lf 9372081034555501134042) (lf 9150539902853831098384)))) (node (node (node (node (lf 40134926016521) (lf 9297969744653746339864) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655849) (lf 141300398768196) (lf 3825655849) (lf 3825655849)) (lf 8120901705) (lf 14093889002893577470046)) (node (node (lf 44531361898505) (lf 7527082324569524437036) (lf 44531361898505) (lf 44531361898505)) (node (lf 516153) (lf 909835987185123398) (lf 516153) (lf 516153)) (lf 14966972575) (lf 3162411)) (node (node (lf 14832607389) (lf 9298113876334496874550) (lf 14832607389) (lf 14832607389)) (node (lf 128106595147913) (lf 1098955282677317644) (lf 128106595147913) (lf 128106595147913)) (lf 7181262891) (lf 3309923)) (node (node (lf 1417261) (lf 9298276022413756923988) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 134151559610406) (lf 122609439662223) (lf 122609439662223)) (lf 69826975260759) (lf 1144021519950659638))) (node (node (node (lf 10403045515) (lf 7822338307344378200092) (lf 10403045515) (lf 10403045515)) (node (lf 16711622809) (lf 141298385125414) (lf 16711622809) (lf 16711622809)) (lf 8255135819) (lf 1056881)) (node (node (lf 14295670937) (lf 9298059827641410191404) (lf 14295670937) (lf 14295670937)) (node (lf 1515697) (lf 1157559260223012968) (lf 1515697) (lf 1515697)) (lf 1810593) (lf 3375425)) (node (node (lf 270361) (lf 8855401027962940342330) (lf 270361) (lf 270361)) (node (lf 1486246157188956235) (lf 9002920912068589207564) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 139654084772046) (lf 3211639)) (node (node (lf 105015105872015) (lf 141300800765985) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 909835981346619434) (lf 14027448521) (lf 14027448521)) (lf 66528306077753) (lf 6641539514444890226704))) (node (node (node (lf 112711552835723) (lf 9297969747952281223198) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107757) (lf 141303753916458) (lf 8389107757) (lf 8389107757)) (lf 6241820701) (lf 3178761)) (node (node (lf 1261056276323049480) (lf 9371927868729675431980) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 117111747322053) (lf 1044919785072951304) (lf 117111747322053) (lf 117111747322053)) (lf 16443580645) (lf 3293511)) (node (node (lf 30239724216359) (lf 9150539933640156676168) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 135249460641806) (lf 59928551710733) (lf 59928551710733)) (lf 8255348851) (lf 3441021)) (node (node (lf 11879702673) (lf 141297580081164) (lf 11879702673) (lf 11879702673)) (node (lf 942171) (lf 127556637229126) (lf 942171) (lf 942171)) (lf 68727732002875) (lf 8855247882485865283600))) (node (node (node (lf 87420906365067) (lf 7822320299542938452008) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228309023) (lf 1056876) (lf 4228309023) (lf 4228309023)) (lf 6376087631) (lf 3522841)) (node (node (lf 837756402579759242) (lf 9371864822732938641460) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1646665) (lf 909801898767892488) (lf 1646665) (lf 1646665)) (lf 136904835899593) (lf 3391829)) (node (node (lf 11342766217) (lf 8855419052257054507084) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 1261676) (lf 1695823) (lf 1695823)) (lf 13724936103172250681396) (lf 918841536568459288)) (node (node (lf 16443187381) (lf 88521021964302) (lf 16443187381) (lf 16443187381)) (node (lf 7986667591) (lf 16778215532) (lf 7986667591) (lf 7986667591)) (lf 9298289549712696230074) (lf 9298275985030361579536)))) (node (node (node (node (lf 92919001391241) (lf 9372080980121890029592) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 111061480194122) (lf 8120639541) (lf 8120639541)) (lf 14564384969) (lf 17114816759)) (node (node (lf 79724190736521) (lf 9297969755648862617644) (lf 79724190736521) (lf 79724190736521)) (node (lf 466977) (lf 1157552660871446598) (lf 466977) (lf 466977)) (lf 761937) (lf 3326251)) (node (node (lf 10551960982613844549646) (lf 7527172404258653405242) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 119310502109321) (lf 111060070252556) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930667) (lf 3309929)) (node (node (lf 11068532865974057410572) (lf 9372026971011221946454) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1712209) (lf 1107976775717978150) (lf 1712209) (lf 1712209)) (lf 13798732086116386258998) (lf 1080973874818842696))) (node (node (node (lf 1155085) (lf 8855419025868775440412) (lf 1155085) (lf 1155085)) (node (lf 138001528610971) (lf 344097) (lf 138001528610971) (lf 138001528610971)) (lf 138003676356811) (lf 2105585)) (node (node (lf 14228553880) (lf 8043699245025388494892) (lf 14228553880) (lf 14228553880)) (node (lf 2105521) (lf 141303753916524) (lf 2105521) (lf 2105521)) (lf 2105553) (lf 3506497)) (node (node (lf 1319065) (lf 9298239979323086733370) (lf 1319065) (lf 1319065)) (node (lf 120410416439435) (lf 882790198889971726) (lf 120410416439435) (lf 120410416439435)) (lf 139653681889454) (lf 3449251)) (node (node (lf 855780697969049742) (lf 725156514947497992) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 1126010965704917034) (lf 16174948557) (lf 16174948557)) (lf 113643749955257345633878072) (lf 7822131135164449013776))) (node (node (node (lf 112711552966797) (lf 8855274911780210950174) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107357) (lf 13288874054) (lf 12685107357) (lf 12685107357)) (lf 14832853205) (lf 3211535)) (node (node (lf 1253513) (lf 8855274920576303972398) (lf 1253513) (lf 1253513)) (node (lf 1026937276964839618) (lf 909801896485928968) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2007269) (lf 3539273)) (node (node (lf 100617059377319) (lf 9371909869724328706120) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082829) (lf 8560181040999756775438) (lf 114912724082829) (lf 114912724082829)) (lf 1007731) (lf 3359103)) (node (node (lf 16174686381) (lf 10805673996) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230532) (lf 137452242026566) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 69827243630651) (lf 9150404794865009737744))) (node (node (node (lf 113810124972175) (lf 9298077839840896450600) (lf 113810124972175) (lf 113810124972175)) (node (lf 8523341855) (lf 17248993398) (lf 8523341855) (lf 8523341855)) (lf 6376054815) (lf 3490077)) (node (node (lf 981886983952621706) (lf 9298086853637220974644) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 40136939708425) (lf 8559928838321111941132) (lf 40136939708425) (lf 40136939708425)) (lf 136904835670185) (lf 3318163)) (node (node (lf 11879653513) (lf 9298239989218691383372) (lf 11879653513) (lf 11879653513)) (node (lf 12322848423588720623686) (lf 891820488694218820) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 136905641205941) (lf 878300893853155356)) (node (node (lf 1499191) (lf 10805690382) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 7453376426261984362564) (lf 135804653068487) (lf 135804653068487)) (lf 68727732019293) (lf 6420169582758764707864)))) (node (node (node (node (lf 92369178460297) (lf 6715389547731715719196) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639145) (lf 141303619993716) (lf 12416639145) (lf 12416639145)) (lf 16711885013) (lf 140204578693311)) (node (node (lf 97316510998665) (lf 7527109346167288709164) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564857) (lf 1157562556476244038) (lf 1564857) (lf 1564857)) (lf 106390194915959185433296928) (lf 3424565)) (node (node (lf 105014032031887) (lf 9371846811632964010042) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560226109437932765320) (lf 137448349712396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68726792233005) (lf 3375473)) (node (node (lf 1433647) (lf 9298276025712291807322) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 15570108458) (lf 5436465169) (lf 5436465169)) (lf 140204310192311) (lf 5756068777307456864272))) (node (node (node (lf 42334217805837) (lf 6641602572536254922782) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004373065261210) (lf 141300398063658) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 999920078253801626) (lf 3318163)) (node (node (lf 14429905049) (lf 9150539918246993887276) (lf 14429905049) (lf 14429905049)) (node (lf 1630403) (lf 1157562559563251828) (lf 1630403) (lf 1630403)) (lf 23757471850) (lf 3195205)) (node (node (lf 15369412777) (lf 9372080998813587701818) (lf 15369412777) (lf 15369412777)) (node (lf 8634058123378647646346) (lf 7231871352502177021966) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 13577380161132188794928) (lf 3195259)) (node (node (lf 3288703017) (lf 10805641224) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 108864805060676) (lf 16174948497) (lf 16174948497)) (lf 9445854497302006923448) (lf 6715389541134645952528))) (node (node (node (lf 918828892453707914) (lf 9372026940224896368670) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16980091061) (lf 13557047370) (lf 16980091061) (lf 16980091061)) (lf 14832804045) (lf 3440913)) (node (node (lf 14563877001) (lf 8855274923874838855732) (lf 14563877001) (lf 14563877001)) (node (lf 179225630408775) (lf 111059801817096) (lf 179225630408775) (lf 179225630408775)) (lf 66528037642281) (lf 3260747)) (node (node (lf 12215238823) (lf 9298239987019668127816) (lf 12215238823) (lf 12215238823)) (node (lf 114912724033677) (lf 909818394529316902) (lf 114912724033677) (lf 114912724033677)) (lf 137455464251635) (lf 3539327)) (node (node (lf 1482805) (lf 891801246301208588) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 135253487173706) (lf 16443482325) (lf 16443482325)) (lf 140204578857179) (lf 9150422809263519252496))) (node (node (node (lf 113811198697611) (lf 9150548923247225389096) (lf 113811198697611) (lf 113811198697611)) (node (lf 12819292335) (lf 1157533969039278148) (lf 12819292335) (lf 12819292335)) (lf 14967070935) (lf 3490079)) (node (node (lf 1279072875734892573) (lf 9372026952319524274228) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 99135754527527676485877768) (lf 891797398010511372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1117020815994978472) (lf 3473761)) (node (node (lf 15637749897) (lf 9372081008709192351820) (lf 15637749897) (lf 15637749897)) (node (lf 14027448523) (lf 11140415526) (lf 14027448523) (lf 14027448523)) (lf 9150688575524852891828) (lf 981891931754414110)) (node (node (lf 12416639143) (lf 141296774512654) (lf 12416639143) (lf 12416639143)) (node (lf 1108007568621101254) (lf 909835983628353606) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 114852675792889672121417788) (lf 7600761203478323494936))))) (node (node (node (node (node (lf 1122313) (lf 6862900447727854010392) (lf 1122313) (lf 1122313)) (node (lf 16577388711) (lf 17248239658) (lf 16577388711) (lf 16577388711)) (lf 5973385289) (lf 1153060609204125884)) (node (node (lf 927837191354310794) (lf 9298275998224501112872) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 17114325151) (lf 1157560357318737988) (lf 17114325151) (lf 17114325151)) (lf 17114587351) (lf 3424553)) (node (node (lf 103914386186381) (lf 8855364996966898057270) (lf 103914386186381) (lf 103914386186381)) (node (lf 110514274869385) (lf 9395585036) (lf 110514274869385) (lf 110514274869385)) (lf 7315742763) (lf 3195235)) (node (node (lf 1342130966160048171) (lf 9150666041026793046100) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14966972619) (lf 111061815083046) (lf 14966972619) (lf 14966972619)) (lf 69827109511255) (lf 1080971125033140276))) (node (node (node (lf 9597722763) (lf 9297969746852769595420) (lf 9597722763) (lf 9597722763)) (node (lf 16711622837) (lf 891803996489564198) (lf 16711622837) (lf 16711622837)) (lf 1794139) (lf 1056895)) (node (node (lf 7674638256168252833928) (lf 7527172396562072010796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548465) (lf 1157560357721391178) (lf 1548465) (lf 1548465)) (lf 1826977) (lf 3359035)) (node (node (lf 1318945) (lf 8855392020763685584954) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 9002902897670079692812) (lf 50033081294923) (lf 50033081294923)) (lf 17114734767) (lf 3539313)) (node (node (lf 97318524477583) (lf 9372081028500401651824) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 909834881834975274) (lf 5436416017) (lf 5436416017)) (lf 1144050111280234678) (lf 7600743184681767469072))) (node (node (node (lf 112709673787531) (lf 7822230222052832739358) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107771) (lf 10805411882) (lf 8389107771) (lf 8389107771)) (lf 6241869853) (lf 3514795)) (node (node (lf 14362787992) (lf 9298122878036193493036) (lf 14362787992) (lf 14362787992)) (node (lf 178125984563269) (lf 10335879176) (lf 178125984563269) (lf 178125984563269)) (lf 1925315) (lf 3162439)) (node (node (lf 15302295720) (lf 9371864833728054919240) (lf 15302295720) (lf 15302295720)) (node (lf 59928551710789) (lf 127552879132686) (lf 59928551710789) (lf 59928551710789)) (lf 1153054011328954544) (lf 3375485)) (node (node (lf 7583703057) (lf 1157552656710696968) (lf 7583703057) (lf 7583703057)) (node (lf 942165) (lf 135253084520516) (lf 942165) (lf 942165)) (lf 69827377979451) (lf 9371720687753653223440))) (node (node (node (lf 43433863553039) (lf 9297996775047603634216) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341791) (lf 17248878696) (lf 4228341791) (lf 4228341791)) (lf 16980353181) (lf 3424537)) (node (node (lf 120407060603019) (lf 8855355988668131672116) (lf 120407060603019) (lf 120407060603019)) (node (lf 113263121064130) (lf 137448081276936) (lf 113263121064130) (lf 113263121064130)) (lf 1621357445551554600) (lf 3162451)) (node (node (lf 10920940896786848227336) (lf 9298113888429124780108) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 990906280989769868) (lf 13288816710) (lf 990906280989769868) (lf 990906280989769868)) (lf 66528305913909) (lf 878296495538143256)) (node (node (lf 1387172460931514421) (lf 1157559254048997388) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 65426915254343) (lf 137454523727976) (lf 65426915254343) (lf 65426915254343)) (lf 9372081034555501134010) (lf 9298113855443775946768)))) (node (node (node (node (lf 40134926082057) (lf 8855274908481676066840) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639543) (lf 108862456938566) (lf 8120639543) (lf 8120639543)) (lf 5973286937) (lf 115457138711704186634616894)) (node (node (lf 82209907429036952849072140) (lf 7600869300864496861228) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516145) (lf 1157536168196784198) (lf 516145) (lf 516145)) (lf 17114587295) (lf 3195179)) (node (node (lf 8117414157133615939724) (lf 9372026953419035902006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128107132035269) (lf 1125976880844193804) (lf 128107132035269) (lf 128107132035269)) (lf 2056427) (lf 3342691)) (node (node (lf 59926672416811) (lf 9372081013107238862932) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893165199) (lf 135251071254566) (lf 13893165199) (lf 13893165199)) (lf 69826975031351) (lf 1080971125435793466))) (node (node (node (lf 13624270987) (lf 9298077833243826683932) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 1157559255793827878) (lf 1531963) (lf 1531963)) (lf 12765696389844770185290) (lf 2105599)) (node (node (lf 14295670941) (lf 9371846803936382615596) (lf 14295670941) (lf 14295670941)) (node (lf 1515681) (lf 1157560359734657128) (lf 1515681) (lf 1515681)) (lf 1777873) (lf 3408193)) (node (node (lf 270353) (lf 8855419042361449857082) (lf 270353) (lf 270353)) (node (lf 1486246157188972619) (lf 1125976880844734476) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 139654084772014) (lf 3252619)) (node (node (lf 12819226791) (lf 17247862817) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 1044946171204288554) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445950943288) (lf 6715326490739862650896))) (node (node (node (lf 95118293082253) (lf 7527091324072197799966) (lf 95118293082253) (lf 95118293082253)) (node (lf 8389107741) (lf 141304022384682) (lf 8389107741) (lf 8389107741)) (lf 8389369933) (lf 3211529)) (node (node (lf 1261056277933719577) (lf 9372026947921477763116) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 954875284611965122) (lf 747672307753074696) (lf 954875284611965122) (lf 954875284611965122)) (lf 15638241477) (lf 3342663)) (node (node (lf 161631296618535) (lf 9298113886230101524552) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928551661581) (lf 137448483930126) (lf 59928551661581) (lf 59928551661581)) (lf 958579) (lf 3473789)) (node (node (lf 16174686383) (lf 747686058225090572) (lf 16174686383) (lf 16174686383)) (node (lf 1522279352254513236) (lf 13288439878) (lf 1522279352254513236) (lf 1522279352254513236)) (lf 68727731871803) (lf 9150395787665754980368))) (node (node (node (lf 96216999387275) (lf 7896107275837910876200) (lf 96216999387275) (lf 96216999387275)) (node (lf 8523341879) (lf 2105452) (lf 8523341879) (lf 8523341879)) (lf 8523604059) (lf 3391773)) (node (node (lf 981871590655615114) (lf 7822347327737772490804) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 44535120453701) (lf 6124958620587021942796) (lf 44535120453701) (lf 44535120453701)) (lf 128108474212521) (lf 3424597)) (node (node (lf 15637749927) (lf 9150566957436944203852) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 16375824500) (lf 44535523139599) (lf 44535523139599)) (lf 13724918087124272185396) (lf 927848735823216664)) (node (node (lf 1548469) (lf 747686058359308302) (lf 1548469) (lf 1548469)) (node (lf 65427317907527) (lf 135256305746036) (lf 65427317907527) (lf 65427317907527)) (lf 9372076526007534436538) (lf 9372080975723843518480)))) (node (node (node (node (lf 110511187435657) (lf 6346391615862070296604) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639529) (lf 141300801421386) (lf 8120639529) (lf 8120639529)) (lf 16711885015) (lf 140204578889951)) (node (node (lf 97316511015053) (lf 7600878308063751618604) (lf 97316511015053) (lf 97316511015053)) (node (lf 401441) (lf 141300532609094) (lf 401441) (lf 401441)) (lf 761889) (lf 3391789)) (node (node (lf 10551960982613844549646) (lf 8043681238323460374586) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128106595131529) (lf 127552744914956) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930637) (lf 3178861)) (node (node (lf 11879686285) (lf 9372081014206750490710) (lf 11879686285) (lf 11879686285)) (node (lf 5436465229) (lf 13153894442) (lf 5436465229) (lf 5436465229)) (lf 140204444672215) (lf 981897981551394894))) (node (node (node (lf 24740957921293) (lf 9298239962830412316700) (lf 24740957921293) (lf 24740957921293)) (node (lf 104466222637210) (lf 1318954) (lf 104466222637210) (lf 104466222637210)) (lf 138003676356763) (lf 3187075)) (node (node (lf 14228553884) (lf 9150503889449974857772) (lf 14228553884) (lf 14228553884)) (node (lf 2105505) (lf 137447141638177) (lf 2105505) (lf 2105505)) (lf 1712289) (lf 3522881)) (node (node (lf 1319057) (lf 9372026955618059157562) (lf 1319057) (lf 1319057)) (node (lf 8634058124478226456770) (lf 1044919785475604494) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1974385) (lf 3506553)) (node (node (lf 1450033) (lf 1157502079175065608) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 137447141638186) (lf 14027432081) (lf 14027432081)) (lf 136905775554793) (lf 8043492064049366286352))) (node (node (node (lf 774704907479523466) (lf 9297996769550045495326) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16980091067) (lf 17248600134) (lf 16980091067) (lf 16980091067)) (lf 14832853197) (lf 3244303)) (node (node (lf 1515673) (lf 9298077843139431333934) (lf 1515673) (lf 1515673)) (node (lf 1630279) (lf 1044909887320309768) (lf 1630279) (lf 1630279)) (lf 1876165) (lf 3162443)) (node (node (lf 100067236446375) (lf 9298140907827865796680) (lf 100067236446375) (lf 100067236446375)) (node (lf 121509793849541) (lf 11141333030) (lf 121509793849541) (lf 121509793849541)) (lf 16577896691) (lf 3383707)) (node (node (lf 11879653521) (lf 17248124940) (lf 11879653521) (lf 11879653521)) (node (lf 14564368581) (lf 127556905664586) (lf 14564368581) (lf 14564368581)) (lf 69827243499579) (lf 7527109330774125920272))) (node (node (node (lf 113811198713999) (lf 9371864816135868874792) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325111) (lf 17249026170) (lf 12819325111) (lf 12819325111)) (lf 8523604047) (lf 3522845)) (node (node (lf 1286173) (lf 8855392017465150701620) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 9002650696090946486284) (lf 57729259986953) (lf 57729259986953)) (lf 1117024664621449416) (lf 3375457)) (node (node (lf 15637815465) (lf 9372026965513663807564) (lf 15637815465) (lf 15637815465)) (node (lf 12322848423588720623630) (lf 1044942876025094212) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 9298276040563618513108) (lf 878301993364799516)) (node (node (lf 65424767508519) (lf 1157532865903755278) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038151) (lf 8560181070686570725444) (lf 14967038151) (lf 14967038151)) (lf 68727732019261) (lf 6862891440528599253016)))) (node (node (node (node (lf 109961364504713) (lf 6862963500321660567580) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639129) (lf 141304022646906) (lf 12416639129) (lf 12416639129)) (lf 14564368537) (lf 17114783967)) (node (node (lf 6493974569610265067656) (lf 8043618180232095678508) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1564849) (lf 1157552661139882058) (lf 1564849) (lf 1564849)) (lf 1827037) (lf 3473717)) (node (node (lf 122606218076303) (lf 8043699252721969889338) (lf 122606218076303) (lf 122606218076303)) (node (lf 8560262138234951729288) (lf 7305793435686459179020) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13429788193594314408012) (lf 3408241)) (node (node (lf 26941189349415) (lf 9372063002007264231514) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448841) (lf 884778) (lf 5436448841) (lf 5436448841)) (lf 1144050661371822294) (lf 5829855753602429288464))) (node (node (node (lf 1207006484530069517) (lf 6862963501421172195358) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1548349) (lf 108862456250410) (lf 1548349) (lf 1548349)) (lf 1126021967399051418) (lf 3350935)) (node (node (lf 14429905055) (lf 9298113870836938735660) (lf 14429905055) (lf 14429905055)) (node (lf 1663171) (lf 1157562559697469558) (lf 1663171) (lf 1663171)) (lf 1925349) (lf 3227973)) (node (node (lf 15369412781) (lf 7600977402648716738632) (lf 15369412781) (lf 15369412781)) (node (lf 8634058124478159274122) (lf 9529802766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13577380161131920359472) (lf 3219847)) (node (node (lf 3288702993) (lf 17248092168) (lf 3288702993) (lf 3288702993)) (node (lf 6107619413) (lf 111063828348996) (lf 6107619413) (lf 6107619413)) (lf 9445854496202495295672) (lf 6862963493724590800912))) (node (node (node (lf 918828892453732493) (lf 9372080983420424912926) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12684992669) (lf 17248632906) (lf 12684992669) (lf 12684992669)) (lf 16980353237) (lf 3457297)) (node (node (lf 87421711769739) (lf 9297996781644673400884) (lf 87421711769739) (lf 87421711769739)) (node (lf 179226167279687) (lf 127552476479496) (lf 179226167279687) (lf 179226167279687)) (lf 62129453998121) (lf 3293515)) (node (node (lf 1384489) (lf 9372026963314640552008) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 1044926383350677542) (lf 121509793800333) (lf 121509793800333)) (lf 2007157) (lf 878285499884830736)) (node (node (lf 169328817668149) (lf 1157533965281181708) (lf 169328817668149) (lf 169328817668149)) (node (lf 16443416773) (lf 137452510462026) (lf 16443416773) (lf 16443416773)) (lf 140204578857147) (lf 7527172381168909221904))) (node (node (node (lf 783713206245908618) (lf 9298140890235679752232) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819292319) (lf 1157536168062566468) (lf 12819292319) (lf 12819292319)) (lf 14967070927) (lf 3162407)) (node (node (lf 10478164998020239958028) (lf 9298276004821570879540) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 99135754527527676485861384) (lf 1044919785341386764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1117024664621220008) (lf 3490145)) (node (node (lf 8560118009301034123400) (lf 9150539936938691559502) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448519) (lf 882796790993469478) (lf 14027448519) (lf 14027448519)) (lf 9298262528114529304756) (lf 878300894926897196)) (node (node (lf 16577405111) (lf 1157559254183215118) (lf 16577405111) (lf 16577405111)) (node (lf 1777753) (lf 9002920943954426413126) (lf 1777753) (lf 1777753)) (lf 114852675792886373586534460) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 22541666230281) (lf 7600770210677578252312) (lf 22541666230281) (lf 22541666230281)) (node (lf 1107989974287311014) (lf 1319066) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8120901717) (lf 2089087)) (node (node (lf 9346855575561) (lf 9372062974519473537064) (lf 9346855575561) (lf 9346855575561)) (node (lf 9371806279240076607646) (lf 1157562556342026308) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 14967038111) (lf 3457321)) (node (node (lf 121506572230797) (lf 9298086854736732602422) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107132035271) (lf 882782497342308364) (lf 128107132035271) (lf 128107132035271)) (lf 8255266891) (lf 3228003)) (node (node (lf 1342130966965354539) (lf 9298239993616737894484) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 13893197967) (lf 127554489745446) (lf 13893197967) (lf 13893197967)) (lf 69827109511223) (lf 1135014320561684532))) (node (node (node (lf 10403029131) (lf 7527109337371195686940) (lf 10403029131) (lf 10403029131)) (node (lf 12416524441) (lf 909818394999078950) (lf 12416524441) (lf 12416524441)) (lf 6241869899) (lf 1056893)) (node (node (lf 12147990681) (lf 8855337969871575646252) (lf 12147990681) (lf 12147990681)) (node (lf 1548449) (lf 1157562556744679498) (lf 1548449) (lf 1548449)) (lf 1810641) (lf 3391803)) (node (node (lf 270367) (lf 9150539925943575281722) (lf 270367) (lf 270367)) (node (lf 12175328519692063703115) (lf 8560199054298754662412) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 17114685647) (lf 3178869)) (node (node (lf 11879702695) (lf 9372081032898448162936) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 107759387836458) (lf 7583965201) (lf 7583965201)) (lf 2039929) (lf 9371648630159615164432))) (node (node (node (lf 95118293049483) (lf 8855247890182446678046) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389107765) (lf 17247862826) (lf 8389107765) (lf 8389107765)) (lf 6241820749) (lf 3547567)) (node (node (lf 14362787998) (lf 9371909854331165917228) (lf 14362787998) (lf 14362787998)) (node (lf 178126521434181) (lf 882790198487318536) (lf 178126521434181) (lf 178126521434181)) (lf 1990851) (lf 3211591)) (node (node (lf 15302295724) (lf 7896161336625625464904) (lf 15302295724) (lf 15302295724)) (node (lf 42336231399437) (lf 9530343438) (lf 42336231399437) (lf 42336231399437)) (lf 1990771) (lf 3391869)) (node (node (lf 11879702701) (lf 1157559253780561928) (lf 11879702701) (lf 11879702701)) (node (lf 7718264919) (lf 137452107808836) (lf 7718264919) (lf 7718264919)) (lf 68727732068443) (lf 7600842263873569800208))) (node (node (node (lf 1216014783430656015) (lf 9371783751342576058408) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8523341883) (lf 884769) (lf 8523341883) (lf 8523341883)) (lf 1826911) (lf 3473689)) (node (node (lf 102815008776331) (lf 9150503893848021368884) (lf 102815008776331) (lf 102815008776331)) (node (lf 117661167575234) (lf 7453376393276635529224) (lf 117661167575234) (lf 117661167575234)) (lf 1621361843598065704) (lf 3277139)) (node (node (lf 11879653543) (lf 9371900864724097204300) (lf 11879653543) (lf 11879653543)) (node (lf 990904631520952460) (lf 13557252170) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727329169461) (lf 878297595049787416)) (node (node (lf 1515701) (lf 1157560353560641548) (lf 1515701) (lf 1515701)) (node (lf 6376054855) (lf 16375513196) (lf 6376054855) (lf 6376054855)) (lf 9372081034555501002938) (lf 9150666003643397701648)))) (node (node (node (node (lf 1188989886728896521) (lf 9371864807339775852568) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825639465) (lf 141300532985926) (lf 3825639465) (lf 3825639465)) (lf 8120901657) (lf 14093889002893577273406)) (node (node (lf 82209907429036952849072136) (lf 7822230229749414133804) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 499745) (lf 1044943972181000225) (lf 499745) (lf 499745)) (lf 778273) (lf 3244331)) (node (node (lf 1288081172622204942) (lf 9298276005921082507318) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 114912455598217) (lf 107761535320076) (lf 114912455598217) (lf 114912455598217)) (lf 1925323) (lf 3178857)) (node (node (lf 59927477723179) (lf 9150666042126304673878) (lf 59927477723179) (lf 59927477723179)) (node (lf 14966972559) (lf 137450094542886) (lf 14966972559) (lf 14966972559)) (lf 13798732086666477846614) (lf 1135014320964337722))) (node (node (node (lf 13624369291) (lf 9371864809538799108124) (lf 13624369291) (lf 13624369291)) (node (lf 1414197357364871227) (lf 1157560355305472038) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 138003542139083) (lf 2105597)) (node (node (lf 12080873624) (lf 7600977387255553949740) (lf 12080873624) (lf 12080873624)) (node (lf 2105529) (lf 1157562558757945448) (lf 2105529) (lf 2105529)) (lf 2105561) (lf 3440961)) (node (node (lf 1319071) (lf 9150566947541339553850) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 9224470992137856385036) (lf 120410416455883) (lf 120410416455883)) (lf 131957100495022) (lf 3408249)) (node (node (lf 11745419407) (lf 141303619682337) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 111057922768938) (lf 14027448465) (lf 14027448465)) (lf 113643749955258445950812216) (lf 6862900443329807499280))) (node (node (node (lf 112710479126669) (lf 7822239229252087496734) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685107381) (lf 13154656324) (lf 12685107381) (lf 12685107381)) (lf 6241755165) (lf 3326217)) (node (node (lf 10330573028833030774792) (lf 9298276000423524368428) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1026932878649893058) (lf 91268592222216) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1908965) (lf 3457353)) (node (node (lf 161631833489447) (lf 8855401035659521736776) (lf 161631833489447) (lf 161631833489447)) (node (lf 100344827939109294114897932) (lf 7305793436785970806798) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8255365235) (lf 3506557)) (node (node (lf 11879686313) (lf 1157516373094875148) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 134153707094086) (lf 1744981) (lf 1744981)) (lf 69827243696219) (lf 9297969740255699828752))) (node (node (node (lf 113809185431691) (lf 9298059825442386935848) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228243487) (lf 17248977012) (lf 4228243487) (lf 4228243487)) (lf 6376054863) (lf 3440925)) (node (node (lf 981886983952629915) (lf 8855364995867386429492) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 48933166964805) (lf 78074720927756) (lf 48933166964805) (lf 48933166964805)) (lf 136905372803241) (lf 3359063)) (node (node (lf 128104984289447) (lf 9298140910026889052236) (lf 128104984289447) (lf 128104984289447)) (node (lf 52232104534087) (lf 16510042230) (lf 52232104534087) (lf 52232104534087)) (lf 13724936101522781667380) (lf 981891931351760920)) (node (node (lf 16443220149) (lf 88520215838734) (lf 16443220149) (lf 16443220149)) (node (lf 12618104422856315822150) (lf 137455329034356) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 2072701) (lf 5829873772398985314328)))) (node (node (node (node (lf 110512261177481) (lf 7600770212876601507868) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639513) (lf 141302814687336) (lf 8120639513) (lf 8120639513)) (lf 14564384921) (lf 17114816735)) (node (node (lf 114908697059469) (lf 7896026213243641315372) (lf 114908697059469) (lf 114908697059469)) (node (lf 96718788214909369626001440) (lf 1157559257941311558) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 729169) (lf 3375413)) (node (node (lf 10671579279) (lf 8855337977568157040698) (lf 10671579279) (lf 10671579279)) (node (lf 8560262142083443769540) (lf 9396125708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68727060930605) (lf 3244397)) (node (node (lf 12684992653) (lf 9150666044325327929434) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 13288128554) (lf 5436465225) (lf 5436465225)) (lf 140204444672183) (lf 1144046259834699888))) (node (node (node (lf 42333143965709) (lf 9372026939125384740892) (lf 42333143965709) (lf 42333143965709)) (node (lf 137451705696443) (lf 1056810) (lf 137451705696443) (lf 137451705696443)) (lf 138003407790235) (lf 3219847)) (node (node (lf 12282224793) (lf 9298077842039919706156) (lf 12282224793) (lf 12282224793)) (node (lf 9445588753034933305504) (lf 141304022384748) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9445732885817342951584) (lf 3547567)) (node (node (lf 12148121769) (lf 9298276008120105762874) (lf 12148121769) (lf 12148121769)) (node (lf 8043708269824413548682) (lf 1098962981004148750) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129722695761) (lf 3539321)) (node (node (lf 3288719405) (lf 84671522414600) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 1126034055449444394) (lf 16174948553) (lf 16174948553)) (lf 9445854497302812360888) (lf 9150296708473952649232))) (node (node (node (lf 918820095555379338) (lf 8855419026968287068190) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685058221) (lf 13556596769) (lf 12685058221) (lf 12685058221)) (lf 16980353243) (lf 3375377)) (node (node (lf 1777817) (lf 9372080992216517935150) (lf 1777817) (lf 1777817)) (node (lf 47834058006599) (lf 107761266884616) (lf 47834058006599) (lf 47834058006599)) (lf 1908841) (lf 3195211)) (node (node (lf 11678318759) (lf 9371927884122838220872) (lf 11678318759) (lf 11678318759)) (node (lf 112713566560397) (lf 882796796765044774) (lf 112713566560397) (lf 112713566560397)) (lf 16846332147) (lf 3408255)) (node (node (lf 16174686377) (lf 882794047046451212) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 13556875338) (lf 16443449557) (lf 16443449557)) (lf 114248065300118170422165562) (lf 7600896307069098344464))) (node (node (node (lf 96217938911371) (lf 9298113868637915480104) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819325103) (lf 891820483057057825) (lf 12819325103) (lf 12819325103)) (lf 6375989279) (lf 3359007)) (node (node (lf 1279055281669775372) (lf 9298113875234985246772) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 57729259970569) (lf 10335911948) (lf 57729259970569) (lf 57729259970569)) (lf 1117024664621449384) (lf 3408225)) (node (node (lf 12416524425) (lf 9298276018015710412876) (lf 12416524425) (lf 12416524425)) (node (lf 12322848423588720590862) (lf 1044943975536721990) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 9298276040563618513076) (lf 878304192388087836)) (node (node (lf 65425170161703) (lf 909815644944941070) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577716439) (lf 9002902928456405270596) (lf 16577716439) (lf 16577716439)) (lf 114852675792889672658419772) (lf 7379400274593406222360)))) (node (node (node (node (lf 109962438246537) (lf 9297933718055750565916) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622839) (lf 91270269976614) (lf 16711622839) (lf 16711622839)) (lf 16711885001) (lf 17114783935)) (node (node (lf 7674566190327676371080) (lf 8855274919476792344620) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1564833) (lf 111057922768929) (lf 1564833) (lf 1564833)) (lf 1827033) (lf 3506485)) (node (node (lf 12819095695) (lf 8855355991966666555450) (lf 12819095695) (lf 12819095695)) (node (lf 8560262142083443769480) (lf 882782500026875916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13429788193594314407980) (lf 3457393)) (node (node (lf 26941189349391) (lf 9372081016405773746266) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965261) (lf 16375513130) (lf 7583965261) (lf 7583965261)) (lf 1144050661371822262) (lf 6346364587667236257808))) (node (node (node (lf 1207006484530167821) (lf 7527046288075924013086) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4094124085) (lf 141300532297770) (lf 4094124085) (lf 4094124085)) (lf 9224371956933029609626) (lf 3416479)) (node (node (lf 12215107736) (lf 8043744281021662281772) (lf 12215107736) (lf 12215107736)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (lf 1990885) (lf 3260741)) (node (node (lf 12081004712) (lf 8855355999663247949896) (lf 12081004712) (lf 12081004712)) (node (lf 1679437) (lf 107761669537806) (lf 1679437) (lf 1679437)) (lf 111225898279994892218925104) (lf 3244411)) (node (node (lf 7583703085) (lf 1157532865501102088) (lf 7583703085) (lf 7583703085)) (node (lf 7718232149) (lf 127556503011396) (lf 7718232149) (lf 7718232149)) (lf 2056315) (lf 7527046280379342618640))) (node (node (node (lf 1171471) (lf 7895981175048344272936) (lf 1171471) (lf 1171471)) (node (lf 16980091053) (lf 15570108449) (lf 16980091053) (lf 16980091053)) (lf 14832803997) (lf 3490065)) (node (node (lf 102815008792731) (lf 7527172400960118521908) (lf 102815008792731) (lf 102815008792731)) (node (lf 179226167328839) (lf 9127690248) (lf 179226167328839) (lf 179226167328839)) (lf 66527500509225) (lf 3342667)) (node (node (lf 57727112241161) (lf 9298276015816687157320) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989769924) (lf 1125991176643493926) (lf 990906280989769924) (lf 990906280989769924)) (lf 68727597867123) (lf 981891930814890000)) (node (node (lf 1387172460931514421) (lf 1157536164304470028) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1098999269854716100) (lf 15570141288) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 140204578791643) (lf 9150485859658302554128))) (node (node (node (lf 927828394321764490) (lf 9371927866530652176424) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 17114325175) (lf 1157552660737228868) (lf 17114325175) (lf 17114325175)) (lf 17114587355) (lf 3211559)) (node (node (lf 10537361549) (lf 9372080995515052818484) (lf 10537361549) (lf 10537361549)) (node (lf 114912455614661) (lf 1098962980869931020) (lf 114912455614661) (lf 114912455614661)) (lf 1925227) (lf 3514795)) (node (node (lf 32438747504683) (lf 9298113889528636407886) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858267791) (lf 91266713206822) (lf 114912858267791) (lf 114912858267791)) (lf 9298276040562678857908) (lf 981891932828155950)) (node (node (lf 12819292327) (lf 1157560353694859278) (lf 12819292327) (lf 12819292327)) (node (lf 5973401685) (lf 1044946171472969802) (lf 5973401685) (lf 5973401685)) (lf 139105067245789) (lf 8043483061248158040088))))))
set_option maxRecDepth 524288 in
private def p21930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25d402e887509b618bc4bd88eb028a158c26984cf155501760ef80330c5a18c44bc862f12f618cc4ba862300ba251420583a309b2092c45c813711d6158c12382130b661cbc31f8ca8849706fc28b824b032614fc38e869480bb077c019862d0c5e25ec319897500ba001400b87e1025a07141d380910cb218fc34a863511d604dc45c85170496064a31ac62d00ba006440780170fc218c44bc862f12f6158c33f405d83be18b431889790c5e25ec31a85630ac223ac4b38137015a12cc15a82b300ba016c01280a28c6b077c01986310c5a25e4317897b09660ad415986990fc2028c0128635105e016c228824d026e23ac109812918f518d60ef862d0c5e25ec3198975009a18d234cc62d0c5e25ec31989750d3204dc45c851703e22ac234cc62d025a077c019863112f218bc4bd88eb048e084c33f880f03ca1a6c320866f0d3232fc41746998c6218bc07f80a90af2286a33fc6310c5a25e420782130c5e25ec123812d03ca1a6431f8cc283bf0acc154819903bd18de20780d083bf077c316863312ea18bc4bd86359172145c55885ad89a631620efc62d0c6225e4319897503be13644a284db10ea144c3f0862f12f6158c2b088eb12ce04dc45c8911015a20ba289c4b3056a0acc00b80a483bf18c431689790c5e25ec319897503be23ac2d68635026e144c45c882f0a2e2ac4056856112cd18d653284cf0c6218cc27b45ad8c5a077c0f888ea8a2718b40ef88eb14ca18bc4bd863312ea12cc15a82b3026e05ec45c80a512221f82248c4cf0c6618c40b684f683bf29b4318862d0c5e25ec0ed8a65099e18cc4ba851303be15dc2a384f509760bac0ed862f0c6215e41e787030c6a1ae416183dd14a1077e316863312ea18bc4bd85130c6225e410982470ac6188c0ef86990d3618fc320872f0e9616cc2d684910bf2153c25d87050c6e1b1c33f87030c6a1ae4318862d12f218bc4bd8563135e091c53284cf0c6625d425982b5056613dc27a815d02f605b417580a5145a1f840a6814f038a0b143988a8305ba0c0c54b4c0b8976302c1944cd78cda1d2433149c18c861c7a488c0f50316145c01a805d13c51b3e4e089bf05e227122bfc7210d9d15e62bf84bf0af1191e3238688921b0afc1b44903899613d23c5c62d0c66243431789110f16240c66ac51514d9334e26882d28f171e2c53648998052000a3c5c62f0c5a2444319890d0a2e22643c582b30552332c0cc4cd1805e000a667c091199b196c3208665019d332e025800299930b74663c2c7198b309c3624cc38cc603323a3c2470bf91bce3a487468d831bcc3604cc18c8e19aa65fc45101f932f625d86b90e721c0a65dc50d0bd125b6319863112da14544cb4cb9805603ca64ac11701d91b3631986310c5a3254295464b85e60534007867d0e72192a341c6830d9a0b7265bc02b000532d63168489096d32ce22c80e5021932c613c80e702451116222846919011cc62008629041a09a42c482970b621cc43574caf85760ba2640cc8101f9322e251862d191532b615084a30245038e07180029957126c30687530de932760988459193932a634c81e4994f04c41298275056d329626781449947019403188029943071c0cc4c9f804e000a64ec47d096d151631983b70a89275e4eb89d9056d326e25184a5056d3266319854490130cbc1c84807900e01844044c978d5a0a5a606c4bb181a061264ac4c30b39324e197836499230ae41684c8f8aaa167a646c2bb0005322e1c8850f0a5932260138054990f191c38047318c821cc2640c49b0cda1d2437b46fd8e921a520eec26303b91bae3a486ea8c8b191437e849a8ea71d543a941dd847e082414b8c8103b932163a486989907079414b8c818d321d243564c7f899a0b4263ec4f30b7931ee07e81e50cde31e6399869a98ef15642644c7589aa0d7a639c4810875288651c8a35056d287e50f8a21056d31c613a823498df079c0b4814498db0ca4619cc33030d30fe25d8c3f02991956396865498d7184c2d246a58eaa1a92634c50d09910b8e15d82e28c2318943084c678e9219b2632c62b0a7a0a5c38f87210d611c763a4871c98c71cb439f4c6189a61322377c7550ddd1c6e38d8c5f8eaa1b8a62ec68b0e2b1ce438a4c5b98660caa62cc1f1028d1b2e2a584ba8d031a0416d468f8de61b2a31cc6390d1d315e0cd818898ab068c0c4498f81a602c2349c6330c62263a31ec63d0d25314e34982c50c7a1b0a628c50b189f0cb4619818894e715445394c4d985a0b6a625c63d0d05312634182df0d9b18f436646538e7a194a340c6cb0de61a02623c2eb05e20b3c542498f89ba137c4c74c35986a12ea36cc72d0db11b9661386e4988b0f4416446e98de61ba2621c4bb0e121b9e38c86e6988312ec61fc67f0e7a1c1261ecab907a22a1261dc34b1871194639c86509873140c61bc63b0655302e60586d8810300940404c358e161b741964c1b8e0e306a619c6910dbb1bcc36e463b8dba12ec31d870a98630cb4617c2df185b305c36b4c2b868a30a619582c90daa309e39c86b8984b0094049808098471a3431b867f029930862628c1f804a000a60ec3450591306e2a484ba98331c1460bc73d0d8d1a3e3478186982b12ec606818898271cb43474c118c72303e38384ba981b1a3c605c72d0e0d30263468c078e7a19fa602c54d14dd) (ReplayFast.packedGroup 6 0xfb44bd8631134e103c019879900060104021883911a2113c1a143ed8c5e18b43cc866e873f0014317862d0c62269c04482b509660acc24b8493074e0e7c3f6897b0142005c00a8051009e00cc444881311a220e410a8343849225e217ec2170c6d05c6044862f0c5a070c0e28889002e1fb2067c62f0c5a2754317862d0c621e6431980c9019e13f40b88754819f18bc3168631134e188c10b89630816001409580cf0cd21bfc39a85b10b0202241d1866b0d6e1b4c17d8701095e128c17e849b07da0fec4ca42fd811218bc31689630746001431889a7081604ac10b80cf0cd61adc36982fd01921e6415a84b30566007400180a1008a00a44bd834315391d5600e800309660acc15a80a10c6618b425182a100521b8e1c881b30a6119de31686330a61197e39186ff0cbd19c609580ce8cdf01140014375842a085c44480191025077e2d6837503be12cc254866f135d1976317862d0f32000a1bac1df0c5e18b43cc8cca8513132c26441138eaa1b8c1ba40f7825a018c23b808d0cae19743aa87210cee19c4089828901ed1e9e391853c8cc7198c02e4035811218bc3168517006a20e2339c6ff0ce51e5e2aa84c88f17134426446ad89a20da22f3c62f0c5a155c2f34699805a0aec25984a9056a0acc1b2805d0cda1a64052806f1542278c1728347060a2a02336c05d0d3219b234dc0890c6218b449c84db10cd19e6319862d0a5519b631682b30552278c0cc866d0f4e00ec3e2466d806e00e441040898552335425482b50c5a18cc04488370cda077c08687970966000c01783648cdb0aa466a84a9056a18b43198089106e19b4086879700060704558466f87ba0da2336c62d0c66022441b862f134a18c44d185610ac62622331c69913c5190650a834b139518fe03189fa8b130b041e942d189aa0b420e0c4b309520acc154802f03320d9434c805c81fb158c10981e48113022431f866d0c5a18cc31789a5049a114407dc12901f5022e09480fc811318b431981290c62268c33180891022103c10b80cc81133354316863309660ad415980890fd2034c05240898c5a18c431989a30382264c20086f70cf218bc4d28451025233543118589051608343c580b701a6216c239849b022a022c04489b48b131cbc31686330c62268c0e0899308021bdc33c862f134a11440948cd50c4632b406985af0b121e2c05b885b08e6126c337810f011626d20e0c62d0c66190447d86ad0c5e2694126812919aa18c44d1862309660ad415980b90176216c3c5820d04d60a5c06980a50fd207040de8883026e2332337c6f70cf218bc3168633134a11440948cd50c62268c31184b3056a0acc2c4878b016e216c239849b021e017c04480a10fd1190631686310c66268c109862f134a158c12684510252079434d86410cde03ea37cc6f919a5336e33386878e421a1a4bcc12b12f1323e318862d191d1996399866499b3254c00146af8d5e0a5a4a9c2b5004a254a66ac6330c5a1e5c001802714111a5634a87490cb1322e319862d0966322c2984cd3889a126a661c12b199d26264c480ad11f532fe26784f4995b18bc3168633134a18c44d185610ac6262405588fa8d431d543504ca98dfe19a263dc2f107d62a124aec02d000521d6319862d035e14b23a3c2050b3d1b3e2b187468d731ae43678a7b05ea29fa407c6330c5a203c26c8874901f18cc316880f12b9316624d808d0c861bea623ca1b0de92a9624d86650e661be2321c6430cb9286e3aa86768c93126c37a86490cee04424eac0d31025077e0ef89af8c5e18c40f8857892f3034466b80fc8e571cf43954571856a056c05f80770ae11c760f9859280f30ad465780c100f215c606e8cac83bf0174319862f0c5a077c3cb8cd50f31077e4ba867f0e3a077c2b8894582d621c2398c6310c5a1cc20efc1df0cfe1c7402e84a9056a0aa44a289750ae229b434c80d3017e02bc001804701ba04324bac6310c5e07c4269857692a7009c65649458c6218b415782a1040e1554398c3f90b39077e33f86310c5e12cc2578731062e132c0ef855503e215da0efc4cb0cfe1c740ef84af09460abc15083fb040e23ae06980c48e6319fc38e805d0c6218bc25784a3055e0a840f884d310e215dc0bd816b0aaa081c1fd88eb14da1e2c3988aad188e2a62398c6330c6218b439849038086000a33fc2b90cfd1c7602e871d1206251435c84af09660c64318862f03e2134c2bb855511d51ae636782f70d7123ae25184af07f618b4475895312cf2a541f58ab2928b1c7448184af09660c6402e89bf14f629fc17a88eb1501240e25784b3063218cc318890291d718cc317862d12c614544ae471d857623aa34cc6330c5e18b434c871d134923ae528805d14da0d341a289d51132297245cc1f110e121d626f888290e3134c0a2482f950a0d14552480f89b621c23f0c62f0c5a18c44d38633134a12cc257832112c6136400489c48e631cc428a89a30b12264a398c6310c5e18b44d3858913291c7628c88d08d3318cc31686988d730bcc54946998a2a146c466467f87ba334a31ac2050b45077e319863102e213da02ec62d0c6225e4317897b0c6625d402e887509b6077c45c81430a2e133c554453f85b2092e60c84ba83bf18c431689790c6625d402e887509b6299431881df027a18cc02e84f683bf18c431689790c66)) (q (ReplayFast.packedGroup 6 0x2472331c3451415197636382da8c9f142c63646419136207401b87bc8b63153c6074571939e064451542b58b86228207bc32309520aa415a810d01ee12cc1b286330c5e0a8411d85710b6218fc3ea8827123e244449045b18ae212cc19184a906ca18bc0bf863f11aa171450e4571864615c419184a9094610fc25983650b62287231fc3230ae118de17882c48c6b316c0c445b19136175445945718c82286229ec89d0b8a232227ec9e906962ada249c96f12d6145c45944458976306416d43ed83a2028218ec48507f50c6e18d84ad06390e8e1d48808873f0ec422a84b686eb18ac29e434f877202821a1c1d103310cde50d866085fb1274250836485d3104c24183ab096d085e160839d069d077e24d8c470229070615382a5076a013c05240d18c4e11242b385fc809300a419b4035809200d4012865c809312a4259804901a20d8401a802d0cb905c62ac85e481a300d4317862d0f320ad425482b3055225ec0cc88d10cc600ec41c8cb702190126316862f095200d432e802b05520ad4012810d09660acc3cc8049005a034405280f7896612a415982a903320d9433640d1899a0c541b282ce80f31a0c0a740498cba012401a805f0c5e18b431889a701120ad425984af09520aa4012802b021a20e40948a6509b2136c4b18889063e005c002817100321fb440983a7042e103c666808e809300d4317862d0f320ad425482b30552307c001802b021a066434c40358c5e18b431889a70f32022415a84b30566034405187ed01ee00d44b1804909b227e404389e10097327c50b403580f2032407b803503be18c431982eb0096133c18184f702ba07044fe89f50022193c35486c304870f4416341c18c66012c2678631006a13dc18181c105d601e4064862f0c5a1e6400180f709660acc15a80d101461fb415080870486254c42e81b300c2235a121c15d03be18bc3168631134e27644f280110c9e1aa436182c5058e0cfc2b28663026e23fa025c1c100f218bc3168799000603dc25982b3056a034405187ed0c62269c04484af055e0c840be84d5111205140a184db015627e41698087009627820e0c0790c5e18b43cc800301ee022425982b3056a034405187ed074e04b401a81df0c62269c31184af09460a84248832105d20b844ca840105fa048c06e80e7016e03a441c893b0b46267c12181c1010e111217ec4d5092201e4317862d0f32000c07b84b305660ad406880a30fda077c31889a70112217406382050382021c03088d702a622240a2814309b602ac4f0804b05a50ba6248803500f218b431784b305660ad406880a30fda077c31889a70f32260c17480b907f2217403181c193fa27e42d489fe80f318bc3168799000603dc25982b3056a034405187ed006a204c004800712c622240e0816d0fc201e4170867702a602fc2b882fc80f312cc15982b50146030403c82fd92a602c405782cb026e19b20e0c62d0c5e12cc15982b501a2028c3f6812d0c62269c2078217019a19a437f872301ee001c4448089074e071431182af02fa135c29e40f781a200d407b81c105f70c0c02441c1937e077c4e3862f0c5a12bc25483df07a2263207bc1df138e18bc3168631134e022415982af138a136c2d48889139205f41fc863481a318bc3168631134e022400280f702e2070400b80151112204c26d821502ca04ac2078cdb01a1070607b8035060a0e7c0b880050c5e18b431889a70112188c3f6812d05f6136c44480191026085c20780d1198619a437f87230a7600cc317862d0f3212cc25481c106d220e401b897a85f718b431787ed025a03dc1cf8171000a18c44d380890c4614f438f87250e421adc333868902ca222400c82fd1025059610a816481ef001401a82d50c5e18b431889a70112188c4b183a309b2102c17d86d10dfe1c8c07b87ed038a14f207bc0490c5e18b44b18799056a12cc15980a101ee135433782ce81ef0224317862d0c62269c26c81df095e12a453f83df131a18bc3168799058219bc4bd40498c6618c465f403589660acc01a84af0542012418f8491019f06cc6454049809218b431784b305660ad401a80a30fda18c44d3808912c6136406789f9138a021c4f040cf819e1354319863109e9033e316862f096600d43198631095e0c644b18cbf0d710126317862d0f32012466c885c809318bc3168799113218bc3168049107200cc04484b305660ad401a80a30fda0e9c0e284a3072203dc4c140498c5e18b43cc80cf10ba012400140cf8c5e18b43cc8cd8809318b431784b305660ad401a80a30fda02242518029008e01241c888d112f6260c28c863e806b18bc3168631134e022400280cf09b2136c4b1888902e2006400b88130fda04ac10b840f074e333c316862f011218c44d380cf09b2258c26d8889002e1fb400c84b3095e135c18b8171000a00cc04483a70c5e18b431889a71026103c10b812b0f32188c06886690dfe1c8c29d81c1107200d401b88d112f604dc16580b283830ad425482a9021a070400140cf8c5e18b431889a7019e0dd40678171073e18b431783430fda04b400283ed0dfe124c39286b70d1219a431889a702ca222400c86371025124e04486230a790fb6067839f02e2022431187a682c708540b14343819e0014317862d0c62269c15a84b30566028400b80151112204c10a862d0c5e) (q (ReplayFast.packedGroup 6 0xae426a899f06560ca41de836b193e24840c58191028e2c940ed89cb8b5215b24cfc4d505720cfc1a588b3059e0f3c175874912f5258e4da850d137e258c1958329084a0dac33c8979026604bc060497984622c0a4b1c50d0f160d145dd45e987c212ec36e8caf06d6267a1b6c371185e0ca2119c94502d607bc0ab815904f60ada0cfc50d0bd2067c119866d182e1cac2c981af12f22dda119c3eb1795067e11985e90a1a2f840cf866d0976303c39586c11826164c0cd818503220db44e58bbe86db0ae464f8b14846717a4286836d16ee0fac119436d8a1a1e2c2f48963046726fc26989b50cda303c3958c130b26066c0d681850316051c0f78a6114ca0ada0cfc3eb07c60fa45488a8f12c6276425d8c0f0572244461c86dd18261c3c65b8b23084e0ca45a9819106da061429086f7033e27041ba4231846208ca581c5570a1a17b42f586190c020ada4dfc1e902d221c24b1c3eb17ea276425d86c10dba258a2f4cb69137e25840c8866d0976303c39586dd18261c3c2f449bf87c232bc4df8a1d86d6302a505c4d5028d27d61a58c0a846708cc15b49d986960d14591891117e9275621180b293970d1462249c983da051a4e2c6170a5526fe1a58960936b069c4d7c16702ad269e1ae82d2934b05ac4d1c1db027d267e1e4832c932b0d141e882c2807b021c01e499385e60b7239ec58f09c6181c29a85190e7a14aa2c9c15b02ae07cc2c986070a6614b41d6871c931b0dac2c986070a6526262c881f302b2057427384e305d614644c1c73d05c91c760eb8c988bd3061c0c2822d033617a40ad86070e3925ee64f8b2492f30b7c1b88b3492c70b241de832a92c31c8458a4953835e055a4a7c2e505d60b1249dc1850652148443cc19b10f124860c28521123b066c29a852e9223009c47fc2b900051e2e15c85570f15201e4038b8891f7076c0c5814691af16a4336872b0b21235628682bb0e51201e5c3880716a923461288198919b14e40c68520900f201c6078c1309761b74336872b0e1623345c188d110f60ca4212836b06e22ce434c8811033608b40c448d1970612ec36e866d182e0d145c082b909aa32dc16c83711671233628682bb0e421ca4468832906d60b9417588cd0b522e2a468c34b160123362c784e189c2181c464c5350a5522ce26a82d2900f0fac381870109761b74336870b100e2e0a44ec3bd10f5226e0c8834b0a45201e28683e105761ca465782e706d60bac1968329077a0d2c3908b030e9316a42b4851509c11cf61b583288e730dc416e8c2d06510b6616c873386520bac396c33f059d1ca62ab8c608e4f009c07f80f08e430aec64f4719860a0072344c34b065117a628685e90a661094344471786e20b7a37fc0ff0169091e651880681fb091c07e4217888e085a367c6290d9d1ade3188c7c8b6718a42d940f9825203e2306c6250c19183e312860e8c17189430545af8c5216ba2fbc6270bed02460968090811b04b404640cb8256032a066c12b019917e631385f88bfb189c2fe45fb8c4e17ea29dc62b0a7519d635b86748cf71bfc33d46e18e421b82376c7330dd91a8e39986a28de31d2437846a78e921a9a388c7190e511c3e39687168e171cf4388464d8e7a1932380c7390e4d1bee39c870e89771c2c25d449b8e02126a37bc6fb09351bd637b849a8d671bd424d42978d660a5a358c6b1052d222615c8c1e821f049c0874111824e0442047c12d011d04560938114901f144440743a388fa0e8a1f6c13507d90d3e09a834e80930af4024488784a23282068c24701a1220e0988cb2910304bc658487f857231fa052c1350149027e09a809e813b04d404e40a3826a028a167c2b9059d028609a80a0821b04c40864339857a0ce2166c2b905990b4e15c82d290f7142c19542e785760b9a172c2bb05c90cd615e8334867b0af419e433b857a0cea302c62f0c0916f631885bc8b7718c42dd45b98c6216e22dbc6310b6d048e09781228c4318b431046038c5e180a342c7330d0921e629a836b0a5d1ad614b849b190e1ad2355c6ab052d21b614b86b70d69219e08b807e8bd314342f485ef0a3e14d4296485d871a1a6242dc5070a1214045d7469980561a6241cc5510aa62fc241bc50707d610ac6184827868a0b12381c7030975208666282dc9027331c16d41718c5e18b40b84811822e32e2407c62f0c5a10dc2ac85e290130bc412147ed947e290c1788a3a8fd3057c0a747418e321d023f0c43714111b4e3698a4a8fab10dc2f147c582ba30fa3deca9b07d62af23d3ca9307d62ab2369c3eb147d19de31886770f4d1a4e1a28c388cef18c436986930ced1e9e369895109b621b23ccc42b14291d56318862d0112267426d887e8e0b18cc317808913321714496465d89762a0c38282f10e7a1972340c68102a11cfe60386ba8e4732f4164470798221cfa365c7070d951b4e31986d28e3f0dac386c19b0a61175631986310c5e1752384c68f05bd1b4e43c8693129d1aa6318862d0112203c35484dd12c1174e08b80c68b97172c2e980348da31c2425d46c79882053a361c5c50b86313a354c6310c5a203c4434699822e0212344c36b06591a0e62481508cef136443d466f8e1a12ea336c705097519ae1f082de8bab268444084df12b517462ea85cd006917262e885c9006919a619f8c368ccf18bc02e89210b86) (ReplayFast.packedGroup 6 0x169c314840b09f605ec5658b63068a0bcc43d893b136e109c0c789d895971a6453ccb3f05e62b0a4f6c4bb0d82303c36c89ed166a2d5a4f6c4bb0d1e0fac38b8c0f18261b643878c310a1a066c16f836b0cf214bc2a1869915da2cec4f6834515f621ea1f4c0b901022b2460786d90976066c56583e90d822cd45b943e9981e1b6425d86c107d229e457c4afb884a21c257cc98917752b2e0cd8af303462e0a564c4bb0dd21a3c607870f0db2304c28684cf03360c8c15c8ac907d60f9416c836b0b2614bc49d85410316050c27882d1059e116c1b2891111122cc2564c19b15e62e0c0d18b650e3a2d02040c0b901012b1e06980b29523062c0c34a8f86e20ca244ec0d300390206040819b181e12ec60986d90e1e1a3c6188a91151e227456482dd05be0dac56582f105ea2be46128ac695972bf45ba8c2505e62b2a564c4bb0d822ddc57d8b7313120dac6128827159122761f58b7709761b0460786d915f62dcc4c4889d05ee0dac6128ac8951f12ec3478a8f164629e416f4b23981e1b6425d86c1166a2eea578c42516a12a3e54783eb177522761a2889d05852a4660786d909761b04347808101f2201c0d18a9107d20b745a282f1167d2a460d183eb07d32cd45a7408181f20204403434187d60b72040c4d5057214340cd832306820fa41b5852f129e0b44167845b07660d9464c81d901010fa626a84bb0d1e303c36c871d07d20b645b243e98a1a0ae439483eb07d22dda38ec2b9196d0d0626a850d181e1c3c36c8c1303360c8c1a082cf067e0ca462d893b06d60d6c0c5852f0e3a050a1a0c50d129e14bc29683ab164502e61a080b88bbb0eb4172434183362bcc3998b370346133c15d850d09921ccc6208c0f0976304c36c870f0d8230c41a0850d15e232bc29986790c2e17745278b3f15222d8a578c2bb071a2bc45994b37981e12ec36c86c117022cd61a28c1110f52bce0b681568e6718ec399482785ee209a42ec6d906550f8e110817c817303e440381a30336217446a83e301722ccc1a2898909760dac36082e505d60b0c1e88b36817314341c682e5195e14bc2098545076e0c840eb81d9003602e404143e391aa143463084d5067e0b3c4a7852f071a19b4381870b0e020f8a4a7c4d50a8a075c0e9814287c72cd41f18b3690bb068c579894f03360aec42e84bb181e1b74609870f18622bc664f8af095e7068c0cd850d15e6318626a8c0f18261b64387832912760dac0c582e50a5e050c0eb854498b7068c57acc0f18261b643878c3115dd2bce1a588d5057619b4381870b0e02000c64f802b15ea0f8c5794871899e1c9c118817903ce05120f4c1e910e113e6267817b061613e2624c19100792ba657486de86830d044c4494f868a253a1bec37d158109562f685e304aa1812623c25b0c09311610f85b898830df418382e492c70bcc4134733899a0c0c4b182e487cb0dc439982da85df0bbc1f282dc931b301c4c68150986314340c8834b127526360cd898c985f0f8416e494f931212ec1b586c1129d260e1758982985b1c54381496386d6258a60cc4cd06060b3a2f4cc0f09761b6436085e898230f0c1644b5385d60b92384c4bb06e21c220b7c1a702de055a5a8c22d0e4d041e0768131020e12da592cb0f193e2d8a144c55705112c8e30b839095d318f40c24ac185fe0b92548c3f1102210c425b4a8f931229e61b5869894ef30240c2498d982e1cac4c682de941f068c0a849d983ee07d435a49a584960b724cfc3cf05a526261a28c0a92f332f441349638e5a0ca2490c22d01d523ee15c84cd09911e2e06980208ef3057c61f4749981e068c60981848ceb0bc416e45e985920f0c19545e7834606122c9c33f064a22cc1e783cc8b230bd416e434186d60b941758826833f13540c5834102ba050a07cc19f181e304c25d86dd0cda1cac3858c170a1a03e42c9819b035e06140c48191045a17a42c885a90bce19d439e8b790e922cdc17883450e711cf60c585ac8ceb1e2c5b645e78a1a16442d4818b0b2606bc0d689b50cea179c3a483450656109439e80010982131c07885eb08ca051c12c86048e7b25ec1b68c9f15e916462c8873d03e605740ac474997ee1c5c5a845e7831614342698729000226fc0a3814303de05740b58749065610942f380f1026225e23a4c18b067e0d1428c89d709ca016435c8135056d19d60c5850d09aa1e2c0a1815d0e7a16a44888b188bd3303c609850d0cda1cac2c9819b030a12ec36e870b11aa26242d48b6d11aa06443908b1886830cfc28c82cf05d6139207cc4bb0dba1b041f585e901f20d041f4867506560ef41648b728ceb0d145b943e987d614343818701181e1c3c60984bb0dba19b438584d516f216a41f1832b06520ef41b5856d11f624821f1c4d5067e22cc16783cf05d61d221a0c9b50a1a1e2c4df8b73068a0cac1de8a0d141e0b0c11982f7159103e62f483e907c60fac1f0850d0e061c04607870f182612ec36e86c112c6267c07c832b06520ef41b58921031606441a08b1d164a0b0c2d482f70ada269456045b782d604fa1a0c3410b5215b40ed81470693130464f434197ee327c16184c105ee050c0b58ae881f316041a58349068a0d0458e8bf714f229dc24d85a9193e19d42608b1d01f231bc07f85b70ef1267e1f5850d0e061c04607870f182612ec36e866d0e16)))) (q (q (ReplayFast.packedGroup 6 0x66c1b58a5d09ae17d44ce87ed057213222fac2b3055e0aa415085470bea28823ccca3f0e6326742a385f48cc72adc19f82cf011500ee01d8a750c6618b4286852d0cf20dac0cd86490a8e0acc15782a9054228842fa8a5c8c930aec63445f58a1618bc316866f097618f436e818913b20cb22f9c5590e6115a665d8a748a3f00ec53a439d82d60082145c62f0c5a12a425182a9087631c465d42498cde12ec31e86dd0e3d022e5538345150d00ee1758633096612a425185bf0ad2022443085010076170c2e085f1011609241af843912d5092664883dd186e2a8a045c03b0ad202242e185bf0c6618c44b682eb0ad20cfc01d8861059e1404044808b08ea092404489a314f9092643084d705d60cfc167828b068a0d344bd872113bd022e43082eb067e00ec167828b0a3e102c1ce85f30c461bd41248c670115147e4d4834513550a2e3318a14811712a42df84a305d615a443080890076170c2f985f508720cfc3198833059e022c1a6834b14f90926430803b0be6102c311839d0d66286c322833f0be215a404485c30b7e0bac31984a90946092421c8705059e037c41788570c120442124c7350eb202242c085af0516184201dc8610a0215a404485bf0c6618c431786230952128c4d0840b087226642e385d108da1e6438189330e2a147428f839d088200ec41a80df0c92216201dc129049200ec6404649824e09cc32448618ad218cc317892f10c226642e88933132f16fc15482a1046d21862df8860925f2a842b48089125e291a4b6c4a9094610e44cb492f8b82171428386330c5a268c337836b0c7a25b22b4c92f0ad124e625d86dd0cde18f459b492f89b224e42e185bf05520a8411b85bf0952128c21c892e927316fc25484a305520a8411b843912712cee5768a48966f141c319862d065221ec1b585d112db315c298456989b225b42b44aed8a0e19bc607863d0db22bb438fc6330c5a061438f832c93371c04381496d8c5e18c42df84a9094610ac21c899a8ad313642df86310c5e12cc25482a9054215a41af896d10c2266c2e88237126d25b655085bf0a2a01742e1886112d915a655082eb166e154c550850109b20bac368871119220f3c2b483dd15452cde2f88aa315d30f74648499d8a1618bc316899c94df152c537499d8bc61794212822d189d221617586310c5e175426e84d91109252e0b5814290fb152425d486b8c6618c44a5886b09b62522432c1530b3d218625484a308711d562858ae906511a6e430869b0ba21d52430c6330c6218bc43085d10b8624cc49b84db10c921863178705125e136c43e85c510c124be318862f1336171449749398c6218b44ce85d112712cd616d8a3e966718cc31682b3054206cc1c3852a82e30aa41508170901f1574602417182e2203c11a4b2585e21112591c16b0d71163e2d4858e963b0f443914afd8c6618b41c1852a95f715341e883cc95f332f41634aed8ba2061a438c3290dba21c253bca77195d2b2e1e88aaa95930fe465743318662000a54ec50b18152a36336870b09cd29de05e808293db313419449d9884a08b465d49b782d6055a4d1c5c10b8630d24c6c33f181525ee54e8a8d05e229f22afcc130abe303a4b1ca9b150e0bc455745cf8db2170460745c78b8e173c01a493b94ee0532438c5470975201e10f85ba813f028404f81d500411f1622f825302191d5e4ae81228e6709740cc46a78502048a31cc41908220b8a303c08500fe072c05245938982000a2b5c6390d91138e12285f90de6325a1f4c1a307d1137e279857a86df13540c5814703b60cfc28d88b3079e15ba16cc36b05bd07de0e7819883eb093c11a418f84ae071c15b416f8bda179422b8c4681f316a42734081810203e42b5816f01f202041f585bf181e12ec3368c3f18261a3c603872b030a06241a082df02a206340c7836f03ee07d411786a50d4e1d5c307858f0c52137c52f86aa81f305bc04080f905b2303c25d8c130d8206140c584e302da05ec56789631701138e267814285b3143426783eb181e12ec60986d90e1e1a3c374818518620b640c5836b0b26050c33c887b02da05d42128a23160221c45aa416f810205bc271856b899e0fa227dc18b0f8a050a271c4fb02de14340408607181e19b4381873318261b64387870b0e0206140c48c31031608b4271887b084a1f142b58143027e12fc26081db0bd617bc39e897b16f11cf61e8856e8ad72c743938b7289c7062c1a2851b0a322fd45fb85a909c615ac0ae89a28e6713ec6078c130db21c3c61884bb0d820aec399832906d60b9417582c516491cce6078c130db21c3c61882bb068a2c92303cc0f18261cf40c243e98f8a0fa227dc16f01021f1426a83e98286062c606416f8a1a0c8c07c84cf0c0e13ec59b816f02da12440d6815907d212440b684cf051200040a28143137e095c65082b7095612d4098813506be015a27dc607099e160427d873302de05b424881ad02b205140a182570432326c15b8133025e12c41fd80c08c0f2bcc59b84fb8e662e0a213c34b068a2c3a1f4c1450286086412b82b7026612ac09884b107be02c207cc0f9100d067660784bb0db21a3c1f240b9882e0fea040c19b01022bcc28684cf0172303c25d866d18261b64387868f0e562b241f483eb0e2e27b40ce8341131a0b7c175839706d60dbc29986070b1e) (ReplayFast.packedGroup 6 0x18b40348ab30a5615441b582df182e19b4284844480d3019c25184af097e12f4599856907f6058c31984b30952064428b851b12d201a44f3835709a6133c18b8a8507be30f455682f1128d01a631984bd0a0a18b42a8866d182e0b642954067894612bc25f84bd166615a41fd819b02c618cc316852b070e0dac033896707d60f9c28289ff030a1a34609865300d206340888088831b259c31685150222017419788cb078e303a088c2730c221d6433d811080cf18b425e86330a560dac1c38b33033612fc31788c1118e019c282851511620cbc2f188bf0b862af42a88c0c80cf18c4461862d118e18cc460819b135a27ec559858705be225c36481530caa304c42f806700d2060410a84db03860e9c139824518c9058e25f84bd0c6618bc31684af0946058c2968b33031a15a428283fb12ce23120c6c163097e12f40cd8b330ad229cc6064163897a18cc318862f0c5a12cc25784a90516135426984cf14fe0c5c1ef8aa915962534296818d1316261c17682f30d722ccc1ba816b02921c9443b864702c515a6318862d0e8d0a2e25e86330c5a15a4295852d06d612f459984d70c5e12cc25784a909aa134c1ef83170b16253428f85050515162e26b8b231109147e01a84bf0c6218bc316895f129a147c26d8c3d10ca21ba2b4c4bd0c6618b429684bd1666157e26b86330c5e12cc25784d5062e256c59185d4856b16fc31782b305520a8419d802f005208ec0cc853d0ba20ad2238c0890a2a00d2222cab714320f9625f84bd0c5e18b43ea428b95020f44558419f8012330a02cc03b09ae18cc31684b3095e297453685030ad20a2c1f2805908e214c4295819b0a1a157c19f82cf11120c7c2228a4d14020dc416d86c50d921bec609819f03091116319862d0a620acc15081b30a06152c2c583710889162e4f88aed0316252a2afc62d0c6614ac28685310336140c2af85f513e2162c50045f586e227b22afc62d0c663084295447187ca15a425984a30c6901662b483e5051629b452e84d7096612bc2518a3f0abe0cfc167831f0bea0dac1c8802508e2024c54d80590a96062c57645f5947e140c319862d0a5614342fa8a9a8abf28fc1458a5d14da140c319862d0abe14ac2868a9b0a9624e22afc28b14ba29b4281836b06521b6423886cb153511c6319862d0a1a14b40cd879887cb0a2c2b48a6d14ba00ec319862d096612a41b2855f06d6182c51f89dd07ca0d2c0c8850d08e21d52305c50313da18cc316834b13a2182c4f4850d0a5a066c398460b8696274428185f48abf140c319862d0a6214ac0cd850d0abe0d2c27e89d10beb152c3368aed0e16067a2afc50309ae12cc2578539063e157c4e889e90b17152c6078c37182617440c4455f85660aa40cc85030c62162c2f88a4d032222d42af81848b170acc15481990c6618c431782af054225dc45b897309b60644526894b0a9630fc50f43e585660aa40cc862f147e277454d8191069617c445b428b94ba29b4281828b0076162c26b84b3095e17d418f8a5d051615a45368503067e0d2c4f28a49152e18bc316860b181e19b460986d9182e0f944fe8025012601640c58b3b030e1c7c4ec8aba8c1712cc251860b0c6b22241c8460b8c6618b4295850d14de2aea2fac28b0ad22974536850300761cb42c5ca490b16292454b85f506d627b22fac6330c5a14c4295819b0a1a2aec2e485c70c69162e319862d181e302c60986d906d62cdc295850d157515a652e8a6d0a060a2c01d84d70c6218b425984af09520d7c18b858b07c215a4541834500ba25042c28ab90d9a16741b588708ad312cc254835f095e135c18b86310c5a14e41a28569147617d42a385490b3a20ba2fac5030c5e18b46078249182610940c3822d0ba232ec045458b807629b425984a906be0a2c2c58a5c8ad318cc31785688a7318cc318862f127e250c4a085370ac6136c452853911bd162e25784b309ae0c5c28182b30552162c54b8a83068a1e4429b8739114a27f460f81988b17203c281866d0976305c36082dd132a29ea145ca6d051628e22c1c3450a6d15a628c851b12b514de319862f127e145c4a1428b94ba0a2c29b89748a7f146438245378a0618cc317862d095e128c26185470aaa155c1fd8c0f18261b64295852d06d6066c605832d0312146428d85d10f7a2642145ca5d0a0618cc316828b0986151c6078c13030a11c60cd852c85170a2c3178a5d0a0618b46078aed18261b640c3871f045a10942b4428b8c6218bc2ba84d7096612bc14583dd062d0a2e01d86330c6218bc238828b12be162c4ad428b8c5a18c401d862f0aee14fc2c18a990b3a29742e0828b0b16145429b8940851718cc25984a905660aa4453819905160d7c53d8345127d11c601d86310c5e15dc29f85830aba297431984710b16256c2e086330f26132429b893f0a1a198a2c5c03b0c6218bc2bb84db0b1622ac09b886e8b1718c431785770a2a14dc4528539826e21a229bc6310c5e15d425984a907ba0d7a145c2b9095e128c1fd8a75191e327c14544718a0618cc318862f05660aa44ac88a912be14dc29c81990b821454019894100a6014441487df08a209342fc87450e9a1d4c321860b011a11c439c45838c6212bc25185810b16160c1fd89508a7f18b435481371159147e2c185850a7d00ee319862d0076147c286852d0a56)) (q (ReplayFast.packedGroup 6 0x1ee2158a5c8097016415d804a80b3297403386330c6218b402c80f7019e290c5498aaf0a1601ec0cd852d0a62130c1b5813b0dae1b6460b82df07c216742d88aac827718cc03d819b0c5a019c02c80cf148614c41b58a5d0a16063409d832880f701ec0338059019e2974521850b01ee2abc10a863d05da151c337421580ce01640678a5d1486142c07b8aaf031208542e4863a85db18c4316868d0c7a301c0a881f30b3e2ab42a7866e842b29740338059019e290c07b8aaf031a04ec59b40cf831a033c504418d80f60524319862d0966128c15982a10dc503de07b84b309460e4421f40f794120634067c02b00ce18cc31884b3095e13dc27a817b11fe0c6203dca5d0c6618b425984a305660abc15482a1019e0dac1c8807b0a1a21d42968a1f0336267426382ec80f701ec0c68491146101ee0c685bf0922019c3198631031a13d427b84b30946033c1c88a5d095e0acc15782a90542287c0bd821506320ae44448003033201ec01580f685db29742858a2b00ce143426485470ab20204517418d80ce0164532413b955229741a2834b031a29fa067c06700b2033c514813b07ca0bb41f3443f8a1a19e21f3c06700b22aa45218a5d096612bc25482b305520d7c18b8a7f068a22bc3aa893d0332066c35c8c2519150f96033805915262974319862d06e214c40d789f885db0ae409d806700b20acc15482ed1296012c0cc42ed80ce01645498a4314ba12cc25784a9063e0b3c19f8365111227e4645837103361d5209dc06700b22aa4521818b032227844a5813b0572012a09dc4b3095e0c7c033805915522974254835f14fe1ae42c140cf80ce18cc31884b3095e0acc15782a9054213dc27a8491143e05ec18c80cf0ae2222417640cf89220a8415980cf0922297451583e50696273c318863300ce13dc0bd84b309ea12bc09d43e5892218cc15082af05520acc50f862d0e1a297428581850d221b7443d86790a1a10ac51842ed85420acc06742d985d60b6a133c02b10cd085625984af002e144c09dc8890631022e1fc820680cf019c52e8067096612a463a82d9097a18b4319852b06d612fc296819b133a04ec26a84d3099e0bb410a8a6d00ce12f431686330a560dac25f852d03360b644ce808b02760bb4285862f068a11c454186c30a9610ac4cc851915d9022e0458ab6842b142c25e862d0c6614ac1b584bf0a5a066c4ce86310c461d54194805d03161b5436f87150c7a0624120826707ca2adc4d88aaf157623340e1846d0c1e1d6c43685ab042a25c21f2c22d0ba2058a176c067098212a42518c9f087d0b6609d83491409091628b888e82c718bc02e896f0b8a199a09dc2a1097a18b4319852b06d612fc296819b0276267415482af0566288209dc13b1432058c25484a300ce04ec21f84b306ca140c1228a750386058c31684bd0c6614ac1b585c71815091626784a90946019c09d843f097a18cc316852d0272221c53a869b142d070e319862f0925058e31f813b80ce12cc2548365097a18cc316852b06d6135426984cf048a017409d81c315622aac55d850302c60a2e2e08c0a8387070c09d8067096612a41b284d5048a017425e86330c5a14b40cd852b06d6058c145885b0be21b0c523428b897a18cc316852d033614ac1b58ab7149a27a40c887548387135412284cf0c5a12f4319852b06d62aa455785030a96302a09dc4d5048a133c2698067096612a41b2862f027204ec5548aab13c22abc2f888b70322290a09dc13b0272135412284cf00ce12cc2548365095e0a2c16c816b0642070c42d854b07c9091615982af05520a84122834b05da275a1f2c62d097a18cc50e852a838713f455b81c30a72136410a42ed868a091216cc4c1196e0acc25e86330c5a14b415081b28517057426984d5097a18cc316852d033614ac1b58ab11506140c1a283290dae1b546038c27104e271c0b5814d14590916540834713c50856318862f12ee145c45a41c38c6618c4317897312e2158c472418d911227820b1c6330c6218bc4b9887309b625da034c02701fe016a033c067097e12f4317862d095e12a415482a109aa134c267813907be01a40b185e507ca08d2034c4bd00ce0aa415984d509a6133c09c84a9095e0f7c0c68199094616fc03483490879063625984af15022ac45548afd07a20c5c54a82f110d5058e25984af150e2aec5578afd07a20c5c4b1886a80d312a403384d5095e134c1ef8139099e12f4319862d096601a457e852d062e29ec54b8a9316660f442f8858b10d501a625e86330c5a14b425784b300ce0aa415984d5099e0b5418b855300d2066401484bd06760cfc09c84d3097e128c599856907f6058c2f88ab915560fac33b41638a0a019c0c58111985a148a034c06705660aa40cc8029097a0cf41b5862d0c5e12fc2f184a909aa12bc26983df099e18cc2598a471492290c5268afd0a5a17c42808a3f062e1fb4599851f0abd019e03384bd15fa28fc31686330a560dac25f852d166615a43698a4b05be1a3c2a88a47140a0f9425d85011499019e25e8afd097e12f4319862d00ce2a54282852d03362ccc2b48a990aa2303454a84c1032222644ee4067897a18cc316852d02c612fc25e8633096612bc2548b330ad2019c034896707d6145c26a84d3099e0c5c1ef8c3d0f4e31ec4a44069897e12f459985690c66) (q (ReplayFast.packedGroup 6 0x95628882548bbb0c0464845d58a1e0cf2168c2b905a1174609a813100ad022e156812f053e04cc05f808b0181173e309852a8b9707cc06142e187a20b8457d45c985d60072088c5f10a9604422e3c87b0a1630ca2e2c24d0bf1001e09a813302ba001c01189b280eb0ebc03a45c1844208640ac45b188a611ec21d45af86160b922d5c01b00420ee41f6459985560a8c10c8199027d162e15d82bd09060e4425683fa8b0f106420882e68b0706540cb803a85c31b94163416385760b840b182cf08b60b42154ccaf0a5e14c428682a88a8b15142ee8c988aeb0b946578413064115c60ff815a843b05ac4a589b7136a05140d6821d006915a60b584cf15e605144a5855f82b209ec10c8034873b13540a2421d873a08740ac439d80360d3c1ce453f86420b9a29ec285091a048a29cc5b70432016229bc4d30f2d01d60e580750141148e20f841b05a1147e65d85ed0aae181228bc52b0a2b14cc0e6c1cd1931144e23d805d08261044168416382c6120c168841100b913f626a88b306760b3c20c847d08a60eac02e44db85ca32bc0b8c47b02e113661a382c4896f10ac5c744b3890e1a9a257c1470442050a254c1770289128e17b82c4892705ac12b4491883e16f223cc1af02b511c65e582f3177d11b622d805c846707b411942578286095c0a2436787f203121b1c367094e0d8a222c59f0b4a10542de443f8d461aba1f3c227017d0f9619784e682e3104c0b8439f86aa0c0402e4251839e094401d433385c20e42198c135026605ac00d432f8d1e1c4a18cc48300b90bee309859c85db166462242af8a2e0aba174c4150b750ade2868288856b08a435b42b38426158c2d742af837e14ea154c48504fe166c31042a18a0a0612145c25f0c05092620984210189091627684c884670424057423199ae03320c7c4230b790506267814080b7016c02b81d1014500d601a818e842b00d41194189806a2c0a083c035020d060e01a823082e300d41cf4163806a0ba2044c0351939019e01a8ca680bb00d425b403b856e00d65368a390a0a00ec01a851102e229cc6078c130c6618b4296819b147218bc0c4822d0fc232ea01ac2b3055e0aa41508a21042a18cc01a803b098618b42968491166500d601a8a750b9600ec10a84c30c6618b42968b33033619e41b58afd02c6019c5328a550cda303c60b8c1305b6061417a818b129626f201aca75048a14040b182a9054219b46078c17182608dc53a82450a0200d4044803b042a130c319862d0a5a2ccc0cd867915fa18bc49985c3125a0cbc48f851b03060924248805d0fd9092601d8215098619e41b58afd1669091610a84c30c6618b4296819b02c6091453a4035842a130c319862d0a5a066c0b18a75006a09165238509182900d601d8215098618cc316852d1666124457e8067096612bc01a818b0a2e14641228317049214dc4a586b8848b00ec10a84c30c6618b42968b33092219e457e82bd00ce12cc257894b063e0cc41674035806a29d42808215098600ec31782b305520a84122828b00ba109415a8357033208dc450428b8076085426186330c5a14b45998491033619e41b58afd02c629d412482b5084a175c39d8743182e18f40c18a3f0fda0b6a124c4af096600ec10a84c30c6618b42968b3309222bf418b80670c5e12a415482a106d2092435c8237123109264a5816b00a2007a122c03514ea140401d8215098618cc316852d166612440cd8679070e2bf40b184b3095e0aa415085c30a2a17c402e8317048a08dc607824918260e8c0c187ed1229092615482a1042a08dc25784b30076130c319862d0a5a2ccc2488afd062e07c44a286b91225091610a84c300762bf433c836b02c62a5c32e8aaa80bb00ec10a84c30cf229d415e805d056a0ccc001405d807608542618679070e2bf453a862f05660aa415083a306ae066411b853c806b29d4280803b042a130c319862d0a5a2ccc24882b305520a8401a805d0a2e09141ab8199046e228a122c4af09660854261803b15fa0c5c319862d0a5a066c0b182a90542303c11b8c131236060c3f6423b867e0dac19c421580760af403381c38a1e13220b1c55314e901660b581588077016401d8a7480b301645368a5d0a06019c21f864902c617cc1b585470e4227d452e8a6d0a06274404089e6831b11e41398caa82c718bc31684a909460aa41508235087632ea09dc06300c21d5207bc5150a2e222a067c24511e901ee2158c3680bb11c402e403b94da12a42df8a5d094610e42158059007612cc25482fb06be29744cb8163068a2942025c15f029900ee01d8a470076297428385530856016452e8067019e0f3c61b833f068a0b4c51d403b94ba10ac2df84a9094610e452e85070c5e12cc254803b06be012c195805d0b9e25ba025ca5d14da141c2a9807b049208b429f403b81ee16fc15982a9054229b401d81c302c608540cc403b8096063401d82cb027500ee033803b14ba141c02c862f05ca25541b5828a82772974283813b186d0856488823a8277019c318862f02750636033804b0076297428386310c5e18b402e8957059630dc09dc5470aea29ba07bc067067e267c07b407b80f6303a07bca5d0a0e01642a980cf98860f341f08caf06d630d203dcc631826061c28d85d680972974554807b0696012c4f0407b8aa601ec5548c3914b9) (ReplayFast.packedGroup 6 0x1d943b8876d0a360c9454f40e59466029c033809b12b20104026827d0256037c00180e303f606ca071c76502fe1d9a06fc7690005019e053827d146604ac092812d12c6006c3cf821b0cce1e840bf87a301be019c29e812303ae122c29840a78256034c09380e3014e009c1f640e38256049c0698599025a1e74071880103a2049412e803b04fe12543b180a7196e18b2071c1270256034c3b180a7146614e4071880501ca259a29cc18b1466166409681270256034c3ce8763014e049409f8259092a200c0bf80e31009039633380e51971125613d87e081cb039400140a781a6029c093812b07db1d8c00140a787da28cc0958125025a049c01280a701a61e7404c806d100605fc40282530eb61f12053c3ed004a04ac0968127092a1e743d4825d014d12561f6802501321ccc093812b01a62002232c4d502850fb606983ec851f0ed44a382a50141029e09681270c6a043405380a90f6a11943d587b30f720a3c63887ae851f159c24a8293051e17342fc874b18f207821f6c12b025a049c3ce853904ba01341f684a7021914e6096812702561e7451981251002255c402817f100609ec0e581b30a7200ec12c85b687db01341f6496782fe200a4a3c04f128d258e00d821b12a9257e06f87c58f8a02ca1ddc3b5009e118c1b241d9877607620b9c1730285255612e803b039e25524adc1cf0e65256606f895784a631c24aac1d100351d6e10c875a834b06944d74951835a15c244dc89b030916ae06985aa929b02bc059845f021925265af842b16b5251e231810c83b307640504945871227124a1c453082211ec02e494193aa15ea195c347065509e611b827901d924fe0f988ea88db3244167841108d924f61a28b7e8c4b080c2cf421589a608522f1c5490bc50636312818c915b0af445645138a2622ca2c7c5490b1d1b4e28286d283730e640dc4889805e222242bc02f10ad0dee287837a9277024c00f46cd88421b3249cc0ff01d524be15d8c1e923700a439d491983ae151248ac1cf04be0662489c33f066923d61c18cae8abf133c2af48e582f6051246fc2bd12b92226288888890af144442b4201828a051c0b48582835708040d5815a8f2f143c3cb45d78a02175a466cbeb0a222f5a465c075003d1a5634a8192918f075405148c58a221ca2461c41b0b7523060ae814e917f10ec07748b582da050a458c6d310b62ed2369c5090a16300a11cc29f09560a9c11c86d2915f154c2a88bb889270cc424948ab8aaa22aa456c51118ed22ae2da857a915307c42d681450316057449d48a78b6a051c2bd845d88ba15da249c493136e05ac4a58159028a071c13d85c10075157e579816d028a157c0a148a58b8200d2112c22505d10e0628883808e77143c39d4215929626dc0e382149147140c61548a18aa22f6a44dcc5d0a41225e1c5837f00b9222e36086dd13060b121f9c3f3071232ba444c4370675221e2a98bd2910b097c2f248778a0a2e623dec55101010e061c08433085e1ef21c0c33d07020cea10fc21f0b7921d609386448227044c35948738a6a173a438c4cf09a63002437c4cf17fd21ae609869a90bb064442e466b86d619aa433c4d310cd21a626a8b0e90cf153426a8bc290cb13545e0485990b21c0a383c7070bad218600d834f0041217e0e98c988c6f0d3431b485d8a0a061a42ccc270c6d215e21b833c80ab024c02a483582d6254a419c54d17c120be2a88bc490530bcc16d48138aa62d32407c54d16911fb617988128fc3072c01d4515897a184c28a85ce8fbf0bac1f082e68fab03fc05847bd80521b8c02e837906710e061c086e28f4f08942de4799997a19e23c9c1a702a9175e2f885d68e7b12fc39e475b84ea00ea371c3530dc51d5e13a87568c47140c179897886330cf4311831887cf07ec1f381588eaf09dc0ad4747826604c40574743840a056239ec6130b3d1cee1c1833d09b60ce239cc3df083a02ba196c50b06590dee014837b06a60ce2398c2c7198a0d02396c5a705f51c961fc82e687870d1439283c3186d1c9628183450e451c7e5a18345168d1c4e215850718551c3642e86bc8e0b169c2d046e587062b22371c35900b91b4e21e80ee8d9b105c17146cb8a160fa20c6c12703191b0e15e87568103140c04046b98a062622083c027020d144e15c8512843b0cc410e416389aa058a1cfc2ff073d13f627e83388d6f153439e46af8a92272a0c4c0ef03111aa6281889a874f07141d3459984361662351c50d18ed171622885c489a3134457445cf8a1a173a34dc19105411a1e2ac8c6a85f7156417d4569866215a215ac41f0569063e115818e8a470ae429142ed882a0bb2145c461051519ee26a82ce8cf30bdc163465f875e028222ec25f08ba180a29dc2bb09910e9e1d3808d0cbe14ea33bc20502b519ce0e381b286eb04ac1088c96837306e41ba4667839209ec0a981b28cc72a94338465d80520cea32ac6130bd9194e1c385d48a77071429d464982f6050a088c501022103be097813101de281a323c67301f5033665480cc8c7f16542dd86338c6616e20b2c68702c918be2778c988a7f18bc29f463b85e2269231ac459021918ce15b86208c630744052462f85ce0eac657462d87da0ebc1dd85308c470cec1d4833c8c1f11541b2460b860a0b9a2f9c3cf0169178e1e889ca8a27115416883b10a25))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2af4215800e085211cc007112d086e00383808433001c3714183800e246a0c0c0070e7505c600384da82c7001c2c1413b800e05c209ac0070a2504ce00381628263001c1cf412f800e13f201ac007006904760038182820f001c65a405d800e017201dc007007503be016865280a3014431840c380560474303408b8a96175a032c695012100f60c5856a8017140c344400780ca001c01e80ef096204d40978131054e12d4255829f0186002c198823514b2041c4dd8a4f13a603b40158361068e27cc11c80870642298417b87dc801704d4099808b003605ec005408b807a04bc098821b0002022a061c065000e0ae426a8143018605b403b808b80ca00f407784a5026a0a9c25a82b1053e28d411a8a59020e288c04589bb196e274c1c88a5313e606cc1b881a3010e1f1a061c065000e13540a182b9007a03bc09782a7053e04cc05f8a35046e08d452c8cb70cce002c33b8a710f7a29a2005c2ad0562288c045817d0016294a032c03d01de04bc09882a7053e08d40c080ec807b281c0618219149e0ae452c8007146a04d409884b5196e32244e980650c1e04d45348191007a1efa032c34b14d100f6212887b0dbe18f401186d50ca204d4097813313e600f409d89bb00ca20fc38c83a31081030e21b80c28473133c45a4181854e0a7c0178234801704d40978133017e030400d81f307c205ec00540c3818604bc09882a7053e110411b802f01d5030e2528238801b0d2c0c88110800f001c00682e30005008e2858184800f001c006c2a7056210b40cc400b855a04d4158813302ba05f42e48078800f04d4097800700fa09441b5819b0016022c1568131054e0ac414f813307da02fc06080eb01da07cc1f0822d084a314450f86831479002e003808b1516289c520818b026a04bc03e825103360dac005868d025e04c40c0822d01d6284a005c12f0266305c60382df02a20f842e54007800e284c00389f70046289c0d1818b025e04c400589210301002e00389f70046289c0d1808b15160a7c3398135025e04cc3468c17180e283c0a681f302ba091c4e180c307c20b74006800b0f41091e09a81330035001e15382b10652022c14f8673094a12d41c88023000e062c12384250b8e08b44f5812f026203aa123c12f0262086e07680ef054e0a7c11a40078a16062c0038371144a179c34886dd048e086c43d4247854e0ac4194421b884a04bc09880ed1419001e285818b025e04c416c80070c9e1d5411681a30435001e1b68133025e091c0c5833f0ba200dc4e689db0bce068c3468c17180e001a1b6c12f0262208c030881685b3062c09a82a705621f1c0d182d906530cfc2e8819885b304bc098864f045a086e0758a028047022c25284b507220a7c33982ad026a04bc09882a7056204cc5208a1f147a27bc1b882d90f4a086c02b8a45067e140c2fa836d06520bac1f086d7180e030c0f9814f02ba003401189b885b304bc15382b10266091c0cc8135026204cc02b8a45067e140c2fa82eb001200744dc4007829a0b640034441894a0a9c255829f046e10e407743ed894a0a9c255829f07d910b625284ab004e10ec08343ed846a22fa171c4b1094a04bc09982bb017e030410283fa84a304d4097807e84370a9c158819884330afc2588131095604cc3a380b103e20f7a083c4b1094a04bc15384b5053e03bc083823483c307544d385dd00b907561ea83d900b905fe26788e4826f08a4094c1cf02f9049629182b506061e9c1ce40dd899e0372073c0bd02b60a0401d40e585e23322071c3471851037e20e80c281bb32941288146817b05640e4815a814f10543d3409b83aa029204cc137027215f203bc4cf0c9101ae10481e080cf0af46684045864a110437a86f108590106069804100ce04a409581270fde02f43fe827d025a1e6c3b08003008a1fc40e880430142197c1a784a1076a1fec17187f702461fe416b802f01d22a2419287fe808b04ac09480410ec2049c3f78a3300ce000c096879b00d60ee402280a1054a072c3f9817f0fea039c6384045825204ac09680410f361d8409387ef00ce000c13e8c9f008a00a409187f90902122c3ff87fb064a2842035c12b025201043b081270fde28cc03380bd0ffa000c096879b0fee00840ea86670fe605fc3fa88810942120424580a10ffe1fec171804500520b5c3fc83251511019e094812b008204b43cd81270fde1d84026c06b00050106053827d0082019c12c8125043200ec03b80990136037424a81d114662564026812b01c9026e091849d021901de02680a704b204ac0968a3312b209f4092821900760fb44aa809a80cf01340538a33025604b403380df04a6038c03b80e301be094c10d40e381be094c1528067009a0104053827d146604ac09685310cce038a298c04d0082218203bc75d013601dc001421b80ce01340538a33025601c403580e481c7026c05084a10246037407240df814e086c033804d008209f4519812b024a257c4a6803b01ba037c07181cb07db072400d421b809a010405382ab0546086c43081171299039606f80e381c6000a04dc7a10f3e05fc3d14067809a0104053827d024a16644aa404d816e029a020c0a7016e04ac0968041012600943ae80028083029c13e812500ce0134020809b009e039401d810504c2048c240848b0092000c095876b0ede) (ReplayFast.packedGroup 6 0x41449640ef88ce11bc23b846b01de24ac429892d0d8616c20c9c92b08e6214a046c23d04a60984499812d0092245c1d2825d113e019401c891f08c6096446d85670202078c22486270d3e31e4322874b011904161d48c9281fb10744068009094903be23b846b10a603844964091889a247a032c06504a6012448b83a504ba227c0de82611266096446d823d0202042c0488925015220342068211033d024632c86f30c860e940968627080a11242b386f7011b17e423385bf085210f4496406584a6012448b83a504ba227c0de826112660244004880d021202a4046892500ca247a046c46304a6096446d8261126603bc49885630426012448b840b074a097444f81bd01220024406808d025a189c14c81010152249422480fd096a119c32286f50e6a1bac2d982f707a503f602f80fc81df094c0248917074a097444f81bd01220024406808d00be04b413089330c4e096446d829908460404084810b0152249420284490ace019448f80ef0dea1bac1e982bf06d203f625083a90246248c031885281df119c02e81230752214c23b892280cb0cfc28d82c1059a2c7a024c25d04a6227c1308933047a0a64077891f0a3603f424b804909420eac1dc89230fb206f401c81930cb2023402f80630282214c4968123020a01920a0c05f00c6214c070812282770a8c14c863e820f18cc17440659246247c21283251652143c19a404984a603f417e892b01de125c03283fd04c224cc12e889f123e146c152813b090611ec2428923125a24d465d83250b86300c02480a5165a00e43ec40fd84a60984499825911b603f40838923075604ec11e8421083e203449882110ac610040f2413b82160172083c0fd04a60984499825d113e03bc48f851b089a189c12c88db054608f41ca80650276050406885fd0d9e24942ae89310832041a0a0c3950e9a1d3c321864508de11dc23a846b1256214c49a892d08261164070805d0a7a0ee402f87d9037a00e4046413b84a60a9409687d90772042405240fd84a6098449980ef123e113412e862704b2119c0a0874f027624ac241848701f9050624f825304c224cc12e889f01de247c28d844d04b2236c151823d0bfa1b3c2ae8931020f0ad40a085bc8113127c250849d020e022449a85c3125904ee2338933089a189c379813b125a120423e88531246049c1ca86f4827724cc313844d0e9e04ec49a87450ea61bcc24f8467113e146c2128cbb0b862ad437a83951246122c42982730c1a16042c68585120224c440384f3028104ee24f846709421274083848d01fb248c429839510e903be129841b027624b42cc8925077a103c077859904a60984499841b027624b4221849f08ce0ffc231862704ba227c12c88db054608f42418487090a248c4298935024e09cc2d185c3080617e443180fd0ea1103e077825304c224cc20d813b125a110c24f846707fe189c12e889f04b2236c151823d09320bf44958487090a214c49a82730b8617e43a287510ea618342c085bb09e6218c07ec20f037621b2077c253126203bc203840f051d03be12989310762118c0778583124903be129825911b6084c1308933083604ec49683ff047a15ac39785b309ae03bc3a58c7901f903be12982611266110c11e80ef0bf115ae22186f30bf2170c49a8485077b0ef4495441b8762118c12982611266096446d805d07fa108420f880d1262084407e8401819a1a7a09dc253027624ac17e83ff08c60984499862704ba227c12c88db054608f4233849f08fe120423e893510a6248c09382730b32249422485a3080224c42018863041e06ec6414403876213cc15a85bb0aaa1ab42be440185fa094c13089330c4e097444f825911b608f4109858505661cd439b864510da0e6c0dd87d910c6005c0e043ff88c6094c130893304b2236c2ae85630ace24c4492841b0ad501961298259047a097444f891f04c224cc00280650fb2005c09f40658a3606f403241938dfa064a17ec25305f9019601c806481df094c2e1893504ba227c2218627084a0a8c07742fd87fe100c147c925022702a440640ef891a214c093848912461214495849f08ce18742dd89310802168c17e83230baa03bc017828f0fb2018c1cd81128b47049c019804f0fb206f4031839b18b1166623183b10b070b2c08483688ad70b2c1ef455f8752022212fc25b04be051a29cc24f04ee00ea03dc55300f50ca62a9832885530aa40ad446582ae05641ce84650a6309ec00343578a1e0d5c097424b8aa2092c1a0415182a2302401140c5882a0312289c47115ae2b641788adc88e311c417a82f7177513f6370874c89b7121429944b581ae0172258c1d519210e861d0844d011a17ec379865889570d142a68722894b084433844958c8e1d3a236c11701d511060028670808b11ac1ca80448087034c2d580430035011e06980af008e09744a64437800231a2216c4f307db14a42d140c181a603021d1c5590a1a19521cfc3a9061a0b3a1c0c483059e0ea4156436d857601dc0bd890306170c2c00f4361854608844a6433188220fea194c42b18690c66369885b1162140c5d942e387560edc2e742d986f610bc02e4007800e2292158c00709290ab6003846c83ab001c0ea41e1800e0782153c00706310a7e003894284a3001c3ad40dd800e0372073c00701cd08060038200848f)) (q (ReplayFast.packedGroup 6 0x14344a242cf899622aa166c38d05c9050622a81408583134c45440178772005c463409f91be0af4001801d0052027a15acae11692021c58c42b385ca0fea156c48309b508fe031823e852f120c242852a852b0eb429942938c261112148c3af11390a3e20983b900b90a3620b80be81cb0f44072427380722c5a138c38710ad08fe01c8519074d01ae11f826300d61a5c352822e84df17142288494846b09dc095823484db17ac23f85e4806b09dc01a42698002021403f81cb0a7106063928ac907f2081433b842d0e8500b60168180838f130c28b853302fe01dc0e381ed0331099616982cf07560752124c4a10a1e0922130c1a31846179a04dc04101360ee416742538b26051a128c0ff191104ee2ff836481eb0c0c09d403f8ca2309c01f82c901ea17ca127c24f04a21124225882c84a3093c415845112c9093e223844d089e20c2090c001071e04840d8808484930e1428b423b8aa61c0a118c335053e32ba115c379158104de0f885ad117204dc2bd421187a2332205ec24f0eae02f4108421b81fe02ba10bc54913361aba108c5c1007504ee26682e705ca0e7c266813a841f034c05f41e38a0e0ca20efc15d0739075e01483568383182c1c082e48373116c02e41b788be0f7a0cfc4bf02b205140ab8531028503ae13a827d01d5064e1788340831b05d40a1417d89021a9a0b0c0290435052e1278250828311f41d4805c802b0ee400a413b89060ab2099c4d5092504ae14c82a50365048e1b882da822b0af444c41138a02152c383410f839206cc14d817c820f15242d48a8c820b089c0be40fd85ca0b9c1d4813281f7092429f40ef83e62302068c34d0e450336281834510b1032e34786c105b608ec16240a9933615b2050c2f1104218da04ec02f0301013e225804e8123019c091408f83ae18ba046c6130a1a14b2044c62704ca138a03ac39903721c6c1bb407385061882038c29d0c41019615c87390169017e2a68ae080a30c4443f404f846203ea00ac2a5002a029460f80a2809b049c1cd806308ee077a024c3b100b901061da80508067108c11585b88027165420a8485020d0026130825904ba094c15288db1266227c024891700121f6402f89250066004c28d891f076a0eec46f80a08027094c12c88db04c224cc12e889f0092245c00487d900be24940198449080a189c3c6823d054a03443a5874f0ea21bcc342804f076a070405080410026248c1cb864508ee0134429401380ea01cc469885304de06dc4368375041e2034009886280830014093812b05260a540208853101a2404038801311a6218c0a58160809f24cc49280d10e961bb448b8567089210142c4891e806700cc027891f0a36085c27e80d080bf0424129825d113e02240db88d305220a5403280090fb2012448b82611266189c1528299015201d44068923072e03bc02f885300e2028404e83b50882247c33286f880bf0a6412980090fb2097444f8089036e234c03a892301de0a3414a806504c224cc3c6825911b60a9402f892b08220234050806d000502363c682a3047a12841da808d123e1d643a7844d0a3617f4367855d126216e409d85810c2224d202fc29904a600243ec825d113e02240db88d300ea248c0778049122e0e5c054880d05220a3414a806504c224cc313825911b60a8c11e82a505ae03343a7805f095a0ed448f844d0a361acc2fe86cf0dde157449883ef0b0216e202fc0a1014a017c0028115066e19c2044c45f04a600243ec82a505320224233810901de248c1d7865f00ba01cc208819281130424032825300121f64024891704ba227c130893304b2236c054880d0112214c047809081130a9412980090fb2096446d82611266097444f8049122e0194054880d011202843c6804c811308440958627047a0a941c983b5011a022448f874f01221134429849b1982110404e807111a609a41388901019624d2048c74f024e189c11e82a504220a5c139826b04de24d448088d300ea248c1cb80cb014a001404840cb854608f425084ad076a247c226851b03c617f4498855d0b2e16e2048c2a50142017c33886611436043a047c12700ca094c00487d904c224cc12c88db054a32a404680a5000a02a4252880c811b189c1c983b501221912044c62707260ed404886b480cb094c0248917081a044a004c2530092245c0048405081a0a3a004c25304ba227c0328039123e118c0198049122e0e940de812d04c224cc313825911b60a8c11e8299011a24940cf80090196127c07e84430c8a1bdc3a786430afe023c08289230916022424488530bf224d40c6855d0ac616042dc8930820b12841d2806310a6121c49582d7121a0be207ec49f123e0e94496847b0abe1204495892310a60b5c031808f0cae317c1bb40cb8532094c12e826104b2236c024891700ca00cc44f8039123e118c04689251266067c0828923037a03f44968141074a0024047865b0cca02a4065880c8013002408940fd874a04b4313878d054608f4221864509361d643a78cc101fa078c49883c9125604ec49a85c30bf215742dc82ed0b022404136860c83c7189c322874f0e6a08f414c82130ac60acc35a85f90b0218242df8621126903f607e8924820b0e9409689330c4e0ea402e841d101a08440048105125a110c331419f88c6119c077892307520174208892b08d2) (q (ReplayFast.packedGroup 6 0x13540e040f987d60bd42c8832f01f101be0bd85af06da13e4185806f03b103961f580e4821b0fe41b3853f08461682084c2f3039503de0ae88b8809719e439f804a81d3079c25440e187d609ba027c36b009d0126189804881bf12e406f82dd077e0f1c38682c281bf1b143648c270db20b0c1e0887a811f0eb404740cf875206e2062c5b108a631cc06340a987a202a205ec59d043e169205cc4c30a5d02c65ee85f117ad02ae145860304b6282a044c1cf11a101c61ad867a80930c3c02e40078306143c1c182e50dca01240448007195e0fd41db807109d201ca038c54500e2145a044c4f1123101ce0a18257007100261a68008809f012c48e804e809b1cfc2514049800e0e0c287852f0a56013403940378e561c2c2d484e10b1d0026629869a800f0e0c024802d0a1e0ce41728335085e10cc47a841300ba0edc29586190a5e002417f830705c6215c25985e1057a176400380b103660aac0da80290256220c184810f044a0f8414782eb084a16fc10380bf0156093c394803705c22d8a01bcaff006e2f9c0c88b9e806f02e43208089006e093445b40898f821ea43dd87c3041a022205cc81d1036205440f881904160222058c1a707ce07b401d4007800e19ca032cb95167e068c5c0404f82be1392024c04f00120e0c42b850f005a0b9465783f507e201240c1817107620194098846308c202c405d80b9197614cc05e8234817302c411182e5195e0fc41908619017217ac25f81ed0072063401d40b98c3207d2027c38303060b9447a841307620c14032804f00ba118c4c7404f893a0da2004c383009e0a6415282a3017202cc05a86cd02160024024c2e5195e0fd4024400987061b34287802d066a10cc17288f500ba0edc171852f0a5602ec0d985db0012056205cc38310ae143c1e7863902c20b9403283350462109417f82e316c623d41f0838305ca0bac16386bf0dce0f342a88b6e80cb0b941658064809f013c1c1850f05ca02e411582cb046102e602783830c72058428782bd00ca0cd4229872907bd01ae57b869b16d5019617283b108b60da2027c38310ae143c05980b50d9a0584086863508c60cd2026c50f052e23d201ccca10332074c29740338346012a00bc16702d200ea00ac16702d2134c10081ef0075004e08387df04dd002603284c1035e01ac00b8033002a019426082830a4a06bc2f0847f0bb2054c2df81c9007608f42948149017e031c05c801305aa0b940b8857909da006409a80b5027215d4198810907260c8c0048039009e0134479404f809e17e42fb8449019d013e3a2874d18be270406f888d055e23ba01cc84b108e1eac421883b01ee09ca004c395047a00e410981e50d2e1a746428c7918be1a844e0874b009e031400480e103f22144426884f088e17e2070c85510a60abc41e4009847a037c07081f904d600240e28c9681c3225448382af1209031606280df0fa207e43eb40df88ee0dca062c7af03f21eb2027c127025a123c1b987b080730ad43db81270f821f4c3ed87e7037e0772019c065035e11fc0a9804f01722354019401580ca13040d7847f02a6157400a806b0067114c06380df01720a7c1be83de802b054c2ae8033050614942f085d9039200ec11e8149002a00e400bc15308fe14a40d7801705ca02e4032804f898201aa01cc395009e03142b389271212261401c87e2818b0e5448789a1126e1fac01cc2090071013e2b2856304261f94494890b130e00e60fc812d038a098c21f401580ca13040d78153002a01ac05f401582a6157401985290bb20e04026806509820a0c29281af08fe16fc0e4803b047a035c03580c701720acc0b8801502720c0c01c8561109223e43e6823f11cd00e642280cf0f92238c0318038809b14942ec839511ee23f40a981c9050600ec11e85d9035e2364106804f0bc22374131840700ca130423f852901ae01ac06380b910960acc0b8801511d21f3c223804c80d705f40748002809f02fc405817d01c2013c4124065835e177c23f8153099214ec05c817d01c210c4035855d00c900ce2dc8033018901ae0d7815308fe177c29d84c9017205f407085e10bb216fc0358777049a1e3a035c1c9050600ec2ec815308fe177c29d84c9035e149415e85bf0a5209740358330817302fc05c80c6866302d40858101087501ae15e8453066210ec06380e100d61e24126877484bb0af43c083870f0a1e1c12e8453066210ec06380e1049a1dca12ec787047a1e0c22485f90e9a2704157877d04ba02d21cac62b0c4e18a44d0438787320e5c1cd88e1002e1f2a06fc41101bd0e061c088ed11e215844794381870e0e044be43878aca159c4c043818ac625fa1bcc5570c0215da1bbc3eb0e2d0dd62758490869f139c2d38c2f0b41072e1e88730836f034c4db816b004101b605980af0b0e06da010c021003601b40e5834e86af14143364337898232da199c2f30485088611085388653009c49c431187ba02ca053c6130d0e1a8c053859e86070c0c18888bb0ace233a188c5650ac622f2181c8931122158444741bd8a9a154c5f74039837a00e41d042fd89060cca053c573014d0226093808885f3141444d42ed87ae25020fcc26303f109be2a488d6809f1024027407b8a0e01ea061c4a101850936126826e83830c140e042d988660b62174c2bd0f2d087641a821c85cf) (ReplayFast.packedGroup 6 0x704082812d173104162d688b905ba073c082412d85960d6409388af025a2e8a093c2cb0342049a124cbc915b6013c5ea412786b20dbc26a812717320924024c3510cf60b4c1ec804886a30d541a88049096106360878b60824f052409381bd06da14041ac866d0e16301c60b836f031a143c5688b97009e2e6a0c6c66d0e16301c60b8bad17562b4c0af818d05ea164402784e703e60f84261870486ff148c2de436f8292049c0de835909aa140c1b941a183420d640eec007173106862818149024e06f426a8ac907e60dac4c68264825b2e7c2158a330a0613545688a3717361de40c681a10e0601ec089870106de077409642cb87020d641b382cb1732156c28788fa85970d9c165835909aa140c1bf438186ce0d641b683810a022e7c5cc85f104761c542878b61005e04bc19f80510a3a18741c288c887030db41b381bd06b2140426a837f81ea0dce0ce8b9686db0d645d14369870a14ca1b3c3dd09a222e433f81f1015713cc055857886b30d6441c850506c313541f4435989aa052409381bd0346141427d87488677068c26a82c106750cf626a86ca867706f436543398316057413041e58a0e0792188c54d028104ce256813281bb05e406e42dd83e20c420bcc17905b904b62a5812c83cb154c0f2433587a2228a198c69315e23052124c61d04910cbe57d842512263042028c35106aa0754028805c85b3120421c42198a1214145fc40298052144416c833b067a0e1410c40d386e2002a010c0d300410b3e1978503059d0cbe43b8bd6864b0f445cf431396361424582430f8aa62f72182c553178d0be618282f917450c262a88ae2854b0dc41524307807e1b52182c5090a0a2faa17cc5011739070e15e81c285b7045403742af86d621cc17c40fb8d462f4200cc01901f50a2e37f841d04350606003806e81f7060407d4267868e00fa0e2ccbd0945040643e81c50d820a941928c1081e300ec08e810101e107361b58836836b07fc06340c388fa030a00dc093003505862a98ba281970bcc065414187a20342099c3b50282099a07cc15f01f1013e17a804f05b5032e06584ba821f00bc47f40fb8e4a0fe410280fa80df043c0b08b670576000c0158b431732327c5898133170a01bc5ea8bbd036a12e42a8854d0aa62f6c5ec8537119a0d3418241b582c204cc5c28b670576000c5cc802b1686327c589821f17ad04ce0b08b67057604cc4db8bbd0336327c5eb8b13061e0c1c5cc4161821e073415d800306120abc0b08c9f0056142c03781b505162d140d1832f058220ca145c34700f60cbc145881311aa203a145c54d068e142c1828beb11aa2f9a0dac1b50a9a154c58c88d5163506d61458b1682c30aec0e6831302c20d1c03d8b71065e23540da432f8a160a82189c50b03460c4c16081b486270a2c5b542af8576000c5b18c9f00562c3c59f8313057615442a98867055e2f1a189c6cb043e2192184c2bb172a2d8464f8b05068e01ec5d183090542140c5ce43098a9a23545cf43058346064400482f909ba0982150c3470bd1073608782bb065e142c0e682a1193e0c14184854d0aa62e2c46a8b8e86130aec64f831316010c1615d80d306090a865aa849309a62dac5b681b5068a2c720e6c50b057601bc5b18b81193e124c4db816b061e2c3c25e84d3033605641848bc317820734213819105421d54609836b183632bc295859b17890cbe15d8b9516f6124c2698b61173e2e7464f83d10a9a140c0688b0485fb07c417e4321869601ea189c3470a1612ec54e86c106d62d4c26c430f861e0b9200cc7250e86081400c8366861f26dc0b588ca86170aec351430785d60022026c04d0fd10c164db816b0042000a056c0ad05c101c617f80708253051409481468607149c2ce42fd85c202d20efc1db03bd0b860a2895b028d0b760f38ca485af142c2838ba885570d1c155401382b6055c0f9815d00250b3e2858b9c85970b2c2a5854917e10b2e5f6854f17dd01be15d806f00050b0e2aa82c28153153405440a78ab2029a163c22706c1049e0988126815711840554131826222e2110c3ab05f907260e482208587133c453413789a604da15ac37f158106e635d81b90cd90ace2a88be2853f12e414f42af8d462f12155c88b09750a9e15d8cb6854b19b461a8c1707920b7a14fc5e9078a0f2c6144297983e2c5a14ac551174103be1f082eb01dd0a3e08e8119065103be3c580ef11d50a2e28183c285070d14608869284bb14342ac8613110a0972139c6a3169509be2868613052a0232135c0310005097630985590a1a0e8c2f284570c09096e2a8854d17d9093e2a68bce849b143447d41718a0605c211fc58b0a6508f62a68b18846315445a5422b857a33445b042258052144415e86a30d0e1cf420a82d90cba0d64153421f8a0a06443a442138e5a139a106c54d178508261bd8514840315445e841f986e220a20facc07182e184c286814f029a07cc0cd86870cd614ca0f2c42b038907661e88712839715340e2c4bb0d821ba41218c3505ae2bea0dfc1f30d0106e61e282c6836b15345b641b396da2dac0d3c50307a212aa0c6c15f0d8d060e215869282fb0dac0424171868a2a3a0b0cb31183e2bda07ec0fd0cf504e6347813587d6264a098c1f109a20064188412d822217c419f899f0add049e26a855503e20f741678136821f)))) (q (q (ReplayFast.packedGroup 6 0x1cc28282cf17be2f345a38be705e2068c1e8821100960f841f58adf17d2030447580f904fa0242039c703184e01cc5a28b4110122d22039c6d10e2219b460b866f0c7a312c0d18749141e315461f818b048206ec0f9826302ba082c09f81db014e01cc0198081179e178c5e840818c76064c1f088eb15c501ce5e58a6314be2f845f186b1015204d40b240658cda1c2c60b866f18962f245a18bd50c76283c1f0893f0491013e25f8b9917362e5c19282f119920f841f58ba100f2184c34382fb02be02f40fe818f06ea2b44256809e8053006c0a4804f0052019428282cf17be2f3415e82f10d462fa41f5821119922f9c1e78557042501961f4866d168a2d045a18c1705e20af41a0827280532e645ce8b9b172e0af417886a317420fac10880a1173e2c142ab81f105da00a2027c01b009e019427f8505059e2f3415e8289115a2f9c5f4810901ba2b7a032c00f07d219b4368870316822d0c60b86e7184e0af42888c7716960fac12582df14f20dac0bf832f03e22d22027c01b17322e5c15e851118ee2e8415b8b9f02120374568401b803609ac007832300de0aec0278cb716c5013e0078b950a162cfc0398064803709ac0078b9501de003c5e0850b04aa19bc3368c4b01022c3c147850d0e16305c0078bbf177607d4027815d15ae006c49d80db05c60c5a12ac00f17820954147c7bd178909560078bc10a162eec09783570cde18f409340ef84d6003c5dd8b3f172a142c12a84cf01de0192137c007177909ae137826a850f051419c814684d7095412ec00f04d6097212ac00f172a2f04282825484df003c46f8bbc84d704545de425d972a219459f821f10d101960a4806515ae1de45df4255801e2e541f48b3e848b0d141a38b16844f058c0a1421383e22b1c09b40ef8cda301c25d868f0e1203bc09140798ab201e20e4c5590525053e1a281c1055e1d5203ac34504c219bc60786b90d2618f4387846b004601d4290407985e2184c03c81f30d0e167c1f085a707ca19d203cc14f00f219f41f086fb042507060cd81b1811a09bc42f41a997fa2fec1888b2082df06c408f807c825f22e40ba81f10aae05e426785b506f2184c312803a81e3143429785330a86186407840398a1a00e4299861902c5049e267804903ea08b40ae8a91028504460cd81b1035230fc01d815d04ad037603b817b038101ce26786ca8093184c2ac850d02de09740a3403582f2133c13b80dd039200d40a1400f848a003c0038049172e012400782b912ba135411385051799003e007826b02920444024812704aa0df41c682cd09aa14344a782e70a5e07840d4807307c604ba093c2b900de049a135c00f009203d412ac2b9024f32dc5b2400f850e0444135806f09aa0b3c0e3800f00e207842868254801f303c36c866d0c9a049c59e8b05173a2b44043800b06d62b445cd815f16a6003a093c12707d22bd2143c0f504d5071e0e38b4284d713540248b971792097e3658b4084ab0e24126c6170a2d049615c84d509921c9456483f9024a0c0a024c049048b044415c814909aa026402842358a9a2f9a05cc50b010319bc31e885d045a1a6c0cd850d181e1c3c0c8834b186e2a743548521084a0dac2f78535017217aa024c0490572257411a811100920ae465b8b6716c22dac0408b6e8093044415c814909aa0264028804881a715345ec404980920ae464f80d283af0654147816281a7044402484d50572034c59e81d710ae2d1c1b58357182e0b7c1f5827283af2cf45a18111057213543518b4b01022d1a069c049021e08d40eb833d160a2e841bb86c90db2034c5ce41d789aa071e16783e9173102662ab8099038d04ee2d581428093044426a82b9029201242a3813b00a2071e1ee8131026d04ee0248547049a044204cc4d5013101260248b31027613541f48b608277075c167409987ba134445c81f109bd0146351825a8093044404c8051009210cc250849d02620e1430b81c704a9012626a804881f3156424e84330c2a095204cc2b904d5014615c811109aa1a8c0288149020a2da45b78ac501f22db2028c11100a20914186823504be151c12d83dd0b5a22e433f813b0131097e0288b6104be142c5b3425f96c20d84598424585a20f641ea867b09a201440bc84d506ca0ecc11a85b909e908d615c811109aa1a8a0e9c54d173d053614c81ed01b901460a481110a2205340bc84d5057231dc028849f0b7210cc1228433093a14440e9861b0a3e08d41b441d3807605d40a181d309ed091614c81ed04be037430b8cba829b0ae42ab84d1048a22e2096c14f029a07cc0cd82868223044409642cb996e2da2163c55317d5089e1f48b40825f13540a382b9000632dc023812e825b2e741638149044e06f417c88df02590146028867b11660c340ea42c7858e0ae465b8b6a858f2e7418c8bd706762d1a0d0c42b10f504be26a812e825b1354093c3e9168d044615c8127025a2574088412f83420e72088c149044e04b45a68b49167a075c2878aef0322044419f8b31005e04ba113c13106ce04120d0c2c702510636113821a825b0ae4096818d0572068464f8b3083432d0c1908aee831b32dc60f818c825b0ae40968b4c831b2d9c1908af6825b32dc5b84127824e04b41ac818d0341070608a85aa83430d6445784d506320dcc5cc412d86b20b2c26a8149000e) (q (ReplayFast.packedGroup 6 0x2c42b7405f8dfe086c20e83df08a6116c024819700d100d60248069084a19a2014c03500be01bc014800d00f210ac3498be680f310ac19a86cb03ca2d1c4978bcc80532f6401a805f00de142411d8701001a006c0078b670162071c35b892f03b6013c014814680df017c01a806500362fbc285801b07a212ec3608c1d17d5019600d8bdc80bf012c01a800d173210ac2838b9f039601365b08721172d012e00d8ba2809303fc01382790e4d00e60f68197028d00d601f8035001a00e4007801b05ae0fa4215807b067e2f0c02481e7028a06345b1404997822cfc089822d16c60ca4034811b02c500e6007801b178d00d60078b9480531bfc10d80ff004a05e40b1811b01ae0f7c22980ec801b006c0078035063200a40068039048a0a8458b807b034e2cba01cc4cf097a00e45958b2707a21e645b383370066019201cc4bb0d822f64188824310de0bc417b81a900de2baa014c039063200a41228049162e2c2c0ec8b0c809301ec5db8311176900e65d38ba500722c1a016c347005900d601a801b001a012400d8319009601345888af7054e0fa4577404d80360c64150404b97920fa45a182a716cd012618c8ba317320c94582842b01c500d600d8319001a00d45ec82a1163100d600d831900920fa418c84bb0d8200d40f282a1163500d65a18b67101200f401a8bd480932e8c0f28b98806b045c015814d006a08dc042807d053a09d41d7820f014900f6408802b022e11b4081843908f60304061400d801e2f0c00d800f172a2f045878bc7001a2ef201cc3211751006e01e8039099e134c00d81d30092096c007820d10660bc446f880f034608d4004823d041208941b581be8093001c127403d807a012401c84cf09a6006c02681d3049e20cc037892f00be203c0d183c50095013601e80490072133c269801b001e151c127883304b6034c037824500be01340f9810c809300e4269801b007a01e4024808905e22f9c1a28080811300e426784d31066006a040c0df03a501e62a6801a8093006c01c84d301a500f601c84d30036003c106403980720af400d84b900a207c401e8295050e237c118403d915a00e601e80390036012446a8200809300f446a8049007a16b40c58039001e2eec5cb812f029e2f32024c03d007223545e4403d8072006c12d830b049d00e600d84b9007a16b445c815d0072012403c80a70582066c0d882b305e2154406f834517d101e6450807917a9012604f85ac807300f445c80890b5a065c0f8801b0a8e12e40078179010204bc0bd8163052a0a1c160819b0a1a0adc30c803905da14b41b5808f0a8215dc2bd85ff079e01743f68121158500f6044801b001e096c106803d106601e40ae81450286079c0ca80490296072201ec01b03a6096c2a384b902f214343098049045a053401a808d0a66150c1b5803b04ea167c2d284ef07c2050c01e82de8113022400d8547012216b445c81f102ba073c05080a9033224541518379118615f2054c4b900f207d45ea8b150d761b5c1a382c907820caa053cb9b00f20a52050c0910b5a022404fc01b0972003c4178b9503820b02048c0890036003c12d81d3041a034c419807902ba05140a181e7031607240f981c102a10226007801b05aa02040bc85470972052404885ad117207c40ba812f11420a54143850d013e10940f882ed117216b40448199122a0a642be826d040e0f3c1fd80c501c6174c577409f81120622048c01b04b605e400d85470c2601240a68035011a150c08e819918e2050c277859e810320bc097820c807f003c5de402d807e1c0a014cbaf17620504584401b8052006c0168080806701bc56d402d8576027c019892f005a32dc5b382a115ed00ce04f85bf0cda19bc603863d0142134c26780330122068c3a48a0f18aa30fc0dd820b04c6090411786a5014e29ac53386aa814f001c337863d0d3601bc5628adb06622afa019c033000e029a019cbdf00662d1a053c0a71692069c5a140a78c7a068c019869b12c22da2050c4bb0d820fa45a38b31050602745a1409f800e0b3a048c18115850206014801b173a020428181dc810312ec5b0809d0d820a0c5cc407380760474022c11b065100a6014832300360b3c02284bb0d8201cc1418bcc80e70c8c167866d182e006c04083c3054201cc5ef8b6b06d618ec0c983e1052e2fa42e98699098207f4088408180360c8c167866d180e05e404082a107862dac58b80910b5a22e40ca816302ba047408d8619025902461e1866d0cde18f40938be702022fa2040cb9d0c462b440bf81f1034e2e7a022c323059e01140408b97179a2d0410f81a316ca0cc4588408186460b3c0398371168e03345a24073964a1ae45ef4045899e011412f8b96808b05e42678323059e12ec36e80450d960a845a38b3115de1a4c35c8331004e10941b5819b01e1011659e8171173900a600d8029008a130426988df059e2f5c5ec8311183e2c4a022c0290036011446f804f97920b3c5eb8bd50cde19b43818b251896305c3858c2706d618dc5898c1f098a0924074811118490116014801b009e011428282cf04e22daa022c8df0cda305c5e48045117204bc0bd8bdb026a2b6a022ca5714b61c0c61386d10dce19b460b866f0c7a16fc5ec812717b60fac17782df15f60114608404f91be2e62014c01b0052130426984cf009e) (ReplayFast.packedGroup 6 0x112013c29b004d012e025821480af153405f404f982e1c2c1a740498c9a0222022c1ef06f101062a68b8a805b0f440604027853209f4073401583560052000c0ff004e000464a811500020124016849d090211f4194804100d231d40a384af04d2307a020c02d09020ca423d8435000203fc0138197046e03ac2e9402d884a0454000800d008201a40cb80450862114c3ea86ff1166088c0f88cb7009e045c0b1822d04d21d5c1b58b851716016c196802d127a2df2022c04100d2000402b80950092045421c805d0516079c08e804502c501060008057012a012408a801d08aa31d40208439007212bc03940578092045407f802700ae1154045835e8093000407f8027012e04cc02b400181fe009c06a80011912015c0cb80490146115425083530871028e01380ff0002015c06a8c89032e012422a8911022a0d7a000c115000203540698455076a24441af400181aa01a406c81970092000405184a709420dec21c40d5800203540eb825101b6231c1a4814281ab03540f3821a8117009c07f808b03aa017406b87d481170d6c02b83b90cf5016e36d87411712022c5c7404f81b2000407f8027065211b408c805b0076129c25680d503d6013a06dc251076a01a206cc0ff004e015c0e8806881a7009c02482a30532058c0f6825281a30bc404e407780ee0712066c0770555032e03b82a4818f01dc18840c580ee0672061c0770e11030603b8798817f01dc08040bd80ee0a82058c0770371004e03b8012815701dc06840a980ee2be2053c07701c1028603b8216813f01dc083409d80ee092a04cc0770c75024e03b8722812301dc61b408780ee302a03fc0770cdd01f603b870280c701dc607406180ee1482016c077064d00a603b8184804b133c04c80868003000464f401d983e000626080e909820284012802900020a0413e828511d6131411f4001804a0aec04e801d0002083c14c84c5056214ca00ec0250052162c0604001801a023401280291672131c15d8001098a0af400e80c704f609fc13a802d0a5a0eb41c8847d00fa1dfc3bd80610ebd00b62628532803b009401680d908260072016c58b001a023459c84c70576000426282bd063a0fec23d806300fa00b4156407d8bda03cc4a440638f2a1dec031875e8053024c08f807d018e0a3403f402580020244049816f0982058c0148025028d024604f84c1012202860b189c90051024626384c50406187c2d280910a65027e04684c1025600a4140809e805b1304046812b0059027e101820e813b09fc04e80c701b20c7204ec28504fe02fa048c2bb057a0fdc1108291072101fe15d800100fe031c24183fa811f01dc4d2402584b2009203ec00104f609f403e408d8982124a01fc4d3101e2d24267808d07a201dc01f408d89aa2cfa044c0770cd9021e45c81f107ba0b4c05584d080f307b403c4085807201e2040c16d0e8501e64da8951007607ec4a8801702b101de03b8505059e019c5b5407784560b3a00ac4d3137e00541134075857a000a037c00d17090196098810480bf15445c6405580ce2d52027c3df0fa9013658c8333157d012e0bb81e8808f062c505403d8982307a012c02500a9007e26a801e805b09dc014c03b02c605ca00fc17b00ee0c5412b8343003d006e26c8bd8801f0bc4016400d801a12e400d81bd02c2134c0f88287001e154c40982a716e1003e00d800d037a058441c800f060a00f418788b90036154c443802902f62f9417880df068a0b1a014c01b029200a201ec01b001a06f426982e910710036006804b007a011c0f884d3057a006c0078bc70a120a1c4ae8b3e808f00f402585ad03e20034023811511be22e40ae801b009a14241898ae5169a001c04381a30c962f4a026c8df03e2134c1438ac31662001c287802f01962d02014c1f1117216b42698555058600a2023c2bd000600bc023404b8036003c01e804b0432003c025803d001a0c8c46f8b3f04ba0fa2025c01b05f2003415e8115000600bc5b68af706222daa01fcb450f322b0a01ec22b001900d604e8b60805b0bcc56a4029825204dc114845c801b006c00685ad00520c642698039117205740c581f1001e00b401a82610cde303c31e86d9007a061c116803f16c62dac1a281a116e100fe37f804906520f6c16c403d801e2ef45a1892f009d00d600d800f172a2e645d18183173900b600d800d0b5a00a418c88b902ba062c0f8800f09ae05e40bf82c302c600b4130803d007e00d42158693168e2fa4012892f179a0b0441b811f033605f201acae5006a2faa01fc8b902ba16b40c582610036003c5e38bc5167e0094160892f023e066c5dd81cd010900f65ed8bbd15b62d0c49784bb02722f2201ac62300e900b6006802903e205fc0078b9517322e745688623009900a6014803d001a00b4215803f0d262c5c28585ad031607c401a403f805a00a40078b0f06422f02016c029007a142c00685ad031607c400d800f163600b45e3403d805200342d6818b03e2003c025842b0a0e2e54582803586560d1c18340299732003445c815d0b5a062c00d80650a1209845a1866f0c7a061c5b3822d0079003600d80290632003401f805f0036003c01a8b7108561a4c5b5405f807e006c0148319001a003c5b1803580be07b409e8034807f2f6400d83190da21c44006803f001e0f445b3805f03b6))) (q (ReplayFast.packedGroup 6 0x4c261833f001a000c0378091096e003c17282eb011232bc20983e1158203d40068003171601bc00a8b0101722e4c01b8b90802b0d7401c805c80270004001800d09aa01bc19f843700b50026002800900010046006800316a90026006800316aa0034001871d16722e34001800900ce01ba004c3eb018500160008003001a017a001c0030cfe0f742d681f100f2014c05a400389aa0ae4028807f0c7a003c26a8c6f0006056c0cd803b005207b40234003840a001400580fd00061354249846502a6069415c8c1f056a029453b830104720e2c03281ed0216075405a400580060ae460f82d5003a00144da80828007002401380028013000c123846502ce151464680070062054c07e82ff06020aa41c480708007135400188ff02d6010c4a54003801607cc102824700ea000c5a48b4b014e2d12001c25b09aa0314001806716d2002457080a715c5002603382f5013a2dba001cbd917aa029c5ed40018022007c1238001057a045403380030012004c00a819b136e00d428980a901020f3c04b8b6c802b003c0098063182601aa004c00f0cee00640db819b0a262bdc0048b6a8003003c12380170cee0064102819b00b2144c0008bd7001200bc5894001801e091c289800b002a06cc000801b00461af411e886b0469005600785ad03e2062c014868d0d221a2c60b86c104ce048c16283450e3e005458b4017801e091c00b819b004200040168033117216b40b5818b00521a4460986c100c615441598309104e2fa2019c25b00fa309c5b58033104e2da2019cac516da2dbc16d8057001500b60078bd517b622840318c130052062c2d68bd907a2039406080330015008600780170336091c009802100c6304c014818b0b5a008c56d8bd5005a2f62011c07d184e006c0668b17162a209c55f401b8016144c26c804c802f091c00b8013136e00d403e8513184e02a404083cf012e006c58c4017848e021400084d3007a055c4db815b0ae2096c00b803f011208cc60b802300e6002a01ac9b702ae056c011816700ca07b403680b3015e134c056402381ae02ec29f402182d6023401080028027151c12d883909a622e42d681f1137e0bb40fb85bb0089004600f82470022004c106804b001e2f0401a8b0f00f602e45e34011802622e42d68bbf02ba05ac0c58ad70022151c417800f0cee0064102819b001611c40244011801e16b40c58bc10026018c6098023033619dc5e287bd0021012e0008b628093008c027868c806b109c5e040138026091c5de84d304de070c174800b0096151c5e283eb011d004e123820d177a2f045e1800f177e045458780630112304c60b869b033619dc5e280130016029c1f581f30b2205540b58ad6803f007c034402b801a32dc5aa401f801a00ac5c7801f00de00d4006854d01362e2a01ac00d009201bc0068b8f01260cfc4448b54803f00d40068001003e2c02015c02b00de003402a4049879e0f445c580350002025a01ac00d16a900ae0068b55000201ec1a3800d160100465e38b63060a10ac0008c3b161d003e015808b01ee091c01a800b001e01840088547052a2e6c102804f01610046007806101520f3c03b800f011607c405980c90092004203bc07715a1003e03b803500160184123800e8117003403b8035001601840e98b9f0102003c1798247159902061e880a880ef01dc015804b03a501de0068b7b02d615a401a800b00c21d0c5d083eb01322e6a01ac035010201dc0308b99017a2c12040c2bb193e2d8203bc00d16f6018415f8019052901865ca8061010201dc00584d700ea074c04580cb167901d603a8078811708ac5cc4081857232dc5b04077801a2dec232816902ba03f417584d700ee0dfc5cf809f1742081433b8ac907f20fb203bc02700f101865cd8247005700345bd401f868e0a7c05e400b979a0204045809516222eec00580c70156028c5e7400b81162c4400f84bd0102018c38786d918262e5c0c8834b0d36002c43c8060803f0254040808b0056007c5738b2117e60d3406380ab00ee2ff443880a3879e0bf204ac4d50572022c5cb802b001a2f245c18b11069602545e981a10daa2d943288cb71682312410e8ad8812b022c588802b1792020405c8b9681031544127888709a6020415c80fa8103022c588802b1792221c5e6834b001a2e0c100824f0102134c24985510a260d8c18d879101f501d616e867f09a204c4210835b063d00be0008b66805701d40178b64803f00345e48095003e045401584d316222eec5e680c7179d00ae0b5819f0385007e04a88df02d6045426a813a803b0074006801f00562e3405180d100d1028e38e8b54805700345c1801f803e20d456c401f803a20d45718ac5005623fc0688ad6803b028c00e808d0ad20b2a00ec0a3003a003405b871d003e2d7205bc8df001a2e140518b83171a2e045c3805702f622e45c540a3801a2b3c1238adc81370af4462403b835a00ea04bc4d305f902560338b588107254c0d7847909aa01940f68a0b05c202bc04d80b5083a02dc041838f019e099203cc4d507ba0bf2038c05d03aa040c03c80b480731434126402789aa00e42328071002e078401383f50369023e289808e8077005c3c9803a811700045b24073958a07e45b34069801a2e02032c1fb03fe00ea02dc07b171d0096012806480a301440de404589a6) (q (ReplayFast.packedGroup 2 0xae40158b39004a0104062800b159204941b5855903c62e3a003c001021e004400040058012002c00380010006009400080030012002c006800518322e1c0068003171619ec17588b3079e003c00680031719003e05081df013d001600088ff067e0004001806f000a003c1b58086801f0004004800b000a) (ReplayFast.packedGroup 0 0x8003000e01bc26a800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21930 : (runProg 6 (evenMask 217) (s21930,get4 s21930 0) p21930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h82 h85 h89 h105 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s21930 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z4922,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1404,Z6168,Z1404,Z1404⟩,⟨(R u48 Z2248 48),Z7805,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3191⟩,⟨⟨(R Z349 u67 67),Z5413,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1606 96),(R Z6552 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2431 112),Z3505⟩,⟨⟨(R u74 Z703 74),Z5659,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1846,(R (R Z6960 u25 25) u89 89),Z1846,Z1846⟩,(R u49 Z2686 49),Z3764⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5835,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2014,(R (R Z7578 u25 25) u89 89),Z2014,Z2014⟩,Z2999,Z4440⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5101,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R Z6404 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2286 112),Z3260⟩,⟨⟨Z403,Z5462,Z403,Z403⟩,⟨(R u96 Z1647 96),(R Z6612 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2474 112),Z3572⟩,⟨⟨Z770,Z5723,Z770,Z770⟩,⟨Z1870,Z7001,Z1870,Z1870⟩,(R Z2757 u50 50),Z3830⟩,⟨⟨Z1154,Z5869,Z1154,Z1154⟩,⟨(R u48 Z2045 48),(R (R (R Z7641 u25 25) u85 85) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3049 u115 115),Z4737⟩⟩,⟨⟨⟨Z275,Z5214,Z275,Z275⟩,⟨(R u32 Z1521 32),(R Z6462 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2350 48),Z3333⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5495,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1723,Z6722,Z1723,Z1723⟩,(R u113 Z2509 113),Z3639⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5758,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1927,(R (R Z7119 u25 25) u89 89),Z1927,Z1927⟩,(R u119 Z2872 119),Z3870⟩,⟨⟨(R u32 Z1218 32),Z5996,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u41 Z2089 41),(R (R (R Z7692 u25 25) u89 89) u118 118),(R u41 Z2089 41),(R u41 Z2089 41)⟩,Z3106,Z4810⟩⟩,⟨⟨⟨Z308,Z5368,Z308,Z308⟩,⟨(R u96 Z1561 96),(R (R Z6510 u25 25) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2388 112),Z3432⟩,⟨⟨Z648,Z5613,Z648,Z648⟩,⟨Z1796,(R (R Z6836 u25 25) u89 89),Z1796,Z1796⟩,(R (R Z2649 u50 50) u51 51),Z3675⟩,⟨⟨(R Z1010 u18 18),Z5787,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1972,(R (R (R (R Z7423 u13 13) u25 25) u85 85) u89 89),Z1972,Z1972⟩,Z2958,Z4052⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z6080,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2189,(R (R Z7720 u25 25) u89 89),Z2189,Z2189⟩,Z3147,Z4875⟩⟩⟩,⟨⟨⟨⟨Z159,Z4971,Z159,Z159⟩,⟨(R u32 Z1414 32),(R (R (R Z6308 u13 13) u25 25) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2255 48),Z3224⟩,⟨⟨Z357,Z5417,Z357,Z357⟩,⟨(R u32 Z1627 32),Z6569,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2435 112),Z3515⟩,⟨⟨(R u74 Z714 74),Z5690,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1851,(R Z6974 u85 85),Z1851,Z1851⟩,(R u49 Z2699 49),Z3771⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5849,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u119 Z2020 119),(R (R (R Z7583 u25 25) u89 89) u118 118),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3009,Z4508⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5154,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1457 96),Z6428,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u41 Z2307 41),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z498 74),Z5470,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1651 96),(R Z6656 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2479 112),Z3613⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5736,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7011 u118 118),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u119 Z2833 119),Z3847⟩,⟨⟨(R u119 Z1184 119),Z5914,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2058 112),(R Z7651 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3054,Z4769⟩⟩,⟨⟨⟨Z282,Z5244,Z282,Z282⟩,⟨(R u32 Z1533 32),(R Z6484 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2360 48),Z3341⟩,⟨⟨Z565,Z5501,Z565,Z565⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6784 u13 13),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3645⟩,⟨⟨Z936,Z5770,Z936,Z936⟩,⟨Z1932,(R (R Z7125 u25 25) u89 89),Z1932,Z1932⟩,(R u49 Z2895 49),Z3875⟩,⟨⟨(R u96 Z1232 96),Z6024,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u41 (R u9 Z2096 9) 41),(R (R Z7697 u25 25) u89 89),(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩,Z3112,Z4831⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5373,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1577 32),(R (R (R Z6514 u25 25) u89 89) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2402 48),Z3437⟩,⟨⟨Z659,Z5623,Z659,Z659⟩,⟨(R (R Z1817 u67 67) u115 115),Z6853,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2666,Z3704⟩,⟨⟨(R u82 Z1017 82),Z5803,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z1976 u118 118),(R (R (R Z7438 u13 13) u25 25) u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2967 u50 50),Z4080⟩,⟨⟨(R u82 Z1348 82),Z6100,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u41 Z2201 41),(R (R (R Z7725 u25 25) u89 89) u118 118),(R u41 Z2201 41),(R u41 Z2201 41)⟩,Z3155,Z4900⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5053,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1425 32),(R Z6317 u13 13),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2269 112),(R Z3236 u55 55)⟩,⟨⟨Z379,Z5440,Z379,Z379⟩,⟨(R u32 Z1636 32),Z6579,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2461 48),Z3524⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5707,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1858,(R (R Z6983 u25 25) u89 89),Z1858,Z1858⟩,(R u113 Z2724 113),Z3794⟩,⟨⟨Z1105,Z5858,Z1105,Z1105⟩,⟨Z2025,(R Z7618 u118 118),Z2025,Z2025⟩,(R Z3023 u51 51),Z4556⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5176,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1502,Z6448,Z1502,Z1502⟩,Z2331,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5475,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1655 96),(R Z6680 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2483 112),Z3617⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5747,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1901,(R (R (R Z7071 u13 13) u25 25) u89 89),Z1901,Z1901⟩,(R u119 (R Z2838 u115 115) 119),Z3860⟩,⟨⟨(R u119 Z1194 119),Z5950,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2067 112),(R Z7664 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3077,Z4776⟩⟩,⟨⟨⟨Z289,Z5256,Z289,Z289⟩,⟨(R u96 Z1547 96),(R (R Z6496 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2364 48),Z3372⟩,⟨⟨(R Z591 u10 10),Z5508,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1762 u66 66),(R (R (R Z6818 u25 25) u85 85) u89 89),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u113 Z2556 113),Z3658⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5776,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1951,Z7134,Z1951,Z1951⟩,(R u49 (R u41 Z2907 41) 49),Z3879⟩,⟨⟨(R u96 Z1241 96),(R Z6056 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u41 Z2144 41),(R (R Z7703 u25 25) u89 89),(R u41 Z2144 41),(R u41 Z2144 41)⟩,Z3118,Z4841⟩⟩,⟨⟨⟨Z334,Z5381,Z334,Z334⟩,⟨(R u32 Z1581 32),(R (R Z6526 u25 25) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2407 48),Z3455⟩,⟨⟨(R Z669 u73 73),Z5629,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1821,Z6891,Z1821,Z1821⟩,Z2673,Z3735⟩,⟨⟨Z1025,Z5811,Z1025,Z1025⟩,⟨Z1990,(R (R (R Z7443 u13 13) u25 25) u89 89),Z1990,Z1990⟩,Z2982,Z4116⟩,⟨⟨(R u82 (R u74 Z1353 74) 82),(R Z6124 u85 85),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u75 Z2224 75),(R (R Z7732 u25 25) u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3163,Z4906⟩⟩⟩,⟨⟨⟨⟨Z187,Z5073,Z187,Z187⟩,⟨(R u96 Z1440 96),(R (R Z6332 u13 13) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2279 112),(R u119 Z3252 119)⟩,⟨⟨Z385,Z5453,Z385,Z385⟩,⟨(R u96 Z1643 96),Z6596,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2467 48),Z3564⟩,⟨⟨(R u75 Z762 75),Z5715,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1866,(R (R Z6989 u25 25) u89 89),Z1866,Z1866⟩,Z2750,Z3823⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5864,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2038 48),(R (R (R Z7635 u25 25) u85 85) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3035,Z4732⟩⟩,⟨⟨⟨Z263,Z5192,Z263,Z263⟩,⟨(R Z1515 u89 89),(R (R (R Z6452 u25 25) u85 85) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R Z2342 u105 105),Z3322⟩,⟨⟨(R u75 Z545 75),Z5480,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6704,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2499 49),Z3632⟩,⟨⟨(R u82 Z922 82),Z5751,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1920,(R (R Z7096 u25 25) u89 89),Z1920,Z1920⟩,Z2853,Z3866⟩,⟨⟨(R u32 Z1210 32),(R Z5982 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),(R Z7687 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3101,Z4782⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5308,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1557 96),(R (R Z6502 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2378 112),Z3393⟩,⟨⟨(R u75 Z600 75),Z5596,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6830 u25 25) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2645,Z3665⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5783,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1959,(R Z7414 u13 13),Z1959,Z1959⟩,(R u113 Z2930 113),Z3885⟩,⟨⟨(R u96 Z1247 96),Z6064,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2180 74),(R (R Z7709 u25 25) u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3134,Z4855⟩⟩,⟨⟨⟨Z341,Z5404,Z341,Z341⟩,⟨(R u96 Z1601 96),Z6535,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2411 48),Z3462⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z5647,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨Z1840,(R Z6936 u13 13),Z1840,Z1840⟩,(R Z2677 u115 115),Z3760⟩,⟨⟨(R u82 Z1030 82),Z5815,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2004,(R Z7458 u13 13),Z2004,Z2004⟩,Z2995,Z4180⟩,⟨⟨(R (R Z1381 u11 11) u25 25),Z6148,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u75 Z2235 75),(R Z7762 u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3181,Z4912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4923,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u75 Z1405 75),(R Z6298 u13 13),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2249 48),(R Z7811 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z351 u67 67),Z5414,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1607 96),Z6560,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2432 112),Z3506⟩,⟨⟨(R u74 Z704 74),Z5679,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1847,Z6968,Z1847,Z1847⟩,(R u49 Z2687 49),Z3765⟩,⟨⟨(R Z1064 u17 17),Z5837,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u119 Z2015 119),(R (R Z7579 u25 25) u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3000,Z4444⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5107,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1451 96),(R (R Z6406 u25 25) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2287 112),Z3264⟩,⟨⟨Z404,Z5463,Z404,Z404⟩,⟨(R u96 Z1648 96),Z6620,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2475 112),Z3575⟩,⟨⟨Z774,Z5728,Z774,Z774⟩,⟨Z1871,Z7003,Z1871,Z1871⟩,(R Z2759 u50 50),Z3831⟩,⟨⟨Z1160,Z5870,Z1160,Z1160⟩,⟨(R u48 Z2047 48),(R (R (R Z7642 u25 25) u85 85) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3050 u115 115),Z4740⟩⟩,⟨⟨⟨Z276,Z5238,Z276,Z276⟩,⟨(R u32 Z1522 32),(R Z6472 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2351 48),Z3335⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5496,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6737 u25 25) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2515 113),Z3641⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5759,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1929,(R (R Z7120 u25 25) u89 89),Z1929,Z1929⟩,(R u119 Z2873 119),Z3872⟩,⟨⟨(R u32 Z1219 32),Z5998,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u41 (R u9 Z2090 9) 41),(R (R Z7694 u25 25) u89 89),(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩,Z3108,Z4811⟩⟩,⟨⟨⟨Z309,Z5369,Z309,Z309⟩,⟨(R u32 Z1573 32),(R (R Z6511 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2389 112),Z3433⟩,⟨⟨Z652,Z5618,Z652,Z652⟩,⟨(R Z1812 u115 115),(R (R Z6837 u25 25) u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R (R Z2650 u50 50) u51 51),Z3680⟩,⟨⟨Z1014,Z5788,Z1014,Z1014⟩,⟨(R Z1973 u118 118),(R (R (R Z7434 u13 13) u25 25) u89 89),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2959,Z4056⟩,⟨⟨(R (R (R Z1332 u10 10) u18 18) u25 25),(R Z6084 u118 118),(R (R (R Z1332 u10 10) u18 18) u25 25),(R (R (R Z1332 u10 10) u18 18) u25 25)⟩,⟨(R u41 Z2192 41),(R (R Z7721 u25 25) u89 89),(R u41 Z2192 41),(R u41 Z2192 41)⟩,Z3152,Z4886⟩⟩⟩,⟨⟨⟨⟨Z160,Z4989,Z160,Z160⟩,⟨(R u32 Z1418 32),(R Z6312 u13 13),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2259 48),(R Z3232 u55 55)⟩,⟨⟨Z360,Z5434,Z360,Z360⟩,⟨(R u32 Z1628 32),Z6570,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2436 112),Z3517⟩,⟨⟨(R u74 Z716 74),Z5691,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1854,(R Z6979 u85 85),Z1854,Z1854⟩,(R u49 Z2700 49),Z3773⟩,⟨⟨Z1095,Z5850,Z1095,Z1095⟩,⟨Z2021,(R (R Z7585 u25 25) u89 89),Z2021,Z2021⟩,Z3011,Z4512⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5158,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1458 96),(R Z6432 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u41 Z2312 41),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z501 74),Z5471,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1652 96),Z6664,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2480 112),Z3614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5739,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7013,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u119 (R Z2834 u115 115) 119),Z3852⟩,⟨⟨Z1191,Z5922,Z1191,Z1191⟩,⟨(R u112 Z2061 112),(R Z7652 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3067,Z4771⟩⟩,⟨⟨⟨Z283,Z5245,Z283,Z283⟩,⟨(R u32 Z1534 32),(R Z6488 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2361 48),Z3351⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z5502,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨Z1749,(R Z6787 u13 13),Z1749,Z1749⟩,(R u113 Z2550 113),Z3649⟩,⟨⟨Z941,Z5771,Z941,Z941⟩,⟨Z1934,(R (R Z7126 u25 25) u89 89),Z1934,Z1934⟩,(R u49 Z2898 49),Z3876⟩,⟨⟨(R u96 Z1235 96),(R Z6044 u13 13),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u41 (R u9 Z2102 9) 41),(R (R Z7699 u25 25) u89 89),(R u41 (R u9 Z2102 9) 41),(R u41 (R u9 Z2102 9) 41)⟩,Z3114,Z4834⟩⟩,⟨⟨⟨Z328,Z5375,Z328,Z328⟩,⟨(R u32 Z1578 32),(R (R (R Z6515 u25 25) u89 89) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2403 48),Z3439⟩,⟨⟨(R Z665 u73 73),Z5624,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1818,(R Z6858 u118 118),Z1818,Z1818⟩,Z2668,Z3708⟩,⟨⟨(R u82 Z1018 82),Z5807,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1977,(R (R (R (R Z7439 u13 13) u25 25) u89 89) u118 118),Z1977,Z1977⟩,(R Z2968 u50 50),Z4088⟩,⟨⟨(R u74 Z1349 74),(R Z6110 u13 13),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u41 Z2203 41),(R (R (R Z7726 u25 25) u89 89) u118 118),(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3156,Z4901⟩⟩⟩,⟨⟨⟨⟨Z184,Z5056,Z184,Z184⟩,⟨(R u32 Z1426 32),(R Z6318 u13 13),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2273 112),(R u119 Z3248 119)⟩,⟨⟨Z380,Z5441,Z380,Z380⟩,⟨(R u32 Z1637 32),Z6580,(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u48 Z2462 48),Z3525⟩,⟨⟨(R Z748 u13 13),Z5708,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1859,(R (R Z6984 u25 25) u89 89),Z1859,Z1859⟩,Z2736,Z3799⟩,⟨⟨(R Z1121 u18 18),Z5859,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2030,(R Z7625 u118 118),Z2030,Z2030⟩,(R Z3025 u51 51),Z4576⟩⟩,⟨⟨⟨Z247,Z5183,Z247,Z247⟩,⟨Z1508,(R (R (R Z6449 u25 25) u85 85) u89 89),Z1508,Z1508⟩,Z2335,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5476,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1656 96),(R Z6684 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2484 112),Z3618⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5748,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1912,(R Z7072 u13 13),Z1912,Z1912⟩,(R u119 (R Z2839 u115 115) 119),Z3861⟩,⟨⟨(R Z1195 u85 85),Z5954,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),(R Z7666 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3078,Z4777⟩⟩,⟨⟨⟨Z293,Z5264,Z293,Z293⟩,⟨(R u96 Z1548 96),(R (R Z6498 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2375 112),Z3384⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5538,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R Z1763 u66 66),(R Z6821 u85 85),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u113 (R u82 Z2557 82) 113),Z3660⟩,⟨⟨Z967,Z5778,Z967,Z967⟩,⟨Z1954,Z7139,Z1954,Z1954⟩,(R u49 (R u41 Z2910 41) 49),Z3880⟩,⟨⟨(R u96 Z1242 96),(R (R Z6058 u25 25) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2162 u10 10),(R (R Z7704 u25 25) u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3120,Z4846⟩⟩,⟨⟨⟨Z335,Z5388,Z335,Z335⟩,⟨(R u32 Z1582 32),(R (R Z6528 u25 25) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2408 48),Z3456⟩,⟨⟨(R Z670 u73 73),Z5630,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1822,Z6895,Z1822,Z1822⟩,Z2674,Z3756⟩,⟨⟨(R u82 Z1027 82),Z5812,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1998 u55 55),(R Z7444 u13 13),(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z2987,Z4140⟩,⟨⟨Z1360,(R (R Z6126 u25 25) u89 89),Z1360,Z1360⟩,⟨Z2232,Z7733,Z2232,Z2232⟩,Z3166,Z4907⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5090,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R Z6340 u13 13),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2280 112),Z3253⟩,⟨⟨Z391,Z5455,Z391,Z391⟩,⟨(R u96 Z1644 96),Z6600,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2471 48),Z3566⟩,⟨⟨Z764,Z5716,Z764,Z764⟩,⟨Z1867,(R (R Z6991 u25 25) u89 89),Z1867,Z1867⟩,Z2754,Z3826⟩,⟨⟨Z1148,Z5866,Z1148,Z1148⟩,⟨(R u48 Z2039 48),(R (R (R Z7637 u25 25) u85 85) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3044,Z4733⟩⟩,⟨⟨⟨Z267,Z5209,Z267,Z267⟩,⟨(R Z1516 u85 85),(R Z6456 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R Z2343 u105 105),Z3326⟩,⟨⟨(R u75 Z548 75),Z5491,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6708,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3633⟩,⟨⟨(R u82 Z924 82),Z5752,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1922,Z7097,Z1922,Z1922⟩,(R Z2864 u55 55),Z3867⟩,⟨⟨(R u32 Z1212 32),(R (R Z5986 u25 25) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),(R (R Z7688 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3103,Z4801⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5309,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1558 96),(R (R Z6503 u25 25) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2385 112),Z3394⟩,⟨⟨(R u74 Z606 74),Z5604,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6831 u25 25) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2646,Z3666⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5784,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1963,(R Z7415 u13 13),Z1963,Z1963⟩,(R (R Z2942 u89 89) u105 105),Z3886⟩,⟨⟨Z1307,Z6066,Z1307,Z1307⟩,⟨(R u74 Z2181 74),(R (R Z7710 u25 25) u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3143,Z4856⟩⟩,⟨⟨⟨Z342,Z5405,Z342,Z342⟩,⟨(R u96 Z1603 96),Z6536,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2428 112),Z3465⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5649,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1843,(R Z6937 u13 13),Z1843,Z1843⟩,(R Z2678 u115 115),Z3761⟩,⟨⟨(R u82 Z1031 82),Z5816,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u119 Z2006 119),(R (R (R Z7567 u25 25) u85 85) u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2996,Z4236⟩,⟨⟨(R u75 Z1394 75),(R Z6152 u118 118),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2236 u105 105),(R Z7771 u118 118),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3182,Z4913⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨(R u75 Z1406 75),(R (R Z6304 u13 13) u85 85),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2253 48),(R Z3210 u118 118)⟩,⟨⟨(R Z352 u67 67),Z5415,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1608 96),Z6564,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2433 112),Z3510⟩,⟨⟨Z705,Z5683,Z705,Z705⟩,⟨Z1848,(R (R (R Z6971 u25 25) u85 85) u89 89),Z1848,Z1848⟩,(R u49 Z2688 49),Z3767⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5847,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u119 Z2017 119),(R (R Z7580 u25 25) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3005,Z4456⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5125,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1452 96),Z6414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2295,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z405,Z5464,Z405,Z405⟩,⟨(R u96 Z1649 96),Z6624,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2476 112),Z3589⟩,⟨⟨Z777,Z5734,Z777,Z777⟩,⟨Z1873,Z7006,Z1873,Z1873⟩,(R u119 Z2822 119),Z3832⟩,⟨⟨Z1180,Z5871,Z1180,Z1180⟩,⟨(R u48 Z2048 48),(R Z7644 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3051 u115 115),Z4743⟩⟩,⟨⟨⟨Z277,Z5240,Z277,Z277⟩,⟨(R u32 Z1523 32),(R (R Z6474 u85 85) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2352 48),Z3337⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5497,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6782 u13 13) u25 25) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2516 113),Z3642⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5760,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1930,(R (R Z7122 u25 25) u89 89),Z1930,Z1930⟩,(R Z2892 u118 118),Z3873⟩,⟨⟨(R u32 Z1221 32),Z6008,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u41 (R u9 Z2093 9) 41),(R (R Z7695 u25 25) u89 89),(R u41 (R u9 Z2093 9) 41),(R u41 (R u9 Z2093 9) 41)⟩,Z3109,Z4812⟩⟩,⟨⟨⟨Z310,Z5371,Z310,Z310⟩,⟨(R u32 Z1575 32),(R (R Z6512 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2390 112),Z3434⟩,⟨⟨Z653,Z5621,Z653,Z653⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6838 u25 25) u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z2651 u50 50) u51 51),Z3697⟩,⟨⟨(R Z1015 u18 18),Z5800,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1974 u118 118),(R (R (R Z7435 u13 13) u25 25) u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2962,Z4064⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z6092,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2197,(R (R Z7722 u25 25) u89 89),Z2197,Z2197⟩,Z3153,Z4887⟩⟩⟩,⟨⟨⟨⟨Z161,Z5008,Z161,Z161⟩,⟨(R u32 Z1420 32),(R Z6314 u13 13),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2260 48),Z3234⟩,⟨⟨Z377,Z5435,Z377,Z377⟩,⟨(R u32 Z1629 32),Z6572,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2437 112),Z3519⟩,⟨⟨Z721,Z5704,Z721,Z721⟩,⟨Z1856,(R Z6981 u85 85),Z1856,Z1856⟩,(R u119 (R u113 Z2718 113) 119),Z3774⟩,⟨⟨Z1099,Z5852,Z1099,Z1099⟩,⟨(R u119 Z2022 119),(R (R Z7586 u25 25) u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3018,Z4540⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5163,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,Z6440,Z1466,Z1466⟩,(R Z2319 u13 13),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z504 74),Z5472,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1653 96),Z6668,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2481 112),Z3615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5743,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7030 u118 118),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u119 (R Z2835 u115 115) 119),Z3854⟩,⟨⟨(R u119 Z1192 119),(R Z5934 u118 118),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2064 112),(R Z7661 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3074,Z4772⟩⟩,⟨⟨⟨Z287,Z5249,Z287,Z287⟩,⟨(R u32 Z1535 32),(R Z6492 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2362 48),Z3352⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5505,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R Z1760 u66 66),(R Z6806 u85 85),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u113 Z2551 113),Z3651⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5772,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R (R Z7127 u25 25) u89 89),Z1943,Z1943⟩,(R u49 (R u41 Z2901 41) 49),Z3877⟩,⟨⟨(R u96 Z1236 96),Z6050,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u41 (R Z2104 u33 33) 41),(R (R (R Z7700 u25 25) u89 89) u118 118),(R u41 (R Z2104 u33 33) 41),(R u41 (R Z2104 u33 33) 41)⟩,Z3115,Z4835⟩⟩,⟨⟨⟨Z329,Z5376,Z329,Z329⟩,⟨(R u32 Z1579 32),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2404 48),Z3452⟩,⟨⟨(R Z666 u73 73),Z5625,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1819,Z6888,Z1819,Z1819⟩,Z2670,Z3710⟩,⟨⟨(R u82 Z1019 82),Z5808,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1981,(R (R (R Z7441 u13 13) u25 25) u89 89),Z1981,Z1981⟩,(R Z2970 u50 50),Z4092⟩,⟨⟨(R u82 (R u74 Z1350 74) 82),Z6118,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2206,(R (R Z7730 u25 25) u89 89),Z2206,Z2206⟩,Z3157,Z4903⟩⟩⟩,⟨⟨⟨⟨Z185,Z5058,Z185,Z185⟩,⟨(R u32 Z1431 32),(R Z6320 u13 13),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2274 112),Z3249⟩,⟨⟨Z382,Z5446,Z382,Z382⟩,⟨(R u32 Z1639 32),(R Z6584 u118 118),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u48 Z2464 48),Z3528⟩,⟨⟨(R Z749 u11 11),Z5712,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1860,(R (R Z6986 u25 25) u89 89),Z1860,Z1860⟩,Z2748,Z3810⟩,⟨⟨(R u82 Z1133 82),Z5862,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2032 48),(R (R (R Z7633 u25 25) u85 85) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3031,Z4632⟩⟩,⟨⟨⟨Z261,Z5188,Z261,Z261⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z6450 u25 25) u85 85) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2337,Z3318⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5478,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1657 96),(R Z6685 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2485 112),Z3619⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5749,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1918,(R Z7076 u13 13),Z1918,Z1918⟩,Z2840,Z3863⟩,⟨⟨Z1201,Z5956,Z1201,Z1201⟩,⟨(R u112 Z2071 112),(R (R Z7681 u85 85) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3080,Z4779⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5266,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1549 96),(R (R Z6500 u25 25) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2376 112),Z3385⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5557,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1765,(R Z6823 u85 85),Z1765,Z1765⟩,(R u113 (R u82 Z2558 82) 113),Z3661⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5781,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1955,(R (R (R Z7412 u13 13) u25 25) u89 89),Z1955,Z1955⟩,(R u113 Z2921 113),Z3881⟩,⟨⟨(R u96 Z1244 96),(R (R Z6060 u25 25) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2177 74),(R (R Z7706 u25 25) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3121,Z4850⟩⟩,⟨⟨⟨Z336,Z5389,Z336,Z336⟩,⟨(R u96 Z1599 96),(R (R Z6532 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2409 48),Z3458⟩,⟨⟨Z671,Z5634,Z671,Z671⟩,⟨Z1828,Z6898,Z1828,Z1828⟩,(R Z2675 u115 115),Z3758⟩,⟨⟨(R u82 Z1028 82),Z5813,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2001 u55 55),(R Z7447 u13 13),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2993,Z4144⟩,⟨⟨Z1369,Z6132,Z1369,Z1369⟩,⟨(R u75 Z2233 75),Z7735,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3167,Z4910⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5091,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1445 96),(R Z6348 u13 13),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2281 112),(R u119 Z3254 119)⟩,⟨⟨Z400,Z5459,Z400,Z400⟩,⟨(R u96 Z1645 96),Z6608,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2472 112),Z3568⟩,⟨⟨Z765,Z5720,Z765,Z765⟩,⟨Z1868,Z6992,Z1868,Z1868⟩,(R Z2755 u50 50),Z3827⟩,⟨⟨Z1149,Z5867,Z1149,Z1149⟩,⟨(R u48 Z2041 48),(R (R (R (R Z7638 u25 25) u85 85) u89 89) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3046 u115 115),Z4734⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5211,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1519,(R Z6458 u85 85),Z1519,Z1519⟩,(R Z2344 u105 105),Z3328⟩,⟨⟨(R u75 Z557 75),Z5492,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2507 113),Z3635⟩,⟨⟨(R u82 Z927 82),Z5753,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1923,(R (R (R Z7107 u25 25) u85 85) u89 89),Z1923,Z1923⟩,(R Z2865 u55 55),Z3868⟩,⟨⟨(R u32 Z1215 32),(R (R Z5988 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u41 Z2084 41),(R (R Z7689 u25 25) u89 89),(R u41 Z2084 41),(R u41 Z2084 41)⟩,Z3104,Z4802⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5312,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1559 96),(R (R Z6504 u25 25) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2386 112),Z3395⟩,⟨⟨Z646,Z5606,Z646,Z646⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6833 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2647,Z3668⟩,⟨⟨Z989,Z5785,Z989,Z989⟩,⟨Z1968,(R Z7417 u13 13),Z1968,Z1968⟩,Z2946,Z3976⟩,⟨⟨(R (R (R Z1328 u10 10) u18 18) u25 25),Z6068,(R (R (R Z1328 u10 10) u18 18) u25 25),(R (R (R Z1328 u10 10) u18 18) u25 25)⟩,⟨(R u74 Z2182 74),(R (R Z7711 u25 25) u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3144,Z4859⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5410,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1604 96),Z6540,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2429 112),Z3498⟩,⟨⟨(R Z697 u10 10),Z5650,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1844,(R Z6940 u13 13),Z1844,Z1844⟩,(R Z2679 u115 115),Z3762⟩,⟨⟨Z1040,Z5820,Z1040,Z1040⟩,⟨(R u119 Z2009 119),(R Z7568 u85 85),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2997,Z4320⟩,⟨⟨(R u75 Z1396 75),Z6160,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2242,Z7773,Z2242,Z2242⟩,Z3184,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4929,Z158,Z158⟩,⟨(R Z1408 u89 89),(R (R (R Z6306 u13 13) u25 25) u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2254 48),Z3211⟩,⟨⟨Z354,Z5416,Z354,Z354⟩,⟨Z1624,Z6568,Z1624,Z1624⟩,(R u112 Z2434 112),Z3512⟩,⟨⟨Z706,Z5685,Z706,Z706⟩,⟨Z1850,(R Z6972 u85 85),Z1850,Z1850⟩,(R u49 Z2698 49),Z3769⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5848,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u119 Z2019 119),(R (R Z7582 u25 25) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3006,Z4464⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5139,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1456 96),Z6418,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u41 Z2300 41),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z497 74),Z5469,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1650 96),Z6628,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2478 112),Z3591⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5735,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1892 u33 33),Z7010,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u119 Z2827 119),Z3842⟩,⟨⟨(R u119 Z1181 119),Z5872,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2050 48),(R (R Z7647 u85 85) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3052,Z4767⟩⟩,⟨⟨⟨Z281,Z5243,Z281,Z281⟩,⟨(R u32 Z1532 32),(R (R Z6476 u85 85) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2359 48),Z3339⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5498,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6783 u13 13),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2518 113),Z3644⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5768,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1931,(R (R (R Z7123 u25 25) u89 89) u118 118),Z1931,Z1931⟩,Z2893,Z3874⟩,⟨⟨(R u96 Z1229 96),Z6020,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u41 Z2095 41),(R (R Z7696 u25 25) u89 89),(R u41 Z2095 41),(R u41 Z2095 41)⟩,Z3111,Z4818⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5372,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1576 32),(R (R (R Z6513 u25 25) u89 89) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2401,Z3436⟩,⟨⟨Z658,Z5622,Z658,Z658⟩,⟨(R (R Z1815 u67 67) u115 115),Z6848,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z2652 u50 50) u51 51),Z3703⟩,⟨⟨(R u82 Z1016 82),Z5801,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1975 u118 118),(R (R (R Z7436 u13 13) u25 25) u89 89),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2965,Z4068⟩,⟨⟨(R u82 (R u74 Z1347 74) 82),Z6096,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u41 Z2200 41),(R (R (R Z7724 u25 25) u89 89) u118 118),(R u41 Z2200 41),(R u41 Z2200 41)⟩,Z3154,Z4898⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5028,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1424 32),(R Z6316 u13 13),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2261 48),(R Z3235 u55 55)⟩,⟨⟨Z378,Z5436,Z378,Z378⟩,⟨(R u32 Z1634 32),Z6577,(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u48 Z2460 48),Z3521⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z5705,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1857,(R (R Z6982 u25 25) u89 89),Z1857,Z1857⟩,(R u119 (R u113 Z2719 113) 119),Z3793⟩,⟨⟨Z1104,Z5857,Z1104,Z1104⟩,⟨(R u119 Z2023 119),(R (R Z7587 u25 25) u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z3020 u51 51),Z4548⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5164,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1489 u13 13) u25 25),Z6444,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,Z2329,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5473,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1654 96),Z6672,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2482 112),Z3616⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5744,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1899,Z7035,Z1899,Z1899⟩,(R u119 (R Z2836 u115 115) 119),Z3859⟩,⟨⟨(R u119 Z1193 119),Z5942,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2065 112),(R (R Z7662 u85 85) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3075,Z4773⟩⟩,⟨⟨⟨Z288,Z5251,Z288,Z288⟩,⟨(R u96 Z1546 96),(R (R Z6494 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2363 48),Z3359⟩,⟨⟨(R Z590 u11 11),Z5506,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R Z1761 u66 66),(R (R Z6807 u25 25) u89 89),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u113 (R u82 Z2552 82) 113),Z3656⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5775,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1950,Z7128,Z1950,Z1950⟩,(R u49 Z2904 49),Z3878⟩,⟨⟨(R u96 Z1238 96),Z6052,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R (R Z7702 u25 25) u89 89),Z2136,Z2136⟩,Z3117,Z4836⟩⟩,⟨⟨⟨Z330,Z5380,Z330,Z330⟩,⟨(R u32 Z1580 32),(R (R Z6524 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2406 48),Z3454⟩,⟨⟨(R Z667 u73 73),Z5628,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1820,(R (R Z6890 u25 25) u89 89),Z1820,Z1820⟩,Z2672,Z3716⟩,⟨⟨Z1022,Z5809,Z1022,Z1022⟩,⟨Z1988,(R (R (R Z7442 u13 13) u25 25) u89 89),Z1988,Z1988⟩,(R Z2971 u50 50),Z4104⟩,⟨⟨(R u82 Z1351 82),(R Z6122 u85 85),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2214 u11 11),(R (R Z7731 u25 25) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3158,Z4904⟩⟩⟩,⟨⟨⟨⟨Z186,Z5065,Z186,Z186⟩,⟨(R u32 Z1432 32),(R Z6328 u13 13),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2275 112),(R u119 Z3251 119)⟩,⟨⟨Z383,Z5448,Z383,Z383⟩,⟨(R u32 Z1642 32),Z6592,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2465 48),Z3563⟩,⟨⟨(R u75 Z761 75),Z5713,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1865,(R (R (R Z6987 u25 25) u89 89) u118 118),Z1865,Z1865⟩,Z2749,Z3813⟩,⟨⟨(R u82 Z1138 82),Z5863,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2035 48),(R (R (R Z7634 u25 25) u85 85) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3032,Z4720⟩⟩,⟨⟨⟨Z262,Z5189,Z262,Z262⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z6451 u25 25) u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2341,Z3320⟩,⟨⟨(R u75 Z544 75),Z5479,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1658 96),(R Z6688 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2487 112),Z3620⟩,⟨⟨(R u82 Z920 82),Z5750,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1919,(R Z7079 u13 13),Z1919,Z1919⟩,Z2852,Z3864⟩,⟨⟨(R u32 Z1203 32),(R Z5969 u13 13),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R Z7686 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3100,Z4781⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5303,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1556 96),(R (R Z6501 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2377 112),Z3392⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5586,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1770,(R (R Z6829 u25 25) u89 89),Z1770,Z1770⟩,Z2628,Z3663⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5782,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1957,(R Z7413 u13 13),Z1957,Z1957⟩,(R u113 Z2924 113),Z3882⟩,⟨⟨(R u96 Z1245 96),Z6062,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2178 74),(R (R (R Z7707 u25 25) u89 89) u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3130,Z4851⟩⟩,⟨⟨⟨Z340,Z5401,Z340,Z340⟩,⟨(R u96 Z1600 96),Z6533,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2410 48),Z3460⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5636,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨Z1834,(R (R (R Z6935 u13 13) u25 25) u89 89),Z1834,Z1834⟩,(R Z2676 u115 115),Z3759⟩,⟨⟨(R u82 Z1029 82),Z5814,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2002 u55 55),(R Z7455 u13 13),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2994,Z4148⟩,⟨⟨Z1378,Z6138,Z1378,Z1378⟩,⟨(R u75 Z2234 75),Z7738,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3180,Z4911⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5100,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1446 96),(R Z6402 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2285 112),(R u119 Z3255 119)⟩,⟨⟨Z401,Z5460,Z401,Z401⟩,⟨(R u96 Z1646 96),(R Z6609 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2473 112),Z3569⟩,⟨⟨(R u75 Z767 75),Z5721,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1869,(R Z6996 u118 118),Z1869,Z1869⟩,(R Z2756 u50 50),Z3829⟩,⟨⟨Z1151,Z5868,Z1151,Z1151⟩,⟨(R u48 Z2044 48),(R (R (R Z7640 u25 25) u85 85) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3047 u115 115),Z4736⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5213,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1520 32),(R Z6460 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2345,Z3331⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5494,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1712,(R (R Z6720 u25 25) u89 89),Z1712,Z1712⟩,(R u113 Z2508 113),Z3637⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5757,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1924,(R (R Z7118 u25 25) u89 89),Z1924,Z1924⟩,Z2866,Z3869⟩,⟨⟨(R u32 Z1216 32),Z5992,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u41 Z2086 41),(R (R Z7691 u25 25) u89 89),(R u41 Z2086 41),(R u41 Z2086 41)⟩,Z3105,Z4804⟩⟩,⟨⟨⟨Z300,Z5321,Z300,Z300⟩,⟨(R u96 Z1560 96),(R (R Z6509 u25 25) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2387 112),Z3397⟩,⟨⟨Z647,Z5608,Z647,Z647⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z6834 u25 25) u89 89) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2648,Z3670⟩,⟨⟨Z999,Z5786,Z999,Z999⟩,⟨(R Z1971 u118 118),(R Z7422 u13 13),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2947,Z4032⟩,⟨⟨(R (R Z1329 u18 18) u25 25),Z6072,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R Z2183 u105 105),(R (R (R Z7718 u25 25) u89 89) u118 118),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3145,Z4865⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5411,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1605 96),Z6548,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2430 112),Z3500⟩,⟨⟨(R u74 Z702 74),Z5652,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1845,(R Z6943 u13 13),Z1845,Z1845⟩,Z2681,Z3763⟩,⟨⟨Z1044,Z5821,Z1044,Z1044⟩,⟨Z2010,(R (R Z7573 u85 85) u118 118),Z2010,Z2010⟩,Z2998,Z4404⟩,⟨⟨(R u75 Z1403 75),Z6164,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2243 48),(R Z7803 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3190,Z4916⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21930 ok21930)
