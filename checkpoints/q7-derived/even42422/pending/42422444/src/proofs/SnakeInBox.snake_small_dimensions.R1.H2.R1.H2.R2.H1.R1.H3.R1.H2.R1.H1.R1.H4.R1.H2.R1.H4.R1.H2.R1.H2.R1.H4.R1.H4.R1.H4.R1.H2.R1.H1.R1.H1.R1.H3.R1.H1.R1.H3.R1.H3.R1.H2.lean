import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s40255 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1125991177314582564) (lf 1204357)) (node (lf 102816619602099) (lf 9150666011339979096094) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 90170759168036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 130855977467986) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 3375485) (lf 1126015366704611410) (lf 117108257235091)) (node (lf 8120639529) (lf 7600977388355065577518) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 882795697723179044) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513076) (lf 882790198889971738) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 103914386186381) (lf 7822194189957278826520) (lf 9076897073632771997770) (lf 103914386186381)) (node (lf 12819325087) (lf 8855392020763685584954) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 134153707462772) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052860663316666) (lf 1126015365093998674) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8560118009301034123428) (lf 9371783744745506291740) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 8855419057754612645974) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 13288767508) (lf 1810649) (lf 1810649)) (node (lf 3490065) (lf 9224443974938138624020) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1207006484530167821) (lf 3440993) (lf 8781559996377811468324) (lf 1207006484530167821)) (node (lf 33538661834789) (lf 9371846801737359360040) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 134151224279156) (lf 14027432137) (lf 14027432137)) (node (lf 139654084812974) (lf 909805199450259468) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 7822230220957885309060) (lf 878304192522305566) (lf 1098987172675878962) (lf 7822230220957885309060)) (node (lf 67623924949019) (lf 7600977391653600460852) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976631495) (lf 1157560355171254308) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672215) (lf 1071946880798015524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 999903581619609754) (lf 9150548914451132366872) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105535) (lf 9150539933640156676168) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 1044950573076250706) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606779068) (lf 8559982885914686996500) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11879686285) (lf 8855419025868775440412) (lf 11879686285) (lf 11879686285)) (node (lf 1486246157188972619) (lf 9372081028500401651824) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15638241477) (lf 134150754304026) (lf 15638241477) (lf 15638241477)) (node (lf 3326235) (lf 945847191548346394) (lf 3326235) (lf 3326235)))) (node (node (node (lf 113811198713999) (lf 3309933) (lf 882803394640117810) (lf 113811198713999)) (node (lf 134702322573461) (lf 8855247897879028072492) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410953375891) (lf 1044923634168954900) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 909818393589792780) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 7822122127965194256400) (lf 1107994373138595908) (lf 1269787)) (node (lf 16845856923) (lf 9298239976024551850036) (lf 16845856923) (lf 16845856923)) (node (lf 5973286937) (lf 134151559716980) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950812216) (lf 909824990793777202) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 160532187643941) (lf 7600770212876601507868) (lf 160532187643941) (lf 160532187643941)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 1126030759531855982) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 1044926382948024340) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 16040452263) (lf 7896017198347805163550) (lf 16040452263) (lf 16040452263)) (node (lf 100344237589254090412032012) (lf 2105486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 15973269614) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 945864783734390810) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403094675) (lf 3252619) (lf 111063963320394) (lf 10403094675)) (node (lf 135802102669491) (lf 8855392013067104190508) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 108861986971674) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675407239156768852) (lf 693635716005183508) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120409073868947) (lf 9371909838938003128336) (lf 1108016363505369198) (lf 120409073868947)) (node (lf 12685058205) (lf 9371900852629469298742) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195859) (lf 1157562555134066738) (lf 67626341195859) (lf 67626341195859)) (node (lf 2056315) (lf 115462009634898) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 6862972507520915324956) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 8855419053356566134862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038159) (lf 11007016996) (lf 14967038159) (lf 14967038159)) (node (lf 3285391) (lf 1044943975134068756) (lf 3285391) (lf 3285391))) (node (node (lf 11879702701) (lf 9150422816960100646942) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 1157506477490077708) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960523) (lf 135253084520516) (lf 7449960523) (lf 7449960523)) (node (lf 3547567) (lf 8781695098869074690074) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 10000375941) (lf 3162451) (lf 7748434241857140441124) (lf 10000375941)) (node (lf 102816619585683) (lf 9372080983420424912926) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465169) (lf 141299190710322) (lf 5436465169) (lf 5436465169)) (node (lf 62129856700463) (lf 130857453863016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 3473789) (lf 1099009162103128174) (lf 99516339658901)) (node (lf 12416639129) (lf 8855419035764380090414) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 909817295487451172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040562678857908) (lf 1044919785475604506) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572181645) (lf 7896017195049270280216) (lf 9003083080138081812562) (lf 121506572181645)) (node (lf 17114325175) (lf 9371909862027747311674) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 137452242026529) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615733) (lf 1126027459721904232) (lf 8389615733) (lf 8389615733))) (node (node (lf 1044936280432255140) (lf 7822338307344378200092) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107668906183) (lf 9298239994716249522262) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 130851816718356) (lf 1777873) (lf 1777873)) (node (lf 3293461) (lf 891802896507895834) (lf 3293461) (lf 3293461)))) (node (node (node (lf 112710479126669) (lf 3539297) (lf 8781596025174830497828) (lf 112710479126669)) (node (lf 64324987412501) (lf 9371864816135868874792) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 137449759162490) (lf 14027399313) (lf 14027399313)) (node (lf 7584211049) (lf 1098956383800164364) (lf 7584211049) (lf 7584211049))) (node (node (lf 450585) (lf 981891933633462330) (lf 8560199075189475590194) (lf 450585)) (node (lf 103916399648923) (lf 9150503893848021368884) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571270) (lf 17248600230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 97867676106802) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270367) (lf 9371927857734559154200) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 9298239987019668127816) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 1098993768604794962) (lf 8389369941) (lf 8389369941)) (node (lf 69827243728991) (lf 747687708029386772) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 97318390243469) (lf 9298239962830412316700) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860459299010) (lf 88520619204628) (lf 119860459299010) (lf 119860459299010)) (node (lf 15369543845) (lf 107763145932836) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 1107976778133979162) (lf 3473693) (lf 3473693)))) (node (node (node (lf 113261375783055) (lf 3285391) (lf 1044932981225750578) (lf 113261375783055)) (node (lf 134702322458773) (lf 9150404810258172526636) (lf 134702322458773) (lf 134702322458773)) (node (lf 8043744303020015894674) (lf 1098966829697499156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846348531) (lf 1125991175703969804) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738740763) (lf 8043492064049366286352) (lf 1071967775277039690) (lf 50031738740763)) (node (lf 4094124061) (lf 8043618185729653817398) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 1157532868319674418) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 1098976175143682098) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 125905692598437) (lf 8855148809891132719132) (lf 125905692598437) (lf 125905692598437)) (node (lf 178126521434181) (lf 9298122895628379537484) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087639) (lf 1126035157578367094) (lf 6376087639) (lf 6376087639)) (node (lf 9445881518900173848766) (lf 1125991176240840724) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105015105872015) (lf 7527091324072197799966) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 1360033) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 107764085456946) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309875) (lf 1107994370320023578) (lf 3309875) (lf 3309875)))) (node (node (node (lf 14161240211) (lf 3408249) (lf 134153707503732) (lf 14161240211)) (node (lf 135802505322663) (lf 9371909854331165917228) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 1157540563290570778) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641320629) (lf 882786900355088404) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 981886983818403986) (lf 9372080975723843518480) (lf 1126035160061395062) (lf 981886983818403986)) (node (lf 16980091037) (lf 8855419040162426601526) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 1157552660737228868) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243630651) (lf 135253218934902) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 12215238823) (lf 8043591149838238384156) (lf 12215238823) (lf 12215238823)) (node (lf 8412670172895966150788) (lf 9298276019115222040654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14966972575) (lf 1622158) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 1126008768426885140) (lf 3449251) (lf 3449251))) (node (node (lf 11879686313) (lf 7822338308443889827870) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 882794047046451212) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584178221) (lf 15570878568) (lf 7584178221) (lf 7584178221)) (node (lf 3260741) (lf 9003083049351756234778) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 13221666949) (lf 3293523) (lf 945864784405479460) (lf 13221666949)) (node (lf 837769598330101906) (lf 9150404808059149271080) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965257) (lf 115459526606930) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666798638) (lf 137454926381166) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117108525670533) (lf 3383707) (lf 1126035157913911414) (lf 117108525670533)) (node (lf 16711622837) (lf 7896026217641687826484) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1044925284308811812) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1125984578768420890) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117414157133615939732) (lf 7896026202248525037592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516145) (lf 9371927876426256826426) (lf 516145) (lf 516145)) (node (lf 9224371956933029675210) (lf 945866983227408458) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566557) (lf 1108019658282156148) (lf 8389566557) (lf 8389566557))) (node (node (lf 1425580) (lf 9298077833243826683932) (lf 1425580) (lf 1425580)) (node (lf 972891882211819716) (lf 9372081014206750490710) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1712289) (lf 90170288537626) (lf 1712289) (lf 1712289)) (node (lf 3408153) (lf 8781388854094412939290) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112711552835717) (lf 3260771) (lf 8781695104366632828964) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 9150566937645734903848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823237144659) (lf 738678859507204116) (lf 185823237144659) (lf 185823237144659)) (node (lf 62129856913457) (lf 891794099475218444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5838921759) (lf 1135039060579942512) (lf 9224281861844227407922) (lf 5838921759)) (node (lf 12819325107) (lf 8855364995867386429492) (lf 12819325107) (lf 12819325107)) (node (lf 1108007568621101254) (lf 127554489745441) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144050661371822262) (lf 115459862151250) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319071) (lf 9372080980121890029592) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 9372081006510169096264) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 1157555961688080488) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227967) (lf 7748371182666264117268) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1360147564766560303) (lf 8043537107742221467678) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 5167996997) (lf 141302814277665) (lf 5167996997) (lf 5167996997)) (node (lf 66528037642281) (lf 134151425392676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 7748434236359582302234) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10035389090458612408332) (lf 3506545) (lf 108864805847108) (lf 10035389090458612408332)) (node (lf 9002839869819446395028) (lf 7527172396562072010796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1157562553120800788) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 9002812825677532119052) (lf 16846315699) (lf 16846315699))) (node (node (lf 102815008792731) (lf 7822230214356251344912) (lf 1044950575559278674) (lf 102815008792731)) (node (lf 4094009373) (lf 9371846809433940754486) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 945853789087875122) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238745) (lf 909834886398427204) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413499013) (lf 8043537106642709839900) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 9371927886321861476428) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604055) (lf 11141218316) (lf 8523604055) (lf 8523604055)) (node (lf 1056889) (lf 7748434233061047418900) (lf 1056889) (lf 1056889))) (node (node (lf 3288719405) (lf 9371765731446508404766) (lf 3288719405) (lf 3288719405)) (node (lf 936861435992506508) (lf 14094180434) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117024664621449384) (lf 130853829984306) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440955) (lf 8781559990880253329434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 29139004497941) (lf 3506553) (lf 1044946175365283914) (lf 29139004497941)) (node (lf 1107986675685277862) (lf 9298239971626505338924) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 134705007206611) (lf 1157555956453589018) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 1044916486940721172) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537051025429) (lf 8043483061248158040088) (lf 9076743951245441122378) (lf 33537051025429)) (node (lf 8523341883) (lf 9298276005921082507318) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 1157562556342026308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946306040904549089338) (lf 1071967771518943306) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10920940896786848227364) (lf 7896026204447548293148) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 117661167575234) (lf 8855419056655101018196) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056857) (lf 15973073006) (lf 1056857) (lf 1056857)) (node (lf 3383707) (lf 9002920916466635718676) (lf 3383707) (lf 3383707))) (node (node (lf 16174686377) (lf 8043708244528061857822) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491851) (lf 1157540562351046668) (lf 131406606491851) (lf 131406606491851)) (node (lf 8389533773) (lf 16778838138) (lf 8389533773) (lf 8389533773)) (node (lf 3457353) (lf 882796797436133412) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 24740957921293) (lf 3359067) (lf 1107994370991112228) (lf 24740957921293)) (node (lf 1089973376620322962) (lf 8855274917277769089064) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027448525) (lf 141302814589032) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 91268995710988) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822122132367603810436) (lf 3506559) (lf 9224254840246463135794) (lf 7822122132367603810436)) (node (lf 1531963) (lf 8043618184630142189620) (lf 1531963) (lf 1531963)) (node (lf 6376054867) (lf 1098968479837356068) (lf 6376054867) (lf 6376054867)) (node (lf 1684412239320891446) (lf 108862658166820) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 6375596059) (lf 8855355973274968883224) (lf 6375596059) (lf 6375596059)) (node (lf 1564861) (lf 8855355999663247949896) (lf 1564861) (lf 1564861)) (node (lf 9224362949183415074970) (lf 1157559258209747018) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105067245757) (lf 747682210471165972) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3288703013) (lf 8855392004271011168284) (lf 3288703013) (lf 3288703013)) (node (lf 50033081294923) (lf 9298276025712291807322) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876163) (lf 13288816666) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 801732003472228378) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918828891648401540) (lf 3211625) (lf 9224443983734231646244) (lf 918828891648401540)) (node (lf 103915996995749) (lf 9372062974519473537064) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211795902611) (lf 1157532866306408468) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804336) (lf 9002704739286475030540) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 118757994471572) (lf 9371630615761105649680) (lf 9003056040948131495986) (lf 118757994471572)) (node (lf 16845889723) (lf 9371900851529957670964) (lf 16845889723) (lf 16845889723)) (node (lf 5973401625) (lf 130853025095790) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 135251071451254) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 6641539521041959993372) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 9298086866831360507980) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 1157562558757945448) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 882796796362391572) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318524477583) (lf 6862972508620426952734) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448837) (lf 137449759055994) (lf 5436448837) (lf 5436448837)) (node (lf 1621361844068098088) (lf 1622182) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424553) (lf 9224173762259030786074) (lf 3424553) (lf 3424553)))) (node (node (node (lf 114908697059469) (lf 3277173) (lf 1071964474594672708) (lf 114908697059469)) (node (lf 3825655859) (lf 7896125292435443646508) (lf 3825655859) (lf 3825655859)) (node (lf 64327672045651) (lf 1157522971104264218) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 1107994369380499468) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073885339) (lf 7822338300747308433424) (lf 1099005865715728488) (lf 120409073885339)) (node (lf 12685107373) (lf 9298077847537477845046) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1157555958064201778) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 1098986070748332100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1026919682631073957) (lf 8043555121041219354652) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377247941) (lf 9298276018015710412876) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 115458116829196) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 9224173758960495902740) (lf 2105593) (lf 2105593))) (node (node (lf 3288702993) (lf 7822257243650597011486) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 17248977012) (lf 1695823) (lf 1695823)) (node (lf 909419) (lf 115461874925636) (lf 909419) (lf 909419)) (node (lf 3440961) (lf 8560235090792355086362) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1243022086335823893) (lf 3244411) (lf 1126010968658100298) (lf 1243022086335823893)) (node (lf 8120639543) (lf 9372080991117006307372) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 1157560354500165658) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 1125981280233537556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280076) (lf 8043492068447412797464) (lf 9076843030437243453514) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 8043699252721969889338) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139083) (lf 141301338652754) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578857147) (lf 1044950571801182290) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 128104984289447) (lf 8043618171436002656284) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745221) (lf 9298239993616737894484) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827033) (lf 84672327663636) (lf 1827033) (lf 1827033)) (node (lf 3326221) (lf 9076743921558627172372) (lf 3326221) (lf 3326221))) (node (node (lf 1378133375436881971) (lf 8855419026968287068190) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439662223) (lf 1157560353560641548) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639378441600843852) (lf 134153975529546) (lf 1639378441600843852) (lf 1639378441600843852)) (node (lf 3260747) (lf 1044926384021766180) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 1597573) (lf 3359055) (lf 7231925407792333471780) (lf 1597573)) (node (lf 100617462112403) (lf 9298239963929923944478) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125265038) (lf 11141390478) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574827) (lf 134154512400466) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339626131) (lf 3391869) (lf 1071984265803972712) (lf 99516339626131)) (node (lf 8120639513) (lf 9150503890549486485550) (lf 8120639513) (lf 8120639513)) (node (lf 134704470204565) (lf 1157532867380150308) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618382004) (lf 108861987078170) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 121506572230797) (lf 9371720692151699734552) (lf 9224471026222716846154) (lf 121506572230797)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 141303620354164) (lf 122610245066907) (lf 122610245066907)) (node (lf 1135045111048782010) (lf 1071984264193359976) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1044931881915957412) (lf 7527172387765978988572) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119310502125765) (lf 9298140915524447191126) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 111060607123476) (lf 1810641) (lf 1810641)) (node (lf 3522833) (lf 9224470996535902896148) (lf 3522833) (lf 3522833)))) (node (node (node (lf 95117487743109) (lf 3473761) (lf 9002920925262728740900) (lf 95117487743109)) (node (lf 64325524299827) (lf 8855355982071061905448) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948557) (lf 141303619895412) (lf 16174948557) (lf 16174948557)) (node (lf 131957436039342) (lf 945833996469288972) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 253977) (lf 981891931754414110) (lf 1107994371930636338) (lf 253977)) (node (lf 11585104751533025091634) (lf 7822338320538517733428) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804653068499) (lf 1157562554194542628) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672183) (lf 1098968478562287652) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191210140627843104910) (lf 9371909843336049639448) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 9298113886230101524552) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 1157552661676752978) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609204125884) (lf 8781343814799604269076) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12684992677) (lf 9150566931048665137180) (lf 12684992677) (lf 12684992677)) (node (lf 120410416455883) (lf 9372081032898448162936) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241445) (lf 135250265948186) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 1044926383350677530) (lf 3375389) (lf 3375389)))) (node (node (node (lf 113811198828687) (lf 3162479) (lf 108863597887538) (lf 113811198828687)) (node (lf 101716973625493) (lf 9150395803058917769260) (lf 101716973625493) (lf 101716973625493)) (node (lf 133605092909203) (lf 1157552657516003348) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 1071947980175425548) (lf 16846332147) (lf 16846332147))) (node (node (lf 32437673631771) (lf 8043483056850111528976) (lf 1126008771648110660) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 9372026952319524274228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 141303620092020) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445145505848) (lf 945853787812806706) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 160532187676709) (lf 7822131141761518780444) (lf 160532187676709) (lf 160532187676709)) (node (lf 46734412161093) (lf 9298113888429124780108) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 1157562559160598638) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099734106302) (lf 1071947980712296468) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819226767) (lf 8043591150937750011934) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 10805739540) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899593) (lf 16375922804) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162419) (lf 1044943975536721946) (lf 3162419) (lf 3162419)))) (node (node (node (lf 12013707411) (lf 3277175) (lf 115462009831506) (lf 12013707411)) (node (lf 135802102669479) (lf 9150539918246993887276) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 909815645750247450) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675407239156768820) (lf 738671712278970388) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 837756402579759250) (lf 9150666003643397701648) (lf 1126030762014883950) (lf 837756402579759250)) (node (lf 16980091061) (lf 8855401025763917086774) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 141300533329988) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979483) (lf 127556637540456) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100067236446375) (lf 8043564128240474112028) (lf 100067236446375) (lf 100067236446375)) (node (lf 7822338331541218279556) (lf 9150666037728258162766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587351) (lf 1360014) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 1071965572898340884) (lf 3318163) (lf 3318163))) (node (node (lf 11879702697) (lf 9297996769550045495326) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967755) (lf 1157509776025010188) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255266891) (lf 137452107808836) (lf 8255266891) (lf 8255266891)) (node (lf 3178821) (lf 9003056027753991962650) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 11074117765) (lf 3195219) (lf 8781451909986754379812) (lf 11074117765)) (node (lf 133603213631667) (lf 8855211866882985787432) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448841) (lf 13288874126) (lf 5436448841) (lf 5436448841)) (node (lf 69826438094895) (lf 135255500439656) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108257235077) (lf 3506557) (lf 1126030759867400302) (lf 117108257235077)) (node (lf 16711622839) (lf 9372026949020989390894) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 1157536165915082788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1071941383239876634) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730837) (lf 8855247886883911794712) (lf 9076870056433054236754) (lf 121508719730837)) (node (lf 12819226783) (lf 8855419042361449857082) (lf 12819226783) (lf 12819226783)) (node (lf 120410684874907) (lf 137452242346106) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084797) (lf 1099009160492515438) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550791341) (lf 7896125283639350624284) (lf 12550791341) (lf 12550791341)) (node (lf 128107132035269) (lf 9372026971011221946454) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105561) (lf 134150351650836) (lf 2105561) (lf 2105561)) (node (lf 3326229) (lf 7453223280784909303834) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112711552868493) (lf 3162467) (lf 9002956954059747770404) (lf 112711552868493)) (node (lf 64325524299813) (lf 8855392010868080934952) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 141304022548602) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 1107963583054921740) (lf 7584211025) (lf 7584211025))) (node (node (lf 712729) (lf 1144026468625399884) (lf 8781560004074392862770) (lf 712729)) (node (lf 138001394393267) (lf 9298077846437966217268) (lf 138001394393267) (lf 138001394393267)) (node (lf 999917878962176198) (lf 141300801519690) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 135805995245751) (lf 107763280756804) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270365) (lf 9298239960631389061144) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 9372026963314640552008) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 1157559258746617938) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663455) (lf 6567779561946705330196) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103915460010125) (lf 9372026939125384740892) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860593516738) (lf 141300398063649) (lf 119860593516738) (lf 119860593516738)) (node (lf 1099005867796758692) (lf 13288898596) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490077) (lf 1125991176643493914) (lf 3490077) (lf 3490077)))) (node (node (node (lf 927837191354318991) (lf 3309935) (lf 1071954578990022706) (lf 927837191354318991)) (node (lf 6936804533563976614036) (lf 9371765739143089799212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 1157559254585868308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 7748434228663000907788) (lf 16577880275) (lf 16577880275))) (node (node (lf 1270064576834273307) (lf 9371657637358869921808) (lf 1098989373041311818) (lf 1270064576834273307)) (node (lf 8389107771) (lf 9297996782744185028662) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 108863597846578) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554745) (lf 1107983374398439474) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99517145063557) (lf 9150296715071022415900) (lf 99517145063557) (lf 99517145063557)) (node (lf 178126521466949) (lf 9371909871923351961676) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087631) (lf 1157562559697469558) (lf 6376087631) (lf 6376087631)) (node (lf 2105473) (lf 7231925398996240449556) (lf 2105473) (lf 2105473))) (node (node (lf 131404458746023) (lf 7896026205547059920926) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793849485) (lf 17248583748) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 13289013298) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326259) (lf 1126008768829538330) (lf 3326259) (lf 3326259)))) (node (node (node (lf 14161436819) (lf 3424633) (lf 135253219131510) (lf 14161436819)) (node (lf 855785096552530086) (lf 8855419034664868462636) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 119311307530437) (lf 1044923634571608090) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 108861584424980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 981886983952621714) (lf 5829873772398985314328) (lf 8560235117180634153034) (lf 981886983952621714)) (node (lf 4228341815) (lf 9298140897932261146678) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 1157555959272161348) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243499579) (lf 137452242190458) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1384489) (lf 8855247889082935050268) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9372081009808703979598) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 13557153866) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 7748542319452104507412) (lf 3482023) (lf 3482023))) (node (node (lf 11879686289) (lf 8043699237328807100446) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 1157532865769537548) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389484621) (lf 15973531758) (lf 8389484621) (lf 8389484621)) (node (lf 3293509) (lf 9224443978236673507354) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 13221798021) (lf 3342675) (lf 1044943976207810596) (lf 13221798021)) (node (lf 1089973376620331187) (lf 9371765736944066543656) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436416017) (lf 141301338194002) (lf 5436416017) (lf 5436416017)) (node (lf 110621361578709332567638062) (lf 137455329034356) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117110136348821) (lf 3408255) (lf 7748515314347014651954) (lf 117110136348821)) (node (lf 12416524441) (lf 8855256909476329340980) (lf 12416524441) (lf 12416524441)) (node (lf 5973401683) (lf 1157552658589745188) (lf 5973401683) (lf 5973401683)) (node (lf 69826975031351) (lf 91270472122404) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117414157133615939724) (lf 9371765728147973521432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056831) (lf 9298239979323086733370) (lf 1056831) (lf 1056831)) (node (lf 8191345281055680184474) (lf 1157540566511796298) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389566525) (lf 1126034056791670900) (lf 8389566525) (lf 8389566525))) (node (node (lf 1523884) (lf 9371864809538799108124) (lf 1523884) (lf 1523884)) (node (lf 1044953874766045382) (lf 9150666044325327929434) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9445732885817342951584) (lf 11141333018) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424537) (lf 9002749782979330211866) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552966797) (lf 3309923) (lf 9003056033251550101540) (lf 112711552966797)) (node (lf 101716973740197) (lf 9298239969427482083368) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823505580115) (lf 1157515274120101908) (lf 185823505580115) (lf 185823505580115)) (node (lf 7584161841) (lf 8781316788803793485836) (lf 7584161841) (lf 7584161841))) (node (node (lf 712759) (lf 1144046259834699888) (lf 8560235103986494619698) (lf 712759)) (node (lf 105015911276699) (lf 9298086853637220974644) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568553951430) (lf 127554490212456) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117028513516011702) (lf 127554490056808) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319069) (lf 6198817663272125448220) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 7822347340931912024140) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 1157559260223012968) (lf 14832853205) (lf 14832853205)) (node (lf 69826438225983) (lf 8781388850795878055956) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879702695) (lf 6862963501421172195358) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 141303619682337) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 137449960325156) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260709) (lf 8560090975604278968346) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1225023082331373585) (lf 3539313) (lf 909834888009039940) (lf 1225023082331373585)) (node (lf 9002857884217955877012) (lf 9371846803936382615596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369477) (lf 738678859909857306) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 909835985775837196) (lf 16309182643) (lf 16309182643))) (node (node (lf 120407194837147) (lf 8855247882485865283600) (lf 1071972173323550802) (lf 120407194837147)) (node (lf 8389107757) (lf 7822338321638029361206) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 1157540564901183538) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 945863683417456708) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125906229502117) (lf 6641602571436743295004) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 9150666036628746534988) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604047) (lf 107761535320076) (lf 8523604047) (lf 8523604047)) (node (lf 1056881) (lf 8560090972305744085012) (lf 1056881) (lf 1056881))) (node (node (lf 3288719377) (lf 7379535385880762466334) (lf 3288719377) (lf 3288719377)) (node (lf 990906280989769868) (lf 17248698450) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1080992018976014504) (lf 134152364916786) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3350935) (lf 9002920919765170602010) (lf 3350935) (lf 3350935)))) (node (node (node (lf 46731190542357) (lf 3539321) (lf 1071967773129556042) (lf 46731190542357)) (node (lf 1107989974287311014) (lf 9372026947921477763116) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510330785941) (lf 1098966830100152346) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 1071938084704993300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51129237069837) (lf 9371648634557661675544) (lf 9224317903835385970762) (lf 51129237069837)) (node (lf 4228309039) (lf 9372062982216054931510) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 111063963279434) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140467) (lf 1098989369283215434) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 97318121824421) (lf 8043600157037493141532) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661570228418) (lf 9298140914424935563348) (lf 117661570228418) (lf 117661570228418)) (node (lf 729121) (lf 16375726196) (lf 729121) (lf 729121)) (node (lf 3178765) (lf 9224281845351552991252) (lf 3178765) (lf 3178765))) (node (node (lf 8855234388183685070992) (lf 8043735266125826129950) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439694991) (lf 1157552656979132428) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533741) (lf 115462277578826) (lf 8389533741) (lf 8389533741)) (node (lf 3539273) (lf 108862792564772) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 42333143965709) (lf 3318163) (lf 1126008769500626980) (lf 42333143965709)) (node (lf 1482805) (lf 9150422822457658785832) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 130852689395822) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 801718808393170956) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7822230220957885309074) (lf 3539327) (lf 909835988325974066) (lf 7822230220957885309074)) (node (lf 67624059232283) (lf 9297996781644673400884) (lf 67624059232283) (lf 67624059232283)) (node (lf 7986667603) (lf 1157559255659610148) (lf 7986667603) (lf 7986667603)) (node (lf 1684415537855774774) (lf 909817294212382756) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 6375858207) (lf 9298077831044803428376) (lf 6375858207) (lf 6375858207)) (node (lf 1564857) (lf 9298077857433082495048) (lf 1564857) (lf 1564857)) (node (lf 9224371956382669815962) (lf 1157560357721391178) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067049149) (lf 6567734525950431543316) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4094009381) (lf 9371900838335818137628) (lf 4094009381) (lf 4094009381)) (node (lf 12175328519692063703115) (lf 9372081016405773746266) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1990851) (lf 115459056353306) (lf 1990851) (lf 1990851)) (node (lf 3244315) (lf 882796796765044762) (lf 3244315) (lf 3244315)))) (node (node (node (lf 918828892453732493) (lf 3178861) (lf 9076897052742051069988) (lf 918828892453732493)) (node (lf 134702859460787) (lf 9372080988917983051816) (lf 134702859460787) (lf 134702859460787)) (node (lf 133605361361107) (lf 909815645347594260) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731607728) (lf 747687707492515852) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 972878685320454292) (lf 5829873768000938803216) (lf 9003083062545895768114) (lf 972878685320454292)) (node (lf 12550824091) (lf 9150548929844295155764) (lf 12550824091) (lf 12550824091)) (node (lf 8120901717) (lf 141303217438830) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 137450094706810) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078370853) (lf 6715326497336932417564) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 7896161338824648720460) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 1099009161767583854) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 108862792433684) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 131403519221927) (lf 8043564129339985739806) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 17248124940) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621357445551554600) (lf 13557350474) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457321) (lf 891820488694202394) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7674638256168252850316) (lf 3309941) (lf 1098986072358944836) (lf 7674638256168252850316)) (node (lf 4228309043) (lf 9150503889449974857772) (lf 4228309043) (lf 4228309043)) (node (lf 64327135158341) (lf 1157532866709061658) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 8781559983183671934988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008776339) (lf 9298077826646756917264) (lf 1108013064970485864) (lf 102815008776339)) (node (lf 12685107357) (lf 9371864823832450269238) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978123) (lf 1098976176418750514) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812229816) (lf 1107993270003089476) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1026915284316102788) (lf 8855211860285916020764) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111747289221) (lf 9372062994310682837068) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070927) (lf 135249326424076) (lf 14967070927) (lf 14967070927)) (node (lf 2105585) (lf 891820488291549204) (lf 2105585) (lf 2105585))) (node (node (lf 3288670225) (lf 7896044219945569435678) (lf 3288670225) (lf 3288670225)) (node (lf 61028331806795) (lf 17248993398) (lf 61028331806795) (lf 61028331806795)) (node (lf 1007723) (lf 127556503011396) (lf 1007723) (lf 1007723)) (node (lf 3473729) (lf 8781596019677272358938) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1243039680132481045) (lf 3277179) (lf 1044950573411795026) (lf 1243039680132481045)) (node (lf 3825639449) (lf 8043618181331607306286) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 1157562553523453978) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461493) (lf 738675010813853722) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663781805736230924) (lf 7527028270378879615000) (lf 9224416983027188301898) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 9371864826031473524794) (lf 8523341855) (lf 8523341855)) (node (lf 121510733373595) (lf 127556637696104) (lf 121510733373595) (lf 121510733373595)) (node (lf 138005018534075) (lf 1071972169565454418) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 128105521160359) (lf 8855274910680699322396) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532535098593321028) (lf 9372026969911710318676) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1827025) (lf 90169885884436) (lf 1827025) (lf 1827025)) (node (lf 3408145) (lf 9003056024455457079316) (lf 3408145) (lf 3408145))) (node (node (lf 168228903354419) (lf 9150566932148176764958) (lf 168228903354419) (lf 168228903354419)) (node (lf 131405532684431) (lf 1157562552583929868) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600843820) (lf 135253487173706) (lf 1639378441600843820) (lf 1639378441600843820)) (node (lf 3293515) (lf 1071947981786038308) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 1597587) (lf 3539279) (lf 891810593760493604) (lf 1597587)) (node (lf 102816485367955) (lf 9372026940224896368670) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465229) (lf 17248338062) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 135254024044626) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670547) (lf 3416479) (lf 1108013062823002216) (lf 117108525670547)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 108862658322468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150688575524852891828) (lf 909811796654243866) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 121508719730843) (lf 6715425574329711493144) (lf 9224480033421971603530) (lf 121508719730843)) (node (lf 12819292335) (lf 8855401027962940342330) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 135253219090550) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052310303523002) (lf 1099005861957632104) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1044936279962468516) (lf 8043681221830785957916) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 9371927891819419615318) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 115458653700116) (lf 2105565) (lf 2105565)) (node (lf 3178773) (lf 747687708432039962) (lf 3178773) (lf 3178773)))) (node (node (node (lf 112709673787525) (lf 3490145) (lf 9076707901557701165092) (lf 112709673787525)) (node (lf 29140480991253) (lf 9150503887250951602216) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 135250735906934) (lf 14027432081) (lf 14027432081)) (node (lf 139654017433774) (lf 1044913188271620108) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 3691241497) (lf 963877534855512118) (lf 1126008770440151090) (lf 3691241497)) (node (lf 11585104751533025091610) (lf 8043699249423435006004) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804116164807) (lf 97867676262450) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 1107975677817045028) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 999903581619609742) (lf 8855419023669752184856) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548465) (lf 8855419050058031251528) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 1071972170840522834) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 9002704743684521541652) (lf 2089087) (lf 2089087))) (node (node (lf 11611185293) (lf 9298140883638609985564) (lf 11611185293) (lf 11611185293)) (node (lf 981897982156300482) (lf 2105377) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16443547845) (lf 11141414948) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1071947981114949658) (lf 3391773) (lf 3391773)))) (node (node (node (lf 95668115996815) (lf 3211631) (lf 909824992404389938) (lf 95668115996815)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361344659) (lf 1071945231933227028) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 1098969577939697676) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029859676187) (lf 9371648630159615164432) (lf 9003056050843736145988) (lf 50029859676187)) (node (lf 4094124085) (lf 9372062981116543303732) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 141303754309750) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955257345633878072) (lf 1044932979615137842) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99517413531813) (lf 7895918118056491204636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 9371900864724097204300) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353181) (lf 1157560360539963508) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 1098969578476568596) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 16040583343) (lf 8855247890182446678046) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 17248190484) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108474212521) (lf 16510140534) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195187) (lf 1071965573300994074) (lf 3195187) (lf 3195187)))) (node (node (node (lf 14161191059) (lf 3309943) (lf 127556637737064) (lf 14161191059)) (node (lf 105015642841255) (lf 9298113870836938735660) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 1157536165243994138) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675405039931916340) (lf 91269398380564) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 981871590655615122) (lf 9372026932528314974224) (lf 1108019662040252532) (lf 981871590655615122)) (node (lf 12684992669) (lf 9150548930943806783542) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 1157536168062566468) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979451) (lf 130855172423790) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 11678318759) (lf 7527082315773431414812) (lf 11678318759) (lf 11678318759)) (node (lf 8412634141899923931268) (lf 9298239990318203011150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 11946541106) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1098987170662613012) (lf 3350935) (lf 3350935))) (node (node (lf 11879702673) (lf 9371783745845017919518) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 1157515273583230988) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533803) (lf 13557612618) (lf 8389533803) (lf 8389533803)) (node (lf 3195205) (lf 9076843004048964386842) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13221601413) (lf 3227987) (lf 891820489365291044) (lf 13221601413)) (node (lf 133602945163411) (lf 7379517376979811090472) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965261) (lf 17248600206) (lf 7583965261) (lf 7583965261)) (node (lf 13503584177088541573198) (lf 137454523727976) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 117110136316053) (lf 3539325) (lf 1108019659892768884) (lf 117110136316053)) (node (lf 12416622761) (lf 9298276001523035996206) (lf 12416622761) (lf 12416622761)) (node (lf 9003002017000365523092) (lf 945846092506480676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511255) (lf 1098962981004148762) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6936696433977169445004) (lf 9297969744653746339864) (lf 9224444009022999085138) (lf 6936696433977169445004)) (node (lf 17114325167) (lf 9150566947541339553850) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855771) (lf 137452242083962) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615709) (lf 1108016359747272814) (lf 8389615709) (lf 8389615709))) (node (node (lf 12483674284) (lf 8043699236229295472668) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906181) (lf 9298276023513268551766) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777825) (lf 135249863294996) (lf 1777825) (lf 1777825)) (node (lf 3211543) (lf 7748371185964799000602) (lf 3211543) (lf 3211543)))) (node (node (node (lf 95118293049477) (lf 3195235) (lf 9076743930354720194596) (lf 95118293049477)) (node (lf 64324987297813) (lf 9371909852132142661672) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 725164212334313492) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210993) (lf 1125977981564436492) (lf 7584210993) (lf 7584210993))) (node (node (lf 5838921753) (lf 1080983770423492698) (lf 9002920932959310135346) (lf 5838921753)) (node (lf 12685107355) (lf 9371864822732938641460) (lf 12685107355) (lf 12685107355)) (node (lf 1108007568621101266) (lf 115459862306898) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310192311) (lf 13288915086) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270361) (lf 9372026936926361485336) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 9298276015816687157320) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 1157560358258262098) (lf 8389369933) (lf 8389369933)) (node (lf 69827243663423) (lf 891802896105242644) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 846773498580074636) (lf 9372080982320913285148) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 141300800765985) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 115459727441956) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 891810593089404954) (lf 3359007) (lf 3359007)))) (node (node (node (lf 113261375897743) (lf 3457393) (lf 1098976176754294834) (lf 113261375897743)) (node (lf 9002857885867424759972) (lf 8043618180232095678508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929206032956583854226) (lf 1157560354097512468) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 8560090967907697573900) (lf 16577880243) (lf 16577880243))) (node (node (lf 1270064576834289691) (lf 9371720687753653223440) (lf 1107996572296069194) (lf 1270064576834289691)) (node (lf 4094074909) (lf 8855337975369133785142) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 141300533182514) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456473) (lf 1125997772907954226) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125906229469349) (lf 9297870667660967264284) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 8855419052257054507084) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604059) (lf 9530605580) (lf 8523604059) (lf 8523604059)) (node (lf 1056895) (lf 891810592686751764) (lf 1056895) (lf 1056895))) (node (node (lf 131403384938639) (lf 8043600158137004769310) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 2105542) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835670185) (lf 111062620389426) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391797) (lf 7748542322750639390746) (lf 3391797) (lf 3391797)))) (node (node (node (lf 945853788618653843) (lf 3449251) (lf 137452242387066) (lf 945853788618653843)) (node (lf 9076653869361651925158) (lf 9371927868729675431980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771155) (lf 1157552657918656538) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 909808498119360532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 6346382606463792283672) (lf 8781596046065551425610) (lf 1286173)) (node (lf 4228341807) (lf 9150666024534118629430) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 1157559257807093828) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445753914) (lf 945866981952340042) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 57728185999397) (lf 9297969746852769595420) (lf 57728185999397) (lf 57728185999397)) (node (lf 963883583378350274) (lf 8855401042256591503444) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778321) (lf 14094024786) (lf 778321) (lf 778321)) (node (lf 3514795) (lf 8560199058696801173524) (lf 3514795) (lf 3514795))) (node (node (lf 16174686381) (lf 9298077834343338311710) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717255) (lf 1157536164304470028) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389484589) (lf 16376184948) (lf 8389484589) (lf 8389484589)) (node (lf 3342661) (lf 9076897047244492931098) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 882795696851353733) (lf 3391829) (lf 1071965573972082724) (lf 882795696851353733)) (node (lf 1089971177462849682) (lf 7379535391378320605224) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965201) (lf 127552879132705) (lf 7583965201) (lf 7583965201)) (node (lf 13503584176538449985582) (lf 666610819571810316) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117110136283269) (lf 3441023) (lf 8781532982476628590642) (lf 117110136283269)) (node (lf 16711622825) (lf 9371765743541136310324) (lf 16711622825) (lf 16711622825)) (node (lf 7986683991) (lf 1071946882073083940) (lf 7986683991) (lf 7986683991)) (node (lf 1684415537923154006) (lf 801730903155294244) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 8117414157133615890572) (lf 8043618169236979400728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 466993) (lf 9372026955618059157562) (lf 466993) (lf 466993)) (node (lf 9224371956933029675162) (lf 1157552661139882058) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1126035156303298678) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1523886) (lf 8043708243428550230044) (lf 1523886) (lf 1523886)) (node (lf 1044953874766045380) (lf 9298239996915272777818) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2900074) (lf 97866870046746) (lf 2900074) (lf 2900074)) (node (lf 3473689) (lf 9076536759274302636058) (lf 3473689) (lf 3473689)))) (node (node (node (lf 774704907479523460) (lf 3342691) (lf 9076843009546522525732) (lf 774704907479523460)) (node (lf 101716973740181) (lf 9372026945722454507560) (lf 101716973740181) (lf 101716973740181)) (node (lf 185823505596499) (lf 801729254290505748) (lf 185823505596499) (lf 185823505596499)) (node (lf 111225898279995991730552880) (lf 747682209934295052) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1252047979033116696) (lf 1135043458626453624) (lf 8781596032871411892274) (lf 1252047979033116696)) (node (lf 138001528610995) (lf 8855392017465150701620) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 127554489950312) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371592886) (lf 130853024940142) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319065) (lf 6346391615862070296604) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 8855365009061525962828) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 1157560359734657128) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634747998) (lf 9076536755975767752724) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11879702671) (lf 8043555122140730982430) (lf 11879702671) (lf 11879702671)) (node (lf 6241755211) (lf 141303753916449) (lf 6241755211) (lf 6241755211)) (node (lf 66527500509225) (lf 11946737714) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309861) (lf 8781451904489196240922) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10035389090458612408332) (lf 3178869) (lf 945863685028069444) (lf 10035389090458612408332)) (node (lf 9002857885867424645268) (lf 7600977387255553949740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610195) (lf 141298385502234) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 945864782794866700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 102814874558611) (lf 9371765723749927010320) (lf 1098993771087822930) (lf 102814874558611)) (node (lf 8389107741) (lf 7896125297933001785398) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 1044932980890206258) (lf 14564270233) (lf 14564270233)) (node (lf 136905641107641) (lf 1044942875219787844) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 125905692565637) (lf 7527046286976412385308) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 9298239989218691383372) (lf 117111478853765) (lf 117111478853765)) (node (lf 6375989279) (lf 13288701964) (lf 6375989279) (lf 6375989279)) (node (lf 2105599) (lf 8781451901190661357588) (lf 2105599) (lf 2105599))) (node (node (lf 7583703087) (lf 7527109338470707314718) (lf 7583703087) (lf 7583703087)) (node (lf 990904631520952460) (lf 17248878696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117020815994978472) (lf 13289160772) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3375425) (lf 9076707896060143026202) (lf 3375425) (lf 3375425)))) (node (node (node (lf 46732801155093) (lf 3187075) (lf 1098989370893828170) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 9298276000423524368428) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704470319301) (lf 1157559254988521498) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028021) (lf 1098959682469265428) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85835946946058649289785356) (lf 6641539518842936737816) (lf 8781695125257353756746) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 9372080996614564446262) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 111063963017290) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067032763) (lf 1107996568537972810) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101716168335525) (lf 9371765730346996776988) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9371927890719907987540) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 16509943926) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244301) (lf 8560235087493820203028) (lf 3244301) (lf 3244301))) (node (node (lf 1466419) (lf 8043744273325080887326) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 1157555955514064908) (lf 131405532717199) (lf 131405532717199)) (node (lf 7583932461) (lf 127556905664586) (lf 7583932461) (lf 7583932461)) (node (lf 3162443) (lf 909818395200405540) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 42334217707533) (lf 3375457) (lf 7748542328248197529636) (lf 42334217707533)) (node (lf 31339638579237) (lf 7822320299542938452008) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 130851414220910) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 882783601685987340) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7822230218758660702340) (lf 878288799225069596) (lf 1044943977147334706) (lf 7822230218758660702340)) (node (lf 34638576115739) (lf 7822320306140008218676) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441748167) (lf 1107975676205760545) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775538391) (lf 945846091231412260) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551960982613844549658) (lf 9371864807339775852568) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564849) (lf 9371864833728054919240) (lf 1564849) (lf 1564849)) (node (lf 1810525) (lf 1126010968322555978) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 891797398547021844) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3020201997) (lf 8043744272225569259548) (lf 3020201997) (lf 3020201997)) (node (lf 1486246156383649867) (lf 9298276037806919712880) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16242213058) (lf 127553684439066) (lf 16242213058) (lf 16242213058)) (node (lf 3277083) (lf 108862792482842) (lf 3277083) (lf 3277083)))) (node (node (node (lf 918828892453707908) (lf 3244397) (lf 9224471005331995918372) (lf 918828892453707908)) (node (lf 99517816152213) (lf 7527082324569524437036) (lf 99517816152213) (lf 99517816152213)) (node (lf 133604958691475) (lf 1157536164841340948) (lf 133604958691475) (lf 133604958691475)) (node (lf 9445818464106941382832) (lf 882796795825520652) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118759605141657) (lf 6641530507245635469328) (lf 9224443991430813040690) (lf 118759605141657)) (node (lf 16845856947) (lf 8855419039062914973748) (lf 16845856947) (lf 16845856947)) (node (lf 5973385241) (lf 134151559610401) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950943320) (lf 882803393029505074) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1315079681447624741) (lf 6862900449926877265948) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663171) (lf 8043735291414593568844) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1157559260625666158) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 909818394126663700) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12819226791) (lf 6715425577628246376478) (lf 12819226791) (lf 12819226791)) (node (lf 6241755205) (lf 1163297) (lf 6241755205) (lf 6241755205)) (node (lf 1621361843598065704) (lf 14094221394) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506473) (lf 8560172040397571784730) (lf 3506473) (lf 3506473)))) (node (node (node (lf 936845490254913678) (lf 3342709) (lf 1107993271613702212) (lf 936845490254913678)) (node (lf 7986405427) (lf 9298077842039919706156) (lf 7986405427) (lf 7986405427)) (node (lf 46734814781461) (lf 108861986185242) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 9224281840953506480140) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194820755) (lf 9371864802941729341456) (lf 1126027463480000616) (lf 120407194820755)) (node (lf 16980091067) (lf 7896161326730020814902) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 1157559256599134258) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445854497302006923448) (lf 1126007668512604228) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1026919682362613892) (lf 9297933718055750565916) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125907840311429) (lf 9372081008709192351820) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587355) (lf 9933275156) (lf 17114587355) (lf 17114587355)) (node (lf 3187075) (lf 909835986312708116) (lf 3187075) (lf 3187075))) (node (node (lf 7583703081) (lf 8043618172535514284062) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330891) (lf 16778535034) (lf 61029271330891) (lf 61029271330891)) (node (lf 876619) (lf 130855037943876) (lf 876619) (lf 876619)) (node (lf 3506497) (lf 9002956948562189631514) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1243039680132513813) (lf 3309947) (lf 1071972171176067154) (lf 1243039680132513813)) (node (lf 8120639541) (lf 9297996778346138517550) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 91270472278052) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664330421) (lf 91269801033754) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86322065875085) (lf 6641602569237720039448) (lf 9003083075740035301450) (lf 86322065875085)) (node (lf 12819325111) (lf 8043708259921224646714) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139035) (lf 141302815047784) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052860663513306) (lf 1098993767329726546) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 128105521160357) (lf 9150422815860589019164) (lf 128105521160357) (lf 128105521160357)) (node (lf 1477237858288402505) (lf 9298276022413756923988) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 2105567) (lf 11141283860) (lf 2105567) (lf 2105567)) (node (lf 3440913) (lf 9003083046053221351444) (lf 3440913) (lf 3440913))) (node (node (lf 168229171789875) (lf 9298140884738121613342) (lf 168229171789875) (lf 168229171789875)) (node (lf 8781650092566125297862) (lf 88520619311124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639371844128178220) (lf 137452510462026) (lf 1639371844128178220) (lf 1639371844128178220)) (node (lf 3342667) (lf 1098969579550310436) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 13020315780) (lf 3293521) (lf 7453286336677250744356) (lf 13020315780)) (node (lf 133602810945683) (lf 9298275992726942973982) (lf 133602810945683) (lf 133602810945683)) (node (lf 7583965263) (lf 97867340562482) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 137453047332946) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 3441021) (lf 1126027461332516968) (lf 117110136283283)) (node (lf 12416639145) (lf 9371864819434403758126) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 141300533067812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 945840593673273370) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 103914386137229) (lf 7527082313574408159256) (lf 8781695129655400267858) (lf 103914386137229)) (node (lf 12819292319) (lf 9298122885732774887482) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 141303754571894) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 1108013061212389480) (lf 2072701) (lf 2072701))) (node (node (lf 1044936280432255142) (lf 9371846795140289593372) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035271) (lf 9150666042126304673878) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810593) (lf 127553281785876) (lf 1810593) (lf 1810593)) (node (lf 3277077) (lf 6567779565245240213530) (lf 3277077) (lf 3277077)))) (node (node (node (lf 95118293082253) (lf 3514795) (lf 9224281854147646013476) (lf 95118293082253)) (node (lf 64324987412517) (lf 9298077839840896450600) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 141303754113142) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 1071934786035892236) (lf 1974385) (lf 1974385))) (node (node (lf 5838725145) (lf 1144021519950659638) (lf 7748542335944778924082) (lf 5838725145)) (node (lf 12685107379) (lf 8855355988668131672116) (lf 12685107379) (lf 12685107379)) (node (lf 135804653068487) (lf 141299190906930) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 1125990076326559780) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1318945) (lf 9298140881439586730008) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 9150566955237920948296) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 1157555960211685458) (lf 6241820749) (lf 6241820749)) (node (lf 69827243729007) (lf 9076491719979493965844) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12684992653) (lf 9371927859933582409756) (lf 12684992653) (lf 12684992653)) (node (lf 113263389532354) (lf 10805690497) (lf 113263389532354) (lf 113263389532354)) (node (lf 16443547813) (lf 97867541135396) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 1098969578879221786) (lf 3440925) (lf 3440925)))) (node (node (node (lf 113260302041231) (lf 3244399) (lf 945853789423419442) (lf 113260302041231)) (node (lf 103915996881045) (lf 9371756731943835041836) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929206034056162730178) (lf 1157555956050935828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 1107976777194455052) (lf 16443662515) (lf 16443662515))) (node (node (lf 50031738724379) (lf 6862900443329807499280) (lf 9224444001326417690692) (lf 50031738724379)) (node (lf 4094124077) (lf 9372080995515052818484) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 141304022745210) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554793) (lf 1071954577379409970) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 95119098552453) (lf 8043492070646436053020) (lf 95119098552453) (lf 95119098552453)) (node (lf 178125984563269) (lf 8855401037858544992332) (lf 178125984563269) (lf 178125984563269)) (node (lf 9298154428528259072156) (lf 1157562559563251828) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099197104318) (lf 1107976777731325972) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 16040452239) (lf 6863008537417445982238) (lf 16040452239) (lf 16040452239)) (node (lf 121509793849541) (lf 10805788698) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 16778575994) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277107) (lf 1098987171065266202) (lf 3277107) (lf 3277107)))) (node (node (node (lf 12013756563) (lf 3375481) (lf 130855172620398) (lf 12013756563)) (node (lf 135801968418983) (lf 9371900847131911159852) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 945844442769276954) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675407238955171892) (lf 801722107062272020) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 981886983952629915) (lf 9298275985030361579536) (lf 1126034060549767284) (lf 981886983952629915)) (node (lf 16980091053) (lf 9298122883533751631926) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 1157540566109143108) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727731871803) (lf 134153707307124) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12215189671) (lf 7822230220953321111580) (lf 12215189671) (lf 12215189671)) (node (lf 8412670170696942895236) (lf 9372026966613175435342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587343) (lf 13154500676) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 1107994369917370388) (lf 3416479) (lf 3416479))) (node (node (lf 16174686383) (lf 8043681222930297585694) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967751) (lf 1157522970164740108) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584178253) (lf 14094483538) (lf 7584178253) (lf 7584178253)) (node (lf 3227973) (lf 9224416956638909235226) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 11074183301) (lf 3277139) (lf 909835987386449956) (lf 11074183301)) (node (lf 133603213598867) (lf 8855256902879259574312) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436448785) (lf 111061480095818) (lf 5436448785) (lf 5436448785)) (node (lf 13503584177088541573166) (lf 134156391448686) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 99516339626117) (lf 3359103) (lf 1126034058402283636) (lf 99516339626117)) (node (lf 12416622745) (lf 9372080992216517935150) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 1157540563961659428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827109511223) (lf 1107970180258906138) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117288054694580748428) (lf 7527091320773662916632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516153) (lf 9298140900131284402234) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 141304023007354) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615677) (lf 1126030758256787566) (lf 8389615677) (lf 8389615677))) (node (node (lf 12483674284) (lf 8855355975473992138780) (lf 12483674284) (lf 12483674284)) (node (lf 8560262142083443769540) (lf 9372062999808240975958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105553) (lf 137448886583316) (lf 2105553) (lf 2105553)) (node (lf 3277079) (lf 8560027925209495666714) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112710479093893) (lf 3228003) (lf 9224317882944665042980) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 8855419032465845207080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1522266157846528083) (lf 1157509776561881108) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 62129856913489) (lf 747678911399362572) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 450591) (lf 1117024662070427760) (lf 9076707909254282559538) (lf 450591)) (node (lf 16845873339) (lf 7822347327737772490804) (lf 16845873339) (lf 16845873339)) (node (lf 1108004270019068102) (lf 141301338390610) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1144050661371822294) (lf 111061815640138) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270353) (lf 9372062965723380514840) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 9372062992111659581512) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 1157562557281550418) (lf 6241755165) (lf 6241755165)) (node (lf 69826975227999) (lf 7453223277486374420500) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1433647) (lf 6862945487022662680606) (lf 1433647) (lf 1433647)) (node (lf 5436448843) (lf 141301337702433) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642313) (lf 127554355527716) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 7453286331179692605466) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1225023081257508876) (lf 3482023) (lf 1107983376009052210) (lf 1225023081257508876)) (node (lf 9002857885867424759956) (lf 9371783753541599313964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929206034056095482002) (lf 1125988427461771284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 8781451896792614846476) (lf 16846315731) (lf 16846315731))) (node (node (lf 87421711769747) (lf 7527082309176361648144) (lf 1126010970805583946) (lf 87421711769747)) (node (lf 8389107765) (lf 9150485880549023481910) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 1157536166854606898) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456441) (lf 108864805650500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125905424130181) (lf 9371657643955939688476) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840344261) (lf 9150566957436944203852) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087583) (lf 81373255860236) (lf 6376087583) (lf 6376087583)) (node (lf 1056893) (lf 7453286327881157722132) (lf 1056893) (lf 1056893))) (node (node (lf 8781505959783715618958) (lf 9150404802561591132190) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990906280989769924) (lf 17248632906) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117024664621449416) (lf 115460666966066) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359035) (lf 8560199061995336056858) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220629) (lf 3473785) (lf 945866983562952778) (lf 1220629)) (node (lf 1107989974287311026) (lf 9150666019036560490540) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510330785989) (lf 1071945232335880218) (lf 121510330785989) (lf 121510330785989)) (node (lf 134706483601589) (lf 945837295138390036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15944730714125) (lf 6862891440528599253016) (lf 9002956974950468698186) (lf 15944730714125)) (node (lf 4228341791) (lf 9372026953419035902006) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 1157560357318737988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13946297033705294348346) (lf 1044946173754671178) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1333122668064800809) (lf 6863008536317934354460) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 113263121064130) (lf 9298122900026426048596) (lf 113263121064130) (lf 113263121064130)) (node (lf 761945) (lf 15570419816) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 8781559987581718446100) (lf 3547567) (lf 3547567))) (node (node (lf 11879653521) (lf 9371864810638310735902) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 945844441829752844) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181279277) (lf 16510402678) (lf 7181279277) (lf 7181279277)) (node (lf 3424585) (lf 9224470999834437779482) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1155085) (lf 3424597) (lf 1098987171736354852) (lf 1155085)) (node (lf 1089973376486105234) (lf 8043618178033072422952) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 101553901283135817486237712) (lf 127554154512488) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735759) (lf 738668413609869324) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6641530511650192507012) (lf 3473791) (lf 9076680887656518287410) (lf 6641530511650192507012)) (node (lf 16711622809) (lf 7822257255745224917044) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 1157555957124677668) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684415537923153974) (lf 882795696448110628) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 4228112411) (lf 7822338305145354944536) (lf 4228112411) (lf 4228112411)) (node (lf 96718788214909369626001440) (lf 9372080998813587701818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029609626) (lf 1157555959674814538) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 6051225691885624573972) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9372026973210245202010) (lf 1663051) (lf 1663051)) (node (lf 1990885) (lf 107762474844186) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 9224110711864247484442) (lf 3490073) (lf 3490073)))) (node (node (node (lf 918820095555379332) (lf 3178857) (lf 9003083054849314373668) (lf 918820095555379332)) (node (lf 134702591025331) (lf 9298275998224501112872) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953392339) (lf 1157522970701611028) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731804368) (lf 8781343810401557757964) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10330573028833030774804) (lf 1144052856904466556) (lf 9002956961756329164850) (lf 10330573028833030774804)) (node (lf 12819325083) (lf 9298113875234985246772) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 141302814785640) (lf 8120901719) (lf 8120901719)) (node (lf 1144050111280234678) (lf 134151559823476) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319057) (lf 6420178592157042720796) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 9150512914241415659596) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 1126027460996972648) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634747966) (lf 801732003069575188) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 16040468655) (lf 9371720695450234617886) (lf 16040468655) (lf 16040468655)) (node (lf 5167996941) (lf 141304022384673) (lf 5167996941) (lf 5167996941)) (node (lf 1621361844068098120) (lf 13154697284) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326245) (lf 9002812833374113513498) (lf 3326245) (lf 3326245)))) (node (node (node (lf 97316511015053) (lf 3228021) (lf 1044942876830400580) (lf 97316511015053)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 801729254693158938) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 1071965572361469964) (lf 2007157) (lf 2007157))) (node (node (lf 120407060603027) (lf 8043618164838932889616) (lf 1071984267951456360) (lf 120407060603027)) (node (lf 12685107381) (lf 9150503894947532996662) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 1157552659529269298) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 1071964472984059972) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 810742502202318980) (lf 7822194192156302082076) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907571875973) (lf 9372026965513663807564) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523603999) (lf 111060070252556) (lf 8523603999) (lf 8523603999)) (node (lf 2105597) (lf 9002812830075578630164) (lf 2105597) (lf 2105597))) (node (node (lf 3288703017) (lf 7600896314765679738910) (lf 3288703017) (lf 3288703017)) (node (lf 990906280989720716) (lf 17248927854) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117024664621220008) (lf 111063828348996) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3408193) (lf 9224281848650087874586) (lf 3408193) (lf 3408193)))) (node (node (node (lf 46732801187861) (lf 3219847) (lf 1107996570148585546) (lf 46732801187861)) (node (lf 3825655833) (lf 9372062976718496792620) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 1107974029354909722) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641074869) (lf 1107966881724022804) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663781805736280084) (lf 6862900447727854010392) (lf 9003056054142271029322) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 8043681238323460374586) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439131) (lf 141300801781834) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578857179) (lf 1126010967047487562) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 128104447402149) (lf 7600896313666168111132) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 9150666041026793046100) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827037) (lf 16778379386) (lf 1827037) (lf 1827037)) (node (lf 3293453) (lf 9002956945263654748180) (lf 3293453) (lf 3293453))) (node (node (lf 32439284441139) (lf 9150548917749667250206) (lf 32439284441139) (lf 32439284441139)) (node (lf 131406606491847) (lf 1157559254048997388) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389238829) (lf 130855440597066) (lf 8389238829) (lf 8389238829)) (node (lf 3244363) (lf 945847192219435044) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 42334217805837) (lf 3408225) (lf 8560199067492894195748) (lf 42334217805837)) (node (lf 64325255864371) (lf 8043681228427855724584) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448465) (lf 141303217242222) (lf 14027448465) (lf 14027448465)) (node (lf 139654084813006) (lf 108861181755404) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 7822230220957683957892) (lf 981891931620196380) (lf 1071965574911606834) (lf 7822230220957683957892)) (node (lf 67624193450011) (lf 9298059832039456702516) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415303) (lf 1107975676944629796) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538359) (lf 1044925283033743396) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 855771900802187406) (lf 9298113859841822457880) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564833) (lf 8855392028460266979400) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 1157562556744679498) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606975676) (lf 7453178241490100633620) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11879686309) (lf 8855401011470265925660) (lf 11879686309) (lf 11879686309)) (node (lf 1486246157188956235) (lf 9372063014101892137072) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16443580645) (lf 130852219371546) (lf 16443580645) (lf 16443580645)) (node (lf 3293467) (lf 909818394529316890) (lf 3293467) (lf 3293467)))) (node (node (node (lf 113810124972175) (lf 3260781) (lf 9224480012531250675748) (lf 113810124972175)) (node (lf 134702322573477) (lf 7822230229749414133804) (lf 134702322573477) (lf 134702322573477)) (node (lf 133605361377491) (lf 1157540562887917588) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011328954544) (lf 108862792368140) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 972878685320454292) (lf 6862891436130552741904) (lf 1098987173883838532) (lf 972878685320454292)) (node (lf 138001260109979) (lf 9298140896832749518900) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901705) (lf 134151559979124) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943288) (lf 108863597690930) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 160531650773029) (lf 7379409283991684235292) (lf 160531650773029) (lf 160531650773029)) (node (lf 1728707) (lf 8855392030659290234956) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 1157560360137310318) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889967) (lf 945847191145693204) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11745419407) (lf 6862999530218191224862) (lf 11745419407) (lf 11745419407)) (node (lf 5167947789) (lf 1319054) (lf 5167947789) (lf 5167947789)) (node (lf 132506789388489) (lf 15570616424) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522857) (lf 909835986715361306) (lf 3522857) (lf 3522857)))) (node (node (node (lf 936845490254913676) (lf 3211639) (lf 1126007670123216964) (lf 936845490254913676)) (node (lf 101717107957927) (lf 9371864818334892130348) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158293) (lf 108862456938522) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 8781596011980690964492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073901723) (lf 9371900831738748370960) (lf 1099009164250611822) (lf 120409073901723)) (node (lf 12685058221) (lf 8043735279319965663286) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 1157560356110778418) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854496202495295672) (lf 111063963123786) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1026919682631049348) (lf 9371720694350722990108) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 8855392031758801862734) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070879) (lf 10335928346) (lf 14967070879) (lf 14967070879)) (node (lf 3252619) (lf 945864783331737620) (lf 3252619) (lf 3252619))) (node (node (lf 7583703057) (lf 8855274911780210950174) (lf 7583703057) (lf 7583703057)) (node (lf 1504262754990161999) (lf 17249026170) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 8255299691) (lf 134153572876356) (lf 8255299691) (lf 8255299691)) (node (lf 3522881) (lf 9076743924857162055706) (lf 3522881) (lf 3522881)))) (node (node (node (lf 99516071190675) (lf 3342715) (lf 1098993768940339282) (lf 99516071190675)) (node (lf 3825541145) (lf 9371783754641110941742) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 1157522971775352868) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 801725405597155354) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506572230805) (lf 7527046284777389129752) (lf 9224444004624952574026) (lf 121506572230805)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 141303217700974) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663513274) (lf 1108000966584483922) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 828759099802173604) (lf 9297996768450533867548) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12101532535098593321028) (lf 9372081013107238862932) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1826977) (lf 97866467393556) (lf 1826977) (lf 1826977)) (node (lf 3457297) (lf 9076870022348193775636) (lf 3457297) (lf 3457297))) (node (node (lf 168229171806259) (lf 9371927861033094037534) (lf 168229171806259) (lf 168229171806259)) (node (lf 8191291231262545068174) (lf 88521021964314) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441197944876) (lf 127557442535506) (lf 1639378441197944876) (lf 1639378441197944876)) (node (lf 3391821) (lf 1107976778805067812) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p40255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d643ab832f06521694344867f06d2191c0088013049549ee03292798012001a93bc031000d49c63aa875b15de10540ef812f0eb22bcc3a59270a4eb1d5c3aa8af50eb62bbc20a81df025e1d64579874b0cb212ec938c6c510d61da43be8050a4bb1d543ac8af30eb62bbc3ab8af50b1e162c199832f24ba16b42d88a13072a06242f985f10b52292c56d8145069a2a54344926d8cb62f624e8c7570eaa2bd43a5857d066a0c8429882d50aea03e418b811b0182274292ec7550eb22bcc3ad8aef0eae2bd42c785850be617c45258adb24ea497493883d7002e00ac01988d512ea04bc0ef853105aa49a43bd87670f4a03e407d926d098649cc48952758eaa1d64579858b065e0a0c8e78912a4bb1d543ac8af315c212ec3ab8af50cb21d6c57785f115b617cc525874b06660ca4362886b0ed21df45ea925d17b223542cf81df0d1249a40d681450ba149a600b802b11aa04bc93452738eaa229c2c58335065e02fc0458081000d49c63aa875b15de1d5c57a834d24df17c456d526d81821d543ac8af30eb62bbc3ab8af50e96163c2c58585066a0ca4037848f0222195c4ba86c501de21ac2f985f10ed2292c56d877d07ae00ac46a926b83be49a620a8054a4cf1a04932c6410959498e2768d12a4c321a492fc885110549762c78335066600ac02f525b8cb212ec29486c523df119c8f78868a4b3494c1a552578eb21d6c2e852558b2a463c41552538fda1d940a152518f6a493e40d87eaa49b19142ce524b8ede1e62924c0332465491e29882d501f1491662686bb1885490e3738c7aa483044491fc067000d48f68e18868a47733b491cc347246f16543f1923590ea20aa919c585066a0ca408a8061022548c632882bf00ce086289ac5a70c8e44d25a7c75b0eb22d3c2f88b92a2630ecc898522f8b1e162c0068394a45b01a4003522b845a050a914c7550ace164a904c1e9028a4822179c4b70ea209e41798691062e1b0c8fa87d8a44f0cec1b95225864215f4091522381aa001a910c5750e72223c40e521f85c204cc04180d70221485e0998539242d481613e8751058a1bac902521d82660b6c17e8336a437168c0ae52198c86167290bc55b0b2548562668488a3ff0ce420d855b241e47fc2c983a3099a0da231fc75b084e18fa5f4cbe917d60cda909c64904dd48463ad863ea41f14cc29a8368986730cc6188336a41b018404b47d78fae0c5a905c6290c2147fe20d91ff0b2548260b4817ea40f0ce41b352058e7247b68f68316a40705140c452018c821ac28ffc38307fd47f619d8006a3f7192435751f98ede20a28fbc16104d547d63b4886aa3e715d43d28885103d47c609985430066044a8f7c885102920963b688250ae947b63ea888f9122223a3c6c8770f1940be81784e9204d47ae26986dc8f3721843cd4c819906320419b51e98b420d9a8f3c4830499479615a82650ca208628f1c5cd0dbd478609a91cf0b160cda8efc6490b3947760a282df0499476e16f81e9066d47662d483ce823f04c408f51d78a821c8a8eac24302ea05728dfc339237d474e26891cea3a319442ce44d5826a135405e51cf826a02f28e6c7f710191e7e3cf881b10f9472e19e83aaa3931cfc35b47cf91221f3a8e3c06b00c63cc28e2c2bd03290f061cc83c086db0cec1b6473d8e9a1cf28e1c8850f4947063a98635062e213442787daa37f11dc22651bd901a46ee4308878a373069401a51b78b4e16728dac64d0b3946ce03180069007224440151b19022199c3b1885a907721d441d51af8eba20ec2fc51ad8492057a8d5c82d0b291e3e424878ea35315f419a832101ba0482543c75b0eae1d545478a8b0be22a1a50dc5850afa01ac033851494330ccc1948013001a06b202dc58f066a0ccc015805a942b1d6c3ac8a1b142a16bc50c51658c9645928d3c3d92265464e3ab875523254696321867ea347003c00351a18eb61d642d985b515d9467e327859ca33b1d6c3aa861ea337177489947f790c21fda8ccc5d92275274609089d0a32f17cc52547b788b645da3b2c7650f6d45be8b7880ea32b0eb41a551938ca20af437f5191867a00341e48368a31f1d743d78142a31b116c8c5c43323130d2c8c3d11f101146160088006a30702548c0c087000d1e1643a8784819703bc065517f892210d28bec1fd22d210ca8bdc81b102145d68ba8594a2f3197c8bbc595086645d641891739092203a8b8c3850b9d45be3b0916d906244aa8b5c43503fe45a6408881b0f91459e6a2845b19dd44ee2ca913b03fd45963ac8755065e0c8413586b0a2c70edc894516180ea312a8afc00f013d45762c58585001e004c247515b81de01f28acc76122af20c42ca514780ca451a8aac2272292454e0a191518f86453e43a87aea29b45248a5d13b0b29452611381fc8ee721d43b95147802211dc04f51458bba44a28a1d1150fed4506114913f8b2a44f60fe913b906244e642487c6a26f0eb489451358eb21d5c11f8680a26744941d05131873e448689083468ff7206c3fd512f905e44aa896c3b1073d44ae2ec8594a25344941cf5127801a001a892c75f0fed448e1cf834b22431fd488fc8750fc544763ac8755094a1aba88dc19d076e03bc010475f8ebe44664178594a22f12ac357511590c220ba889c75b0eaa0704310511186660cbc0b08180a21f163c2c5836b071d) (ReplayFast.packedGroup 6 0xe442e7491d890649f2118ca290822167c3ad87590ba21f1c11887550eb62d5c3ab8b5d0be6297c4558007145210442cf832906662bcc3ac858f0b0a0cd4197891d0c8e019c3408111040600dc02e817f037e482248eca290822167c11887550eae0ca43e388ab0eb2162c2be8335065e092c34088310c8219141b28385095202fc5a5891d085a244e05681dc885b0cbc190826e80ff08c43aa87c711561d645ad832f06520a0c13e8279123a2ab40ee800700fe080c12544118eaa1f1c4558411236610b411887550eae2d743ac8b5b0b161614197832904aa292c2448aad123a2d14415c65b22c110b620887550f8e22ac40744118eb61d545ab875716ba17cc51485ad04621d645ad874b065e0ca41268aad0cb609f464d8cdd044a312c415816b082210ac92d8b4508ee33b4489834a88231d643aa8b5b0eae2d74118832f06520934556865b193633741128c4b176609f41678af3002e1f1c51485ad11561d2c2c585850afa34ac2088b4b096e1b1443487670f4a220c8a18485168a14a421680fb0e2a2d444c986e101fa14528a1c5a106ca0e1468144118eaa1f1c51488ab0b1615f424884110b420d941c284aa88231d643aa8b5b0eae2d74118832f06520934556865b1a5620ac0b58bb3193609f4167875b16ae17cc51485ad0e96162c2c28ced090a2d1409f84bb0a521ebc3da86c50eba1d8c434886b10121fac3b38769086a0d1c441882108221c54270857490571d54118832f06520934556875916b61d5c5ae865b0eb628a42eb837516ae17442d08ced068e1f8c3ae882b0bca16525d2c59f0ba12376197832923ce092a46ac34b24a205023e3c2310eaa1d5c5ae875b16ae0ccc19487c7145216b411887590eaa2d6c3ab8b5d0eb62d5c3a5858b066a0cbc00b800911aa2e9405f85f3123a297c261828300461b1446e887303be105402a876f8ede1e0a89ec65b00e2312a58ec6470b392bce19982310eaa1d5c5ae875b16ae0ca43e3c1ad0f8d28a63ac875516b61d6c5ab8af314522bee2d88bd495e708c4543c333065e0622118c7550eae2d743ad8b570f8e069411848318eb21d5c2c585850d021a0c3228486901f01ac00342318eb21d545ad875b16ae162c2c2833506660cbc19482310b5a16c4514880f1062051c0a28149155a2a1c08a8993030e02fc48e911300e22a563148c46950f1d643aa8b5b0eb62d5c2d88a290b5e2c7445585ad0b1e162c199832f072a061c1b484830c52444c69e48318eaa1d6c5ab87570f8e2d72407c7550eb22d6c3ad8b57046216c4514875716ba196c4078aac85e7163c19a833300bd08c611885a30eb21d6c2e8875505e62ab43ab8b5d0eb62d5c407c1450f8f17cc52f47618b461d6c3ac81770ba10bce3ac87550eae2d7410d82310b461d6c5ab858f066a0ccc19783210bca1f1c89a86810c8219142e885cf02ee017c13688dd03ba04bc0ef859506ea086c3ab87590d0611443aa875b16ae2d742f98a5f059e2d6c2c5857d105620c43ae87610fc6203c1a28a9503ee2bec0c58a8705e62d2c21884a9070a339a54ac45119be2bcc66947c78eb21d545ad875724da2d72118c7590eaa2d6c3ab8b5d0eb62d5c2f98a5f0462169c0a98d330cb62ab2118c7550eb62d5c3ab8b5d0bca1d645ad82311a66196c38486591a722a5432786510c92348c66b8d3522b21f1c40781fb15e71a442184a958eae1d5437f8299057a165489e8cd684631d543ad8b570eae2d742f28759226a335c11886810cfe086c2288a951a4611d46748ae1a46e0d2a568c82b0b292a563ab87550b2a20c43b087c7101e07f421982990dce1bfc69c42318cae1d543ab8b5d02721d645ad858b0b0a0cd419783290c86191469c8a950e1e2ab4341823109060454621899300e202fc48e423188a209f4691874b0b1616142438ce900de0d2c11887e30f9a1d743b3880910d210c425b86c4952b1914691875511560924621866f24fa2d1422e8ce8942716548a1839c93a301a42444975868e244e928813e91ab1d643aa8b5b0eae2d7419783290cae196c32c8aad168a09540378093011a264c48e812b0a620b5407d84c30506229e05b87a5110a1e42426c76b10991fc63ac87550d611a2642787f08d071a242cb86828f7f004c0c441dd8eb61d5c3aa8af515de465c3aa875b15de1d5c57a81dd24dd1dee037848e83bb1d543ac8af3114e244c141812d24ba2b4425f875b15de10440ee8017006600ac4ba88d503be49a43bd877f0ece1dac3d287db104627420eec7550eb22bcc3ab8af515c2196c54a88a712260a0c3ad8aef24ba2b442d784bf0822163c2c2833306520f5c0d68341027205141bf8a130fe607740b8876f0f7d2b863aa875915e6229c48982830eb62bbc92e8ad10b5e12fc208875715ea1d2c2c785850d8a17c44378adb0ed61fc41bf8ae106820f5a453d273114d2b863aa875915e60a0c00b87550eb62bbc3ac8af324ba2b442d784bf0eae2bd493885f111aa00ac56d4a4b8b160cd419780ba914f1d543ad8aef0eb22bcc92e8ad10b5e1d5c57a88a715c2196452592751432465a93ac36723d216946994a4b8eaa2b842c2858f0eaa1d5c57a875b15de497456885f115b60f5c00b875915e616bc453858b066a0cbc2f98a4b005600c446a9275050609f44898a95000e01fc05d527f8eb61d642cf85cea4fb)) (q (ReplayFast.packedGroup 6 0x24b40058009001a491c32b828309861d2c199832f252e06242d686c510d61da43ec859f106248f45029299250d491e3ab87550eb62e843ac8b9f0b1616141978329250148f63ad8755116648f4941800700121d543ad88b3247a4a0c003800d00164584496875717421d645cf858b0b0a0cbc194924725014a0e2be83350642019c0905247a50648f432391350cae1d543ac875b173e4584496828309861d2c2be833506660cbc1908001252e06242d686c510d221ac3b387690f4a1f6494c821902421d543ad9161125a04b400b875717420304068924713554a663f887550eb21d6c5cf9161125a0a0c096875717421d2c1008161162a2a2c16582ed062e074c0e888e5004629ca94bc75b0eb210445d2922ea50748f432391350eb61d5445987590eae162c2c28333065e1a0c340859f0b4a121c0359297000d48f61978321250648f41375297a45e062420852959936312c1128cdca47b1d543ad9161125a22cc2be8335065e0ca41908121251a48f400391270016092c94792938c9644745e6528f8eb21d5c2c585851056121c341523d8eaa1d6c45983210afa0cd4090928d01821a2c3ac8b9f22c224b414184c3025a005c3ab8ba10e964a2403489ab105614c416a865701f248f4360528d80124972941c7550eb6458449688b30eb24a0c35886410c9620ac004800700c24a2a415c7570eaa1d6c5d08759173e162c2c2832f0652093c244882aa50707743f887550eb21d6c5cf8757174222cc1978329251a001c0058009001a4a0c125869115862e2c32d928ea5231f6418b528f8b1615f419a8333065e0c8409284b102ce05a40c4804306de17144188bd8a51b1d543ad9161125a162c2be928b00d212b4947528b8afa0cd41908120a513161419a8329019e0442941ccdf0eb61d541978329001600241258ca1189a0894561491385862c523f8d2830eaa1d6c8b0892d116615f419a832f06520c840039289251a4a443f8928b049d1fc63ad87590eae1d542c5857d065e0c842d39135122609ac33f81dd015a2e2c21c87f109594a463ad87590eae1d5456192910b4e244c34052918eae1d543ad8ba10eb22e7c32d8cc2a51b45843aa875b125a22cc941800725124a343ab87550eb62e843ac8b9f1586196c496858f0b160ccc197817f0822330c34189130d02167c1a9839492271d6c3aa858b0afa0cbc19086410c8a09cc2568912a51f02b45c5528d8eb61d542be8335065e0ca4190824b2517080c03381dd0242029450252898eb61d542be8335065e0c840308063024209ac5029287814a0772942c32f065209340318254a5071d543ad9161125a1d5c5d08759173e162c2c28333065e0ca40058009001a05fc208922f0ba2167c940c48f04aa20ae5bd882b158549fe2d085cea4e71d6c3aa86208a5b14b42ba5271825a02dc02a879310da1df2489c913171502363ab87550eb62e843ac8b9f0cb2196c5bd808d158549be2c58335065e002405f526d8a2a1b8438a51f3a3e603e2934c58f0b0a1e94595801707ad1e5e4138796a4cb16cc5ea525d80c2001a595c2d501f528d6032844a925f1d6c3aa892f0b5e28d2497c75b0eaa24bc595520386660cbc901477f8aea0144411876b8ed61dfa3d6c8910f5949462c5857d00ca12aa8f3c01106d1333e3e2885f90ee217a5f3c7590eae1d5432086af0d621a04248825704362f96218916903f52d6e12e81dc8f8f162c2be84ad0f8d27be197832104d524761998329006e06b23e3c91d19891afe3e386be923b1d6c3ac875513dd1fae664825d19dd1f1e19c891c8d7f1afc5e647638b16163c1c8927e8d7f2d6c2cf875b0eb217442e78375067605ac3f58763179508c63ad87570eaa08c435f8ba08ec7167c3ac87570ec61a048c1867e8ec7167c904807f0c82190c322876304920ec46678333065206b411887c68ec7191432186410b3e48240b587590eae1a0c228807f0eb61d5c3aa83bf07621d8c6678be5001e2f9a667c00917cf16142be832f0642001c030851504de0ea40ee825d1a351fae904807f0eb21d5c2c2857d19920efc1d891e70fd62f9c667847918fe002c12480070d020ea403086430a2948263ac87570c8e090434047eb80fe1d6c3ab875523ce11443b1c3490fd61d8c3da813f0bea17dc5d051e78eb21d5c2c2857d0d0619fc12086430c8a0efc1d88be7199e00241d49197800e018428a516186660c84194832f23c1456602f88e496b72d6c03f4a358b6a28d28a1c5a702b92d6e2c7858b072a0cec3ac87570afa0ccc1978b57031209242d386830d020dc423c926496af163c2c583950eb21d5c3aa84110be22d145d14a2199de0ec468d492f8b622882491c92f0d22248a5a8c7570eaa1d645d1875b1742163c2c58b4b872a2d165988a298b5e2f524f7c9ef0be22e7c3488b8a93df1d643ab875517461a445c849938eb21d5c34080930cfd22ae2ba86c523ea20823e3c7570eaa1d6c5d08333065206b435fc5f514f108c63ad8755046110463ad87590bae1d545cf8a35165616d45ea42318be217dc539407f8eaa22ac3e38007046201bc03f84110cae2bcc00b8a290b5a1d643aa8b5b0eae2d743a5858b0afa0cd4190806100ca04844f78129155a264c29882d501f61e943b388690d8a1afc25b868b095a2d2a556c7590eae0214041868294bf1d6c3ac858f0b16) (q (ReplayFast.packedGroup 6 0x1d6c5d0808d162a03a437380670115023626c8081057602321ddc1d10eb61d54459858f0b0a0ea41eb8a8b000d023604080c101da07443ad8755116615f419a833306520c848e583bb011a0184072812500860644233c007001e06b2046c75b0eaa162c19a832f0176023449643bb8eb61d54459858b066a0cbc194806f017624b4038807315862dec125824f0b4e19bc2ce408b810203041cb87570eaa1d6c5d082d50a6204ac3ac8b9f0e960cbc19484f110321dc43d1888101ee1c5403786570cb6093c5614081872e1d6c3ab87550afa0cd41978321024228140408b97018a022c49680a503ba02340388ac3077631ec38086fd0402484a1ddc7570eaa1d6c5d0832906421b843738b1504020b0a046c7550eb21d6c5cf828309861d5c5d082d50a6204ac45380f681171d543ad83210afa0cd40908a050a9e03143ab8ba105aa14c409581d10b1e162c2c2832f065202ec037808d01ee31d43d186bf0ee2206427886e10dce2c541eb82c30b4a4822040c7570eaa1d6c5d082d50a6204ac0e8858f0b16161419a832f0102022c49680bb00de023407b8c750f561afc3b6888b12260f5a045c0810eaa1d6c190857d066a0484502875717421d645cf858b0b0a029c0528b8b03ba022c1dd8b7b086e145425686ab0dfd0eee14184c305aa14c409587590eae1d2c197832108a219640398c7501ee30bc34182410f4a0eec137408b8eaa1d6c190857d066a048450280a5014e1d645cf84c3010213643ab8ba105aa14c4095829908d22dec32c807318ea03dc617868304821e9c62c876922d6205c23340818eaa1d6c45980810116001a234c7550eb60c842be8335024228143ab8ba111661d645cf874b0b1616142618283014e02945c581dd086e12b428a868b0d561b842ce835f0cae196c2428ac30b52080446e435f85aa14c438a92610d8102063aa875b064215f419a8121140a030c58a81190eae2e8416a85310eb22e7c3a5858b0652205416186e10a1201b4037835f16f6021c0408ac3125a196c13e84c3014e1c545c58883095a0eee3b3868b10d21b021afc7570eaa1d6c5d082d50a6204ac0e88759173e1d2c2c783350666196425d87151106221c44587670ed21db440f88170f5615d42348b2b07762bcc1d18b6708124562045c7550eb60c842be8335024228140618b15174a022c5bd822f8fe21d543ac875b173e12ec0958333065e0ca4190806f23c208bc496876705061e4405b408b8eaa1d6c190857d066a048450281d10b1e162c2c2835f0116004449680a7171610dc24283d70d7d0d7e3aa875b064215f419a8121140a1d643ab858b0b0a0cbc19480bb125a029c5c584370a2a121c25684890c920af41af824b0d012e963ad87550b16161419a832f001e004c05d892d014e2e2c3f88b7b086e121a545c75b0eaa00441ad8b7b0fe31fc45e248158eb61d542c58335065e082403181dd01762052489c2d50a621d2c2c2857d0cae169494c926c902b029449643678b520d9a118c23100fd08be3aa875b0b1e0ccc19a81d100be239440a87a50eae2e84298812b0eb22e7c2c2865909761fc4595846900360d0411747f18eb61d542c58335065e01bc03980bf125908be1eb8af283a31d5c3aa875b17421d645cf81d11586196c923923d140a458449682830986005c459874b065e0c8405380a5171607743f8826f0d161aac36088690ece1e943e689ab045e03f4003806910564a3c2d286808f9b04b42988071165508be3aa87590eb62e7c8b0892d0506130c3a5875717420744561865b247a281405281dd065e0c843f8826f0d161b04434876711061f3416792471166161419a8329022201bc1178007155a021463a8b7b0a521c5437082a112251fc63ad875522c224b491e8a05014e2e2c92387f11166162c2be852d101e12b2539c0c5248507460e892470eaa1d6c91e8a0522c224b4459800704064a1a4c9d245189514b63ac875504ce193435844119166001a0e8c7f10eb61d64197832903a210443b08ba5049910460e89247065e0ca44c98411049a16a40d2815a88231fc43ad875503a2163c208858b0726059c4c9923d140a1d645cf9161125a0a0c261812d0eae2e843a5832f0642195c2d2826f0d16190435786c10cfe0dac435834d16ce1da403f8555080a208429647bb909e1eea4c9c1d10822163c2c5839483a31d543ad832f132647745398a8b247a28148b0892d0eae2e843ac8b9f23022dec32c81d0a3031d543ad9247116646024c9ca8b00de1d543ad923d140a1d645cf9161125a0a0c261812d0eae2e843a58333065e0c8432b82490d7e4a6c05281dd04de1a2c32086c110d21d9c0c4859f132626ac2989268a5371d543ad923d140a458449687590eae0cbc19085a511ba19fc320826f250d2a2e19783290496093c0a28657151507460e89286a4031d643aa9200a5331d643ab8475252f191433f41d18eae1d543ad8ba105a648f450287f10eb22e7c8b0892d0506130c096874b065e0c840e84a8b8eae1d543ad8ba114e60b4c91e8a050fe21d645cf9161125a0a0c261812d0e960cbc190929703a3058454582f703a20c5c3ec876910d61b04345826ea52f1d543ad923d140a4584943892ca50321b43c952478eaa1d6c8b0892d06660cbc194800b0012003492392970312167c418824b0eaa1d643ad8b9f22c2) (ReplayFast.packedGroup 6 0x1a2c32086c10cfe1abc434834d06d622145ae8b6b0ffe10341e0c52107811e963aa87570eb22e8c040858f0b161e945a547f1828a092a3d5c3350b160cbc3d547a58eaa1d5c3d28b3101021d5c3aa875914522e8a3d2c7550eae1e9456389ad01ea1d645d18081066a163c2c5832f017e0e4c498808b001a1fc401e920315f628ea3f8c8e50d7e03d43ac87570eaa16142be834d07922dfc33f80730c8630fc6288c3d0a22139c5cd47a58eae1d544d680f5066a162c19787a50f5702fc49847a58d7e1d643ab821b0d02190432380f5106223943418755174602040388c430b5e2cc41a6882b16b91afe07a87570eaa22dc3ac83350b160cbc19085970b3e1afc3f887ab0f4a001c035843901761abc49886bd84de1af23d2c59f0fe21eac3d247f18b4a1fc449147ab8eae1d543ac8ba3010248bc5a247a58d7e0ca407a832f0b4e1d5c3ac8683049601ac3aa8763916e001a35fc59f0b4a03d43ab87550eb22e8c040858f0b1616142438b7f01f616bc1ca8b3081f7310c674845d1a4503d607d80f517991af646e8af481f703ec35f858f0b0a1af424183d68d7b03ec04587590fe21d5c33f92090afa191432087570eaa22dc19a83210462282435e800700c2048235ec0110ec62d4207dc6bf0eae1d5445b83350afa0c8400480fb07921af4003806500c60484504823116a21db632087678b3e167235ec7550eae22dc94640fb8eaa1d5c35f8033135a002445b8767251a1af407d47678eb21d5c2c7858504920f3c24186828d7b1d5c3aa88b7000e167c90487570eaa1d6419a85850afa0c84032851302422e6c50480c5046231a44538c5881f702043ab87550eb22e8c45b83350b0a15f4199832f0642001c032851302422e6c50480c501f631b2234c5a7235903ee2d88189147503d619d865701164a34004806f002e1d5c3aa874b0b0a15f419a83290642001c556806500c6048407a8a7912be0b54095853101f61eac3b6888b0e2a1b84161851508d103d6190857d066a048404087570eaa17cc4d68a090462190407a42318eae1d542c5857d065e0c84256826f172202c40ee40f58eae1d54190857d066a048404085f314121d645d186bf00de022c00b85850d621abc12b89ef09221af407a8c69018a2e6c1188c128d7b1d5c3aa83210afa0cd409080810be628242c28c59018a2e6c60482318a260e8c0e8c1bf009903d634582d10256195c3a581d101ea1e943b3911310d220542d6859f0d7a12ec5f341d1818a030c8b5408b8676022c0e886bf00c2461448941d183a208c419d88b303ba0cbc190808b122624b41378641102d24b62d287590eae191c033867f06b6001a459c1d111662394491c2311227163c2c283d691cb169494c48b384ae480419a832f0b1602ec0e880810afa12b445988dd0be61d540568a6891bb1d5c3aa80ad172122ce04087570eaa240c2f98930914f19045f384510cfd1f1e03091a283a3022c19d833306520744233c06108cd1d7641387aa83a31fc4045833b0eb61d642c7858b0b0a15f419a832f03a244d43ae89ef03ba4804441800700d21f1c05d8cc5095a2bcc1eb88a7028a23742e880ad116523763ac8755124522ce04087590eaa2e3c57d8a2c914f0cec3ac87570d060d341b8488382a2004c41847c780d21f1a3aec08b03a244d43f8833b0ec21d7403f8883000e01a441588878c821672441c013028e2d5a415c0810eae1d542c5857d066a0cbc19084ad017609bc2f881dd172202b4498475da26a1fc419d87590eae163c2c585850afa0cbc19083d72532167432084ad04de0dc40b3834d028a1a0a045c33b06520c84045882b0586191c3ae8817046120ae19d8643102e190c19d875d0461205e2c7858507ae1da62d2859c81171614194833502261d5c3aa87e30ed24a2c2088c7b011626b44d386e71301104620889a7130203244a7408b86761f8c3b4808b032a064c04087550b1e161419a833306520c841e981ad2396153c1f69225039e1d8440a8411882227940628b10902b31c43148c6c811716141948335022602043ab875500fe0ea440b85f1102a022a40bc0810eae1d542f889ac902b2e6c0638b168fe30ccc19485a703591f8e3ab87550c861bfa3b4c5850afa1454322876903251e4619d859c8ee32fcc63680ef18851da619d875da36e07422a7c33b07de0eaa278c34d07ad11a63ab875514f226dc5368a73149d104606380c313fd08be314808083a30ccc19481ac810308bc3aa875b0b1e0cd40e88585065202044d58115082200441eb44118eaa1d6c0e88081135648cc208422f846216140e88329066a1d543ad80811356045491988b30666119a040c1d10eaa1d6c2c783350666017c472808100fe006c5dd40818b0a02040e8858f07a5022e63283b717c50206040875b0eaa022c5cb850b0a1e22cc2c5858506660cbc194832123c224b41178b7b08d2286c03091a91056121c50285a5014a029c0ee8b8b04de1aac2ce44698eb61d541178b7b0eaa1d6c459800708a21d543ad83330b1e0cd40e8805f11ca02040458b970a162eec5e9801b08662bcc4048a8b07771d745e587e3069502363ac87570b1e162c2c28355072a121c24280950b3e1a02045c75b0eaa022c2a48b8b0b1615f42a58b6706420cd42a78a05024a0fbc255808109b201a41dd408b89b2020407687570eaa)))) (q (q (ReplayFast.packedGroup 6 0x1d6c3ac8a0f142216bc50649ab8eb21d544978a3893271c9c30a49319a62335c3938b5a908b21dc42249239a8a34b44728cee92272e0c3728b84906b20d42ca48e98d261bc246ecb9d146616d459448b78eae077456486e3159522ce37586e7011922161d88c5a90d70edc5fa460b876e2fea304c60b0c120202415c4ed0fe7178c89447ab80fe1d6c3ab8b350c0a29542f98b388f4b04ac039827f016d1e6605b837d0fe61e62335c66b0cf216723c9c09105ca04523b1c55d0e911afe30785b10d2d1af617487208c6b108429a8592887b1d4c31a440d826a04921c8c757052219d436d411582660452050c64d00d6113a04dc0a10002026a0eac4c70ac2106c2c940bf801e486a05ec645067e019423c844c811b1d543ab8335065e162c05e8931081a21b43c9858f06660e4402f88e9017e2d443ac8ba309860a0c097875b011a17442d186bf016d02363aa8757066a0e4405f832f0b1602f44988b5117821d645d1874b09860a0c2d6840d10da21ac361868b0d8a22dc2be8321087a1d840468273000e2bd491988dd135a12b403281d4887b163c199833500be15f41978329064205fc0df8169008a09bc09082bb06ab06b40c6408d811a1d5c3aa87591746052c8ae8354881b1d543ab858f06660cd41c8805f11d2020420a81df025e1df40294391817e1d5c3aa88b7072210340038065116510363ab8755072222dc20689ad03aa001a206c08d065e0ca43aa87570b1602fc2c2848f16fe1d645d1840d0cba2b1c1278335072222dc920440d811a2f621c8c0bf001600241c842318c921bfa0eac0bf011a1d5c3aa858b0b0a123c5bf843d00e61eaa05fc1d5011a1d5c3aa83350b1616141978329001a004c008811504aa02fc4d68ac7126201c45e241d58eae1d5445b8007081a26042d087570eaa1d6c3ac83350afa0cbc194832103aa018c032806124a204845048231110a1ad42e8864923ee0b0c0ca41d583aa10f604687570eaa1d645d183350b160cbc1948c4b017e24c421e8b7f0cba2b1c127820325062bd40528a0883ab1d5c3aa83350b160cbc03781d5017e24c421e8b7f00e61e944d6443d811a162c2c28489087a01ac21c88850d79075620685a103a910363ab87550eb22e8c040858f0b1610343b1840d19f91d8e2d78393166110363ab8755116e244c0038913105602043ab87550eb22e8c3b18b310b5e023445b858b0b0a01ac031840d09120d9a489c013132520ae04087570eaa1d645d18763166216bc04688b70b16161449180130b520d9c003882b0f8e2742415c0810eae1d543ac8ba3166216bc5e088b7065e0ca4190882b058632dc0df859d242605a2415cbc1196e1e060df81948ec71d5c3aa8759174622dc040899300262f542d88a3b0ec6001c04687570eaa22dc19a858b0b0a0cbc19489130f8e01a405d882b049e12243c0893092270cbc199818717821d5c3aa83350b1615f41908121017a2824498891306d607423b1c7550eae1d645d1808117aa16c451d808d066a162c2c283290ec601ac033806314961224415811112622dfc03989ac8ec71d543ab899300261d8a4c9c7570eaa1d645d188b701020ccc1978189147616c42068923002246ca4c0c75b0eb224b61c2927e872302343ab8755066a162c2c2832f0652095405f8391091e2b1c4988c4b00ea2dfa491c08d1a66324c3ab8755065e0ca41268cd7044e2b1a206c08d1a66324c3ab8755065e0ca420649138eae1d540538b9091672f2c0468bd90eae1d542c5858517a6121422d8b7e90d30a040b8482b811a312c3ab87550eb22e8c2c5858506660cbc1948993030e14b41278ac70cba2dfc24488278c9644723c1c3c9006d0156261841503be04bc2d7805506fe1e0c3f9c7e10fe51ffe19a857d064204923d2c08d0eae1d5445b83350b161614197832900de02fc0888931000e01a40339215049e1e065bf8075158d1afe04687570eaa0cd42c2832f065201bc08a8255135a01c4563440d988609541168ac6872302343ab87550eb22e8c2c58585065e0ca412a848f06ab2b1c32e8b7e858f209c3c041d58eb21e92046c7ff0eae1d5445b858f0b1620ac046839101eb0d441aa927c811b20ac3ff87570eaa1d645d18657066a0cbc07a858b017e24c4141840d0b5a1d2c26186c510d621b43ec8821025a1afc04083330652022c1c29257001620c4125817f0c8e19fc046886911ba2bd41008161162e2a3c0ea82ed062e0b2416389ad005a29e2434c0810eae1d543a5836b086e2dac5cd84070a9615d42928521135a00bc5ae482b8ffe1d5c3aa875901ea162c20686bf116e1614434838524ae20ac45986470cfe121c21c800691671afc07a8831081a1d5c3aa88b70b1615f419783290642092c0bb826b24024934256482b8eaa1d5c19a832f01ea162c05f89310d7e22dc3ac8b1d105521a63ff87570eaa1d6419a832f01ea162c05f89310d7e22dc2c7857d0722239425588690c8e1a0446e8af50406001a442c7590eaa1aba434c58b0afa12ac3ac875510571af440bc6410d5d1af63ab8755065e0c8435e47ff8eb2103435f87a58eb6173a206c7570eaa1d645d18081168a1d5c3aa875917460cd419780f50b1602fc49884c305060ca42c287a5022a005c08886bf0cae22dc040874b0b1e0e541c9922f06822394003928901ae019c5048b9b0462) (q (ReplayFast.packedGroup 6 0x22461d883469107086c0a1487789d210d243ac69b086a1c9426c870490db120c2d28b7a90c314d48cb479989821e6242cc2f124090d7e3a7835e90ab1d3c92d484f867249d23d2c4bd0f4921265048080907b169c441483982562caa40dc28d23b51f4e3ac91e28d8b1d4436246c38ea21b0a07cc12b01f103de09580f68e731d3439c473b8e9a1cea39ac74d0e691cde3a68736809f04bc02746c18ea21b02028c12f00a102de09680b68e2b1d3c38a47cb8fa61f2a3d0c7d30f411e2e3e9878a8ef31f4c3bc44179036105a3c4c81b0f111dde40d87769003213c40047ef90da1fba40cc891103120de42488588f3b21243ce478790921e1a419c86110791dd64308774905321dc41c482390ea2152410c875106d165641985948aeb20a42ba481f904615d240ec8210ae9201e40f85748fbb20742ba4417900e105a18bc7dd062d1f6e3ed831697170ce4893411d82520472029c12f00a510362b2840c8f2700b43c947638eaa1d8a5c2c75923d51af63ab86bc8f0700343c140a1867e02821b3c01306cd03d619c80f488d3003c2344b83825e49aa5bdc33923cd2d6e19c927c946b0cfc51a4b1d8672483a584c00b23712bd619c91e894bf1d5c8eb4a05851a4772474c00f23a9017e09b805e80bb04dc02e4111826604421b2c33906c9043e099810e821b04cc08641138266044a1d3c33d074d04960988124824304c4090463d8eb618f231dc75b0c7518e63ad86388c6f1d6c31b436386720d8a1b4c33906d1112e19f844a88930cfc2244447867e111a1b0c33906c10dc619d837086df0cec1b7444d867e1132227c33f089d02e609a80b8817704d405d43a5867a0e921d4c33d07511c8e3ab87228dbf1d6436f47498eaa1d2236ec7590db91b6e3ac86da8db31d6436c46d78eb21b5a091c13102451d1e3aa87468e8b1d543a247438eaa1d0a3a0c7550e811c863ab87208e3f1d5c38f471d8eae1c7243cc539243d211e17291f0905f0dd42db47d982de0c5c3ec87b990da1ee23efc3170aea47e43ef47d58faa0c5a3f0c3170fc21f7a1b9c33b07f60dca408c595227620cc417881b10c2204443c88e9086912a627383a1066b473421a42f38b2a445442342318eae1d5419a858f0afa0c8458482f314be192c254919304621bf48b282c10a1204841fe81d1181912a61798a5f0c960cfc57a8b090eb61d5c2c7857d065e0ca467f8d0f16b61db42ce8d030b4616845028c87011a32a42968ccd049a2c74113840309512d6e52f8ca90a5a333457a8761190e33dc68782f30c960cfc3ab858f0b0a0cbc194876d0b3a340c12685a1140a089c1e78ce307622aaa58ec33f0b1616141998329064206fc3c08191058606b4034850b251a123c2264b118eae350c64b8ceb1a7a311c3848465045a2ada52fc2f3067e2bd43ab875514be193c37e859d09b214242d08cf719c62a3e1d8914494bf0bcc57a8b0919fe343c6838727011a281452f88e5151d264e2ef8992940b167c54747c191221f02179c7590eaa162c2be82f316f62e2c179459ba276334a254cac10c0a2aca179cc0d0b360bcc254459b963a12a665484a9067a303419a858f06662d6a254cb091a1e33fc68387270b1615f42548cf90eaa161467b851109ce28145c242f395ea1d845888b090eb21d542c7858b0afa0ccc1948321037e1e040c882c309561abc2cb859b14be0bcc1fe81ad0792449c07083a885e706fc0e8804901b6449c1794b5d892227ba5adc1bf16a21e045ad819104122e0c0038b5d00892e0e19a857d06422e0a5c5d19319522d6c60647af8f5e04fa57acc0d19522d4412b8af5199a2c2467f87810532466257acb091952464c2968af497070aec0904b7f8542176c89d4b7b8c92445a4e8c7590eaa1ac412b89d0963b2c74588c7590eaa162c2be8b1096d717848994b678dfa1364899422f8e4e08ba5aec02300bd2d6e197832104de2d425abd27703592d460df816896970cf42ce4b45857614524e8c595106644ec40d88b313a12cc616082318eae1d541184b2f8e1234ca57accff1a0e33f46878af50e4e020258ec7590eaa162c2be832f064209ac25586b4962f197c5c64b15a3060952588c64d222d2c2688987550eb61884583c1c718092bee19a858f0666017257ac62919fd2bce35d86988757142c1d54aeb8b1e1614571c1a507ad2b3e3ab87550a121bf2431c84910c521ee424887a959b196c94a4acb9a7e097466c4ac78a1e1bf2518c75914612b0e3718d46955b16c469c4a31941a287e51885af143d2a3e3848d029517008c0d647af8b2a48d43d74a7994f2498c6344a7989d6139c6324a738b0a15f428b80690a2122de45b88b30eae077445b86e515d529b63ad875701022e543728b0a94ab177c384912b0dde46ec41749138eae1d5448988b316121b8c5834a4f90c2211a516c5df0e4e28b2378c7270de128ee2f8807e905b20b48954a3986ea05ac2eb4a2f8bc613b41d049138eae1d544898b02945b1bc43afc75f10f128a614c913a942313ac4f74a0f8bb220d2506c75b0eb22c945c985b5145d28165028d0694131d6c3ac8b870d1e2b8a502c49b19f127fe243867e9357331412e8ca691bb1d6c3ac875711b924be3ac8755010224bc4d585b3165d24c64988d3493df45d421a49ad8eb61d644d691a1159a16c456749e5903627464088434935b) (ReplayFast.packedGroup 6 0x444c6614beb8bc616b43148beb25174a2c2ff4beb875a0ec41db8beb27671efc1b24beb8eae1d6453a8ceb17d60ccc19781a527654ed64118ad0a767444c0c047bf86660cbc3df535186724d429d8c64909594ebe1ba87590eae23742d985af146d4eb61168140a757050c91582271886018c66b53a98f5e322a9d3d17308654e969a48b2119d94d1e1188c39867649e2590d34719ce117c61c4a1d8eb61d645908a1d0b622c7a598c231104e16142be85111662144a9d1c5850afa10dc28853a19a8a32846668cdea73f48dc1a2539d8dfe1bf415f8512a7371aec68c5399800208c419d858506520c8491182c300c604424c9c2f313254e5e2c5857d00d612b29cac65f06892b3e3278acea727493c3015353a2ae165489c924f0696116c647935319a54e4622d8ae0a71f494c1a3538da44e10fc8e5538b87de307a9c4c75b0eaa0fb430f538782d64e160cb813ea7070dd491c538184de059a5facbf50e4e2fe29bfc3ad068d4df61d6923897372e6c301537b88b647729bcd16b19914dde2c58585086e12129bac16b02ca32ba9b7d17b249e4dba9b9d2c506914dc622d842ea6df116c1a4936da58a10ba9b5c06b089d4da61d98a12a6cf497c403536588a24d8e91b8348a6c34d5c34d535f875a11445e9535da58a16f29adc4e708694d6627389ee8d2f1a5c9abc86322ad4d568a581faa6a7089c0fc535186660cbc1b38188a69f0b040ca534da2f6180a9a5cd2308b634ca9a4d3471a561174625534788b6119461f534586e24d0e3559334a683326c66e8d0318954cfe69687271a5d4cf615d8194a6770cbc194824b10614ce6628872718994cde69c87271a69180e3018594a66b162c2be832f064209bc32984aca66746ac41485bca6631b8c899532f8dfa350a996c16b02ca32ea3f1cd330fc634e252cc75b168e1d5c5a485f314b14cae30e8748862b0a2c36e412f825e207c40e876b2502014c18a80b6821f043c08982e101394c860ca83a700864c82994c01306c94c9e12f932582f6059a991c1e70c754c861858122a63f1334262836ca63b18a494585fca6371a3c2dc53198c9e1434034844ca62f1c9430653158d7616e2989c3750ba54c460f2805ea61f080c0ab530d8ac612b2985c17725be059c0ae828526130c1413753078fee0e72982c37506e14c0e0318f3ea6031c5492f87d6a5ff126c21852a787624a9a97ec45109b2113297dc25702cd4be60bb8166a5ef16a40cb815f04360eb42fb8bd508a2199a8f4c19723d14bd612e81fea45b0cfc91652f382420132957c2df03c20cda634c4910d292fc638286ff0a6e4aba5f7cbf117de0cda633cc6918ce0cda978c3b119c54bbe35d85bca5db116c33352eb8d76198a211c42324214ba62c38591026604dc1e78036a5cf116c7a24e3d876e0ec471e51d78ca208e48eb52e583da18ea971c4e922594b8620e836ea5bf05dc0b251eda3da1cea96ec7f7073d4b6e11f8214a5b313a488c85950fee45ec89352d7977621da96ac491244d4b4e7ce80611e754b460be824522854b3e3fa92cda23e2e92965cf4300c23e927d3cf4500c23e9a964c00b000d4b1e21892c586ea4b0e2488370a5830eb41b452bf873a17d430852bd80d6086295dc45117494ae6927834aa53b193c226844b093a4a7295bc3e724654ad638186ff06121d8a959c7050dfa0b7439152b182c2175a957c2e30e454ab614586daa5570f9c954c38706dd09d6035821684e309d418d8270a54f0e7c26c844d08a20d2a952c25d22754a8e1d8926ca5430194239844c97470dd45d1529fa4ee113294ec4f50a02164a94dc00d06c94a66381872306321d22947c5fb251720ec56852878d1612b293fc5a506c949f623a844b24ef00041b452758c9e113a936c595222b493c90983d9222949ae88f8346a4d3108c31d5263883a18ea930d1cd0865496e2c484aca4af1c1c2fd52518c5216ea923c1bb248b05e40b2524388be10c23b3c6430ecd4476274911ca4830974902523d86d2114421952358ef21fb2643d22706e20f641ba8c86a4670e041b75225870a0dba432cb9b10c9487e3289208a4370e141b852138762284a448d2371121483e26486daa4130ce42d0859ca40b089c0fd520381fe00528fcc7250dfd47de26c839ea3e30ec41ce83d906de0dd444851eb872a15ec25651e982d6056a8f3c25702d6059a8f1c6bb0cc947765cd8594a3b71c1c2ff51d78556085a8eac28704dd46e61d891b789d244a28d6c3d914252e5e2d48b96a353109402e51a1848e057a8ccc17504dd465e0dd918982e605928c0d11f068945961e68368a2b30c1c092515388a2451610d8684a26b107489a4ba397460dba89ac1f1242144ae1d8845d0695449e43b83a1177712445dd512189d20dbc1b883d9092244761d091cd10ed445e0e68164a22b0dbc1ba83469a1f0fec1b74d0785ce1c8a681c22519512f9622f822917c933fe1ba8cf987b20dba38bc6430e2e1c0a671c45d171d33361138ca9a2a607ea643d121073931c63f388330bfd316e0b581af02c9316619c86430ed130be35d8c0da356217c34c4be786762caa5f1c82511312f562d4836897a716a4009836897770f649134ba587620d2a5d1c3d907392e8632882bf173f019c10b4b9ba2f610c25cbc01302bd2e468e6839e971f46242184b2b8c8646da504c7cb0ff9))) (q (ReplayFast.packedGroup 6 0x1d540468a4712be29dc533827d00ee215250ac333065228542d48a0b035a064a50ac23106de163c2c58a150b460e5250ad2270b320ccc19491cb03260e9c2208b5694170f241d34a0387ae0ea24d6c5dd1425267e69f88271a4d22c69278348910b1d6c3ab8b190be62c6a044c0890461047632887570eaa16142be939c81130dd4044811d110a347c2ee8bea910b347c1d687292536182a08ec8850f221924328811d06ea0cbc190911304da26ac458492599ba4dbc66448b5834a002c0ad48b18b5a1d6c3ac87570b1e1614199832f15e22bb44d685f30be206045248ad7034a0f4a442c33b06ea1fc4442859d0c86192469e8d3f2356217c65d858f0afa0dc41b7849108022bcc457c25716a1221644287f10a4204741ba8cf9115b1d6c3ac86290b0a15f488c91ab149e20a490585b9035e05ac9a781650a26315465784e9172522163f8811d06ea345c3148cf9223246ac5278829241616e40d7816b102f059465547f18bba176468b45218676467a21dc25d1819047621d87f104620cec08e84d90b5e020429080890fe2331a290c7570eaa167438091930c86192414c852119891fc6118837506de0dc419d87ad02d24d0c2ce47ad8b1e15f488981bf080119be11393548a431aec347913b19b910be9468486823b16bc04483750b5a10ec21788dd22ae2b442ca917310761fec2fc83ad27661ca408e83a107b20dbc5e6411d8b5a0dd446e83ad27661d6c3ab8b9519ee33941a18b7906e2124421b811d1a2510be21d85b50b5e0dd42d6842f075a17dc29080890e5208c419d866e8e53347c1d88cf08cdf1ca41d8859d0c8619243378cec8e53167432186491a3219be35d8a20887717742ec8d17222632aa217d1290112347c2d783750b1e161421d83cf0fe211442178d1911ca455c9d38d12885f11443ac87550cae1aec32d8d1b0c921ac435784910cde344c8ba842e8cdf1d6c3ab8755065e0ca421b84770e022af4100824e8877022468f85b50b5e0dd42d6875b0eb21d5c5a68a2322ae4ecc8b98cf719ca0dc4248811d1a26193c41384370cfe4e6c68d411d8eb21d5c217937108a2469468c408986ea1d6c3ac87570b1e16142be86e10cde02042ed811d0dc61c2404487290f5a0f3c5a68511087644a494b8d1888771d6c2c78585079e2b4488f857d169a144404087590eaa114421d93a30d5e2d1c346834b19dd1eb63f888850f5a455c8b984510682239440b8491085e44a4689481781021d6c3ac875517021a3440b84331245221637085850afa144447287ac8fe3163c2c2920706c200341e947ada2523462394c75b0eb2163c2c28b9316a629cc13cc3d301b32e2c1e74089823a1c2433780810dc61b841ba875b0eb20eb42fb8089172629bc06c8a1906c903662c2857d0a221d643ad88af0b3a1d6c3ac843b0c8a09e45bb4089823a17dc1d687090cde020437186e106ea16b43ad85850afa0ca419085b50a4202240608517115a29b453582c3031649cc2ce864d0c8e28843938d3c811316b41ba866f075a04742fb85b50a421c242ed80810eb21d5c04485530e5228843d683b101b222d468c47ad81024cc467240d98b5a0dd433783ad023a17dc2da8521010202243948a210f5a1c242ed87590eae162c2c283b119ee346492a833b104e1904645867f0f8e121a044c5ad06ea19bc1d6811d0bee16d429087ad0fe212fc205870d0e96201c04491c301b11fc65d583b117591eb64428c648a431d6c1b28a192766282a06cc5850dc215f41ba866f01020474371870d0e1e16d406c85110e121d643ab8521076233dc68c86450cfe4e8c1b845218b0a15f428880810eb61d643ab875519ca33b41db86450cfe03e49d186af133e1a3451040d9875a16b43ad8a3113424ecc07c83bf076e3392044c11d0e1a12fc3a5840b104a16d42fb83ad0e1219bc04086e30dc20dd42d6875b0b1616142be808901b2144451893b314421a342568b8081b316d408e85f7075a19bc04086e306ea16b43ad8585067e01a429080d9146229ac9d98a210d1e1a345748b81266a11343c980068a4316d41d6811d0e1219bc04086e30dca1b841ba85ad0eb61d643ab8a1514da4ecc510868d160a10fc9d1867f160209e61a18cec811321c437085850afa1a2c360828304f209f404492930a2102263ad832f065228c45368a6b124a2ba455e808904021fc208ec5db0cde0204370875b0eb21d5c3a585850afa2e7425f88b10a222e54459854d14f22b4458980c1107617e42fd840b0a420b444d480d1023a280a168c12b05a2007c8f9411d8e9604a417d87dd0f5a0472458c7570eb21d6c3378b9d11620dd446e85db0b5a4a4c2ce864515a220ec2fc83ad2766288435d8d19076233b2634c6e10eb61d5c194832100d201ac53982c317332e544598b12916b086c32086808cdf2f3c1ba85af0cde18a438485f10462178c45a8b991a7e46ac2ca885f0ff60dbc2f183d907361b8c6348370a35b08c45f5d1ad06dd2e668d6919c916b08c419d88b5222616743208cc2916b08c419d88871a791a5639386948cdf2f3c2f185af0dc20dd42d687590eae163c2c2857d06660cbc45a93af17d6065c31485f516b20f3c9a887bf08a24edc2888b9909ce455c69388370cc234ac889859d030219bc0af53b788a2163c2c287570eb22d641e785e311ca2b4441186611a7a) (q (ReplayFast.packedGroup 6 0x169469e859925d608b41138c472366336242ac8831a62074468b85dd0b6644643fb85a51a7a1aec3ac875710aa0d3c4e88d430e124ebc59649d183a2345c2ee85970eae1d548fb86fc90ab220c69885b30b4a34f435d85970eb61d643ab875516b228945a9870910aa4cb22d9c8831a62074468b85dd0eb61d643ab858f0b0a33ac1e783b113a2169c69e86bb16b228945a98ad10be616cc88f8a5b068a054c32f8aa893a3074468b8ceb0762163c2c283cf110634c42ee875b0eb21d5c64b85ab15a2453c88f8ba5068e11449d78683043649540a085f30b6a2d4a442c88514a1220e2d08ceb0eb61d642eb837503a2345c1d88347249e17742ca48558be6350c52d818b0dfd0746118938903a22f5a217c5b3027d074642a85d903a210bc0cb888313a21c242fb8aed1a5616945638ce693a3220c217819703a21b842ec88550b2e1d643aa808d267e1ac412b89d11a562ba431485f51a4616842d18ce70462064c4f2829926a52ba60e88ae9085e065c2ec85f9075a1d7c58049d18eb21d542cb81d10dc22154441808d267e1ac43578ae9085e065c2ec86570b4a167c2d38aed0c5217e41d68191074e444488788dc910710bc0cb81d10bb2220c31489d1223220cc8dd85f9160b0eb4580c19307520a6426c86ee93a30744441862901021c9c21781970bb21c242fb89d11a8a16946778ac7a2322b441188a4f223e0d1c0c88375035e0dbc50ac3d92415274631480810dc617644f7488383a210bc2cc85970eb21d5444185a10b3e168c4e885f30e1217dc0408ced19361c9c37186e5033a35145fb86af0d62124412b8ce322d6312c66e8009236527460e8808d0e4e1614441859f0b1621542d08485085e17643ad875713a23514677845b16f22b442fa8a1493a308c42ec81d10b2e1d543ac86af09222744441859f160233742968ac69603165c2ec81d10eaa1d64357849113a216844f2937b199127962cb87550eb21abc217819703a21b8442a85850afa14b44f28193168a472a4f2c5a30eb61d64199832f06d605fc2eb4883885e065c0e885d90326220c04687271a6a24962cb87550eb21abc248829913a2446466b91bb05761bbc2758c6c910717642cb87590eaa17cc04087270dc6279469a442f83a2249451c888303a2215449280810c5202343848aed147201fc2cb87550eb210bc35784910bb216642c785850b42167c67683d719c6312c00489d123663372576cd230b3e34aa492c85503a2249457485d915da348c31485fd0bf60eb43848d2b0b4e323c1d383d922322b44527914f0c2204fc0d7937495db21540e8892515d21b842ec858b0b0a15f4199832f06520c842d0859f0b4612146738d2b191e1c242ff8ad1075a0efc8a783a917de48ac0a18515187e086c575c00901fa018404f4ae9906644ba563ccb70b3e330a492c42f124a07442ec89ef0dc64a2a4f7c5970eaa1d644f2cb5d0d5d24962cb87550eb210bc35784910bb20eb41d484d913dd180e4f28602885f074442a8925075a0ea4370892514724cfc39385d90eb61d5c2c585850afa136428a842f1a8a1c2456385a119de121422d8b790c064dbc1184ac78bb234d4314928e885f16643ac87570b1616142d285a719de32841df925517f2086c2178682947302042f8808c924b17643ad8759105e1c9c0468709110616842cf85a319da326c568914f223e04fc51c83469107020431485d90eb21d5c44185a50b4e33a46498ad1229e447c0a1834b043611443414883810202343148b2e905f1764568931d107634d42ff859f0e1235120e8c1d10eaa1d5c2cb86fd17bd07462ec88550b2e07444178925158e019c6a58ae919462b4415d8193229e085c0cb888295d334bc3ad87590b1616142d485a70b4633c42428d471a72116c31486bb16ed249641788550b0a15f48c98514905f074426c88550b2e1d5c3aa85850afa2ba428a86ff053208c42ec8ad1106a165441087cb22f620bc57585a115da24946694aed8b46168489d825715da10d421984911602330c0b385c506e12c068a4845b19052bb66959149191d2bae2ec859522f620d43e58ad110422bac89d81fd04ae2bb46968caf1a4634ac0b3862902d64c52576c5d90eb61d643ab843508662bb431480810d2635148bc865d17392bb66998d3522f21a4c0464aeb99be334c66b8cdd086a18a435d8491260a16da417c59f15d6337c6698cd7086a18a4248808106e21a344174aeb8bb21d643ab913b03fa095c10d868308a210cc6968caf1a46059c314816b26360202574c1d109b2176442a8ac71a5e29246a541d189b2176442a85970eb21d54357849103a227bc69741d18eb21d542cb86b10d5e124426c88550eae162c2be86ff158e0a6425591930afa0c840908257065e09ac0e88c0922d6304a0e8c3ef03a12b1e2cb87570eaa2b1a53bc067057603aa524c49b13dd21565248855159e08c441383ef1856309c3938081011a18a43848c190b3e308a535c50b075129265248230938f276c4e380ad11ed292642a93892715285688f834a90ab2b3c2cc833306520c841d58a150586472c03583a710aa2d5c2d48aea90ab08c4413806b0afa0c84090919d085616642c78585065e0ca4913800706de10dc1ae83d7001248bc012800b005e16b42cf804704aa2c445ef8a31010202342f9885494631c9c61348558eb2) (ReplayFast.packedGroup 6 0x1a241bd8b55079e1694304437b88160ec41bd47ab8b1e07443ab875b0c060f745b28759173a023411881530b6616143d585a50b3e0f3c5aa8a210d1a2e2440b910f0762237467447ab83a21d6c3ab8333065218245aa88ab0f56005c1db81ad1916067453848ab8eae1d643ad8b9d011a07442d58a210bae1a341b58b888f571d5c3ad8759173a02343d5836b141a2e223d5c5a1011a165c3ab875511ba0dc45f993371716288c37e460983a21d6c3ab858f0b0a0f4c1e7834f06b2005c2d088dd11562de2301c3dd0462054c2d981d10b2e1d6c3ac858f0b0a28ac1e78a3b0c0616ac2eb860901021eac4f78b53166a0dac5a38a0d8d1a2f6a4f7c1d10bb228843938a730e511eae3ad87590eaa162c2c286af104e0dac2428b63166a2d7c1d8865919d918261ba858f03a216141e785970eb21d5c3aa858b0be201fc30386090d5e209c1b5848515021eac59b8b330316196437f89ef1a8d18262f985f10b1e07442c283cf00fe176453786091a8e33c45638ca28c13165c3ab87550c11180e51d858f03a2161451583cf0b66167c50686290be201fc3018a6195524cda301c5b3141a18a42cf85f10b1e07442c28a2b079e01fc32b82310b2e1d643ab87550d5e209c598849115da1bf469c86e30c0528365068a3b07ba2a242d94a0d8102167c51d858f03a2161451583cf07ba08c42d985d90eb61d64506933714c229be0e885d90e4e1b8c5108a6e941b02042cf858f03a216141e7875b0afa209c2888a0d19d234e41d886e3169928362c281d10afa209c28885970eaa1d6435780810b1e0f3c2ec875b141a1b8c530ccf10e522982506c75b16c20dac5064a3b9476205e2cf85b303a234541ee85d92232293c90581af102d28ee2d981d102a6322c5158ce50bb21d6c3ac8ae894572c0451580810b4a0f7411885b3147627bc5448d4693df176439386e31a8a209c4f78d2a947716cc0a983dd0b4216945158a3b0bb21c245449119149e482c0d78165198d2a263aa87570b2e1bf426c8b6a94e71d543ab859716cd28ee0e8875b065e0ca46498d330e1234e48c98cd7049a089c65b8ab10f5a0592515c5a50b420f740e885b30bb2165c3ab87550c5217c468a8d330e1234e4304c6fd09b229ba1eec2310b660f641ee8a2b0c1228ec1a7836e8c1328ac1ee85a5160216cc30483d904622f04913836f069e0d5c1a98a89144629ca544c5970eb61d5c3aa86fd15860e645a78a89037e330c32c8b70958702043ad886b15862d32539c599000d28ae1ee85b316020f64118875b0eae0234302922706de0d3c1ab8b5507322e548fe8a2383a2165c3ab87550b0a15f42208a730a26038437f48ab8eae1d643ad8b9d1a662fcc5c5865d250a2b021eec3dd0b1e0f64118858b072a0dba1eec58f03a216141e78b010462054c2d9875b0eb216b42cf85d706ea2d1451d83db07ba0f642ec8333065e0ca419088ab11223202455c58f03a216141e785d90eb62ddc4558a2314560ec45ab4b779122165c3ab875519da1c24678922726ee1bf2455c75b11562cbc59f48ab8eb61d643a5852916ae0ec45a9886b050212ec5d988aa96bb47d440e4b5799da21ac32f85f724a92d163ad8757011a18145aa8b2f87622f2a58cc1d119ca16cc2ec9364960307445e74a3b8c0a28ea574cd190b56175c1ba92390bee2b1e41a8ad10eca447c0a1865f069129865118b530b6a48e24f2d3570d291cc689c81fa82a707442d185a70b5216cc3988d150c52054c68a8d1919ca1d6c3ac87570b1e162c2c28b9d11ba1aec1c78d1b104e344c242845b16f1054e0e885a919ca17642c7858523b2169c68c85a31a2a18a456383bf17da165c3ad87590eae1d542fb87091a3e1bf44f281d10b4634542d38d190b52165c3ad87590eaa1aec32d86591a361abc9bb8ab502a62982563c75b0eb221545a98a230cb216d49cf47318b1e07442c291d90b46169c2d485b30b2e1d6c3ac87570eaa1cc46998ce9076201fc52888831a6a1c9c69c86fd15522d545a9886b0d1a4ddc5a34aa98eaa1d5c2cb86fd09b217643028a6fa24a0e6a528c5a319f9220e2cb87550eb21abc248858f03a216148ec807f0b52168c67485a70eb6162c41384851a464d2c5cd8b3e8e63169c2d481d10eb61d643ab85850afa18a439883b119da08c45128b9d0d762884413888319ce33c428884e717292896197833306420ec42d48329076e2fa42d38ced03a21d6c3ac85f70e121ca44418a210d7627960d28a6e91071d543ab85970dfe0a6437e84d903a21d6435786b1104e124412b8ce7023a4de2398c6290102163c0e8858523b2168c2d385a90bb2165c3ad87590eaa1d2c2c5885516a6288c14085b516320e3c4418bb313ca2cfc25d85290e62351436086af10e2443c59a855307b62092398c2810e4e1cc498e82d303ae4c024f2cced13a311449cf48838eb61d645a9858b0b0a1aec4358659090a2b44413911f068a33ba435c75b0eb22d4c32c8b3e90ab1d6c3ac875716aa289c2d88b588b6716cc69f88551a861d643aa85970d5e12440e88d170bba08c49ac899e90ab1d542cb81d10eae2cc437e45b3910634c40e88d170bba165c3ad87590eae1d542d985a51a7a1aec568882110aa21ac2fb87090be2350c53785b90dfe062c996486b8b66074468b885510d6003444185dd1a6216a464b8ad11046))))) (q (q (q (ReplayFast.packedGroup 6 0x86c22887f319b201ac3298609042d1fce10d814d0452089c6238c970e1f003c0ae459b829a0224118882706761d6c3aa832f0642444c93981c70b3a187c329826d184e02343ac87570d762bc4596869306d62e3220bc23101f6209c69a859b1a661c240468727082d166e11880fb06760a060a6924c81f71fcc1408d230b362f3c27385e3046205342d9917701f60eb41d8845116f633a207dcd2304622f3c0a685b322ee0eb4228836901f5166e1188bcf245e0034004837119d2310c24892f0882f34c48898cb68503166c14084168b6744643fb915722e621ac1cd459b829a02243f985850dc215f42888bcf0b1e0ccc197800d0016213c2d983cf0312139c371888310a9105e5e785e3082e1c3c2cd4885829a1d643ab88a68e1f2f3c2f18231029a1c3c8ab911922ee45cc3fb8451086a124491383d907360eb41d8836919d51c3e5e785e30eb61d5430f83d922662f3a2cdcbcf0eb61d5446e8d26882f2f3c2738d27222632ba140c14d01121fcc5e785e304620cec3ad87570b160cbc14084e7116629e4314928d010230fc3718b131652455c15d922f2272334c91180bb135207f4038892a8503053404487f30b0a1b842be8511179e178c118833b0eb61d5c42782810c52001c0408a6d172a4cfc14c87091a56480412b82090b350a060a680890fe61614370857d0a22213c5e785e304620cec3ad87590eae1d2c314808114da2e4c5ca87270e561cb438787090e1a46ac8ab859522ee20a48b984bb000e16ec9cc8281086a26843608491025621c44399227104a1f841ec83af03b6105a3f9cbcf110a1fcc45548dda34e187a3f9c58f0b0a0f4c5e785e30fe6054c1db9177029a11445ad8b7b17ee117c5f048ab8bc60ccc19783290642458c5f748858b1e16141e98bcf0bc61d6c3ab8333065e0ca419084e71a462fbc1db807f0dc62d543148a131a4e0f648ce48838762339a435c3d922fe489a427c75b0eb20ccc197922f00162c9c59281890b62287a417c491234e489a40bc14d0fe319243c847ab94520652179c2f3241500be2c78585005e0f4a344cb0f01862692304c2bb0a2e1132301c065237d16ce199832f245e062449743dd8be62cfa1bdc5f3147d05363aa875b029a18848898b0683a347f4118417f948a17d4560415386660cbc1948321076e0ec45f4414d8b1e162c0a9814d0b8a05fc2d4839482ff05340a985c5150d05360a9816b03a20f743f8814d032e05249d4414d82a607442c7858506660cbc0a683cf23b216841bd8180829b07441ee87f11a2e054c0b5817f17da0534645819d0f5d05360e885a90b4e168c0a68ce51a3234541df862909b505fe118815303a2163c2be8333065e06441b784010f5a010401c800b02fd0f761ee85a30b4217740a9816b06660cbc194832104620dbc1ec85b3032206bc301860919022b448d59119229e21143fb92bf027d18261d891ac8c0716842ee921319d516ce1ee85a302a608c41b783d90b42167c2ee816b0b2e1d5c3aa8333065e065c0bf85b31a7a325c675813f07621ed43d887fb10660e6c2ff84d90e124cba2d9c3d903a216842cf816b0f5a16cc9098cec8b67168c2d085b3065e0ca419983210f5e32022d9c58f03a216142d083cf076201fc30186070b65180e2c781d10b0a16841e785a30b3e16643ad8757065e0ca426d8b55162a21aa2d9c3b10eb21d5c5428a8315a2196496643dd8b66169c1ee45b382a607442c7858507ba16a48ec814d0b6634c46998ce90762294403f84db110629822d9c15307ba05342c781d10b0a47640a485a917b216cc67583b109b6180c2d788848c071d643ab8b590be6296a2d9cbd902a60f740a6858f03a216148ec814f029216a42cc875b0eb21d5c2c58333065e0ca419086290462136c1d883b7144a2fa45608b9d0cba001c01e8b79010a123a26dc75b0eb21d5c5aa8b530cb62a9a1eeca8702a50dee0e8823106de1eb40c8435d89d210ca1acccd70a5a4cda0a9c1d10b2e1d6c3ac85b30bb2054c301808d06f618a41ac83ad0bea0d742eb8c931a2a0ec41db8ce917e616940068d3306c6114441a8ad10eca208c91586671886086c113847719ae348c08e8063042e34e4492933686bb0dec1ac85f50b6618a40a985d906ba0ec41db83dd192633a45f985a51a6620d43b293ab24564d1c62143dd876216845e5435d86ea0dec1ac85f50b66180c31483dd0462054c0e885d90b2e1d643ab8c8b1a2a16842cf8ce51a322c642ca8835249e1d941a481432456116c32e8c3d1a262da41b58a3486b316cc1bd862903a217643ad875906b234542d085d7270633921acc5b30c0602341bd86070c5218b41ee823102a607442cb87590eae1d543a5858f0afa0d641ae8b39150a289c5ac840106d6010c14086af169227b434684b70aa204a417d8ca10d86219c439888f0fc21ce40cd882e86bb07442c78585069e0f3a1acc60306f61d6c3ac87570bae0d6451b926516590d663ad87590bae180c2d9837b0c52054c0e885990eae163c2c284db16360f3c1ae83590b4a001c4278b23250a197454f44db8b660dec3148bb10c06023431583dd0bb21d2c25f837d0d12446455487f71a720e6c39584db103d0dee30183dd0462054c0e885970eb61d643ab87550b1e16145ce8b6514660a043d5868b0d5e0dac2eb8b2911ba12fc68a86c310de) (q (ReplayFast.packedGroup 6 0x1a43d18d2f19c20dec442824f01ed0dee6708d2f0b1615f4197832104de12b46a5825d093625c207bc58b0b0a12246a386590cb6259a043c32106660cbc19491e10a6215f41908121018203ec5e7814d0eb61d642c7858506660ca404383d306f6196438a888b0eba03dc07c807300ee0edc48c89070be623fc0d6814502a207442e888fb0f462ab21bdc57d06420484092808706f6163c2c283d3179e05342c5871307761ea4009883102a6123c551913d122d1ea62c7858507a603ec118833b179e0534003922d02ba036c3d1860b100620c44c087a89007162c2c28d470912196c55147a986660cbc3c0818687771c4c2be83210242021c1bd858f0b0a0f4c5e785dd01f60cbc19487a9077605440e8922d25061e8c697824f19c222146a587f3893647723d4c531018203ec118833b029a1d6c3ac858f0b1616145fd80f90f461d74003888b0026052c38a85d10cae0e545f9848f011228721ddc3bb179e0edc2be8321024203ec118833b0b160cbc1948007245a4a0c3d18d2f049e338444284ad1a96126c52c43bb979e0edc2ee8231029a1d6c3ac858f0b16004c0a585d1072a0dbc1ec839d07761fd23d1c7570eaa037406d87008e2715f41908121010e0dec2c7858507a614c406080fb06660cbc19481ad080e1c54445875d01f2136c1258661a326148607d8bde89b703ec0a687590eae136c340864317bd136e5e783b701f6351c64d8ba1033a4a5451e44078eb60cbc19486570cb609541ee8a410bee2a9a1eec5f10be628f21bdc58f0b0a0f4c29880ed018203ec118833b179e0ccc194806f0f8e03dc0d687a90eba1dac44587150cb2196c08d837b241a004402f8153119e136c51e801917050dee118833b2305046e2c7858507a62f3c0a6875b16f6054c1ee8a56810f14c4076857d06420484060805501f608c419d801701f21e8c3d4875d10061dac44587150cae196432d928d0afa0c84090812504621d6c2c78585065e0ca4043811b079e003401a803f06de0d341bd824f00ce2e2a1bdc37b1569046e3ad858b0b0a0cbc194803d00760034005803f091e09545578ab50aa6101c30283de810f15f4190812101f61d6c2c58585065e0ca4043811b03a20034005848f04aa077655185f11569046e2be832102421d5c3aa80dd01b603663808bde810f005c3ad858b0b0a0cbc194802b01b24a0c0348087049e12245c18ab481b3163c2c280d8810f162c2c2832f06524a0c034824f0912234202ac57d064202348b0811b024a048402a82d5010d01562c7858500fe0f4c29083cf0682003400b8081011a17cc07d823106762f3c3ab87550e961c4c01988f3000e198409684c301ba036c034841500aa2e0c4d3870103ba1dbc69784df0ae91c4e3aa895f25122e2a043c58f0b0a01fc1e9852101820f3c0068017011a020407d823101da14c407c87a90eba1dac4458b830e2a195c32c8713005600fc96a80868e271d542c5858511be48b424445218b1e161403f83d304620d7e19d928c8237163c2c2807f07a6005c040808d0be61d541af8521023623cc48182d50a6203e401587a911721dac5c1466192be00ac46241dd8a6214a44c3834d1335046e290835f0b1e161403f83d3002e020404685f30eaa046c4db894f00560b5429888cb01f22e0c3b587a88237130c141812d0b1e161403f83d3002e02040468bcf0bba1d2c05280a703ba021c015866103be10545c1877d0ed647d408d93610d81046e38987110fb6046c40f46618eaa23849a1850c810f163c2c2807f079e0f4c0068017010202342f980fb04620cec3aa858b12be29a416a853101f21d7444587150cae196432d8a67148e001c21c8087091114862c7858500fe0f3c1a083d3002e020404685f3046205343ac87570eaa00cc01489b71206233405280a700aa07745348a5326860dac1a6867f008e299c32c8c2286bf163c2c2807f079e0f4c0068017010202342f9823106761d543a5832901820d7c0888847005226dc48188cd000e04a408b828303be2e0c04182c7148e0b3c18b435f8b1e161403f83cf01f608c40a6835f11ca19843f986bb0a42351a3f9c2310b1e161403f83cf130203ec19d814d233e34e2330c231104e03ec0a685211a950d7e060808d01f61d542c2857d0a26104414c87f306be19643308bcf0b1e161403f83cf0bba08c43aa912109d20d345ba47f3979e28e42ee82310b1615f434584ad244e0f641ce87f922724bd43f987f7893644723f9c0fb0a1a34bc3288cd286bf1614060857d0a26023407d8bcf0eaa0d7c27486619a5a14343248d2e86bf269c494828309860d7a286c231029a1e4215fc7570eaa143415f87008b7b20a442f85bd23ce1a622cdc4e70b6501fe51c807e882f1f9c1ec930681f7105c07d8bcf029a1d6c3ac85cf06ea178c448441781f608c44c08bca81f708c407d8827082e0534044842b179e178c3ac87570b3619844918d45076219144e8867e8cc3166c07d8417045e1984118833b029a444c2ce8645198519862cd80fb082e05340448bcf0bc61d643ab8d3d11ca191433f8ceb08a20ec49cf46098026056a2cdc709011a08c407d8827082e2f3c2f1859b0c1218a43938c69223220cc2fc83b714422e2c5fa4609846203ec20b814d011210ac5e785e30dc216142be899f0d7646ac8ab8829106e16f4975866102d6) (ReplayFast.packedGroup 6 0x352a07bcd2f01ee34b201fc0fb0922046c1189227012a28e42a88bcf076a0edc1d7802f0eb21d5c3a5858f0afa209440f88990ed61cd439c860106220bec17c840100a200fc2f88a8d0082239a01fc75b0eb2280401f88e282372edc07b8bb4812b148411880f5012a124491383d9135a2f3a07bc7590eaa47ea07ac2310676054204ac5210b1e161404a83d3079e034401782310eb2162c2be832f0642205c08e84ad04de27dc57280a5239e248206ec14d0b1615f40a893b10b3903462be832102421e8c5c540958a4200bc118833b029a1d642c5857d065e0c848c981510b3a192413784ad15ae489c06e89aa810f116c5c7402f8cc200ba02ac55705f61f7a017c0f700aa03ec2c7858b0b0a15f41978321059e00bc04383cf012a190432184ad04de352c39482d2812b05343ac87570b16161433f8681012a121a043c231029a1d643ab858b0afa0cbc1948011002603d4125926706e100be118833b029a021c017859c810f03dc1678087102e08c2043c0fb179e1d6c3ab858f0b1616142be832f0652351c6978511010e0f3c2428cf10e52116c5a18b3f167a196c2f984e91546295c63d811b049d021e07d8231179e163c2c2898100222864006801304f234e41e9860b080e2152017c2cf01ee00040178231065e0c84137865502a6021c13c816701a2038c37d80e482a70c84197826f059e03dc0178055179e17742c78585079e0dec1d881531442220c67680090d1a2c848ee437b8b0a162c242857d095a0b4c696916713d22cec0588ad285a71a343478ad4859f2f3c2ee80fb046205343ad8759104e143432786451a96351c35d85951a72493c2e7898106ea33c43948346857f08a49aa427993021efa0e8d1ab1052494207bc0fb04620cec07b8bdf02a305348cf40f784620cec0a680f723be148207bc2310676001c5e785dd01f6162c2be832f064212b491383d901ee09bc033919318f634bc3fb8d4a81ef08c42be858b095a489c1ec8055179e177407d875701ee34bc6a5849b0d1e2b9c42485f1142503de118857d0b1612b491380dd067603dc02a814d0eae0cbc19491930b3a26ac32180d1251a0b041278193032e06949d0868d15ce2b3454840f7805e08c419d8bcf029a163c2c585850afa0cbc19083d303a214848c9859d0c86193c32484ad04de489c06e89ab01a2018405d848906d2054c48789c9014e2b52068c2310afa162c256922707b22f3c2ee80d118a903763d6816881b326344f580c315f1034e49a89b5018e26ca068ccaf0fee3312044c22908be2ada017c7570eaa15f41908121005e034406987010a41021e2c283290022003408a402f8afa0c840908231067600bc29087a3000e2864067402f810e00bc2be8321024203ec3ab858f0b16161419783cf0112074403080690f4602ec62884870e52246c0398b42811303ec5ef857d06420484044811b019f0b040c940898b160cbc05d858f0b0a0f3c017857d064204840a6875b0eb21d5c19980891236033c005805f11b603645558151029629742e8885500322fca06cc14d0eae162c2c2821b00e220c4625848f0cba2d0a067c14d0eae0ccc19783290642033c61980d9174220c45558c37044e312a06cc14d0eb21d5c2c58585065e0ca412a824b0c860afc4ff40cf8eae162c2c2832f065201c40398aab1686092c15f848681132cbc5e74087805e2f3c3ab858f0b0a021c1e78b2f1321021e017875b0eae26a42be83210242015407d8231065e0ca44c0808701ba036c941806100d21e8c4d2897f19c20dec5db8d391a5e153434588850c662164127896c810f1d6c3ab89a904620cec0038279143226442fa895c805f15f4190812100aa03ec3ad8087059e0b4c16a80cf005e074406c8279011228644aa85f112b5022607d8bcf029a022407b872901d225544b2811b02a20aec99d4089829a1d643ab858b0b0a0cbc19486430d0219fc04a8487057e092c005883d02a62552043c57d0642048402a80fb04620cec0a68087019e074413c802f01b2486432b80fb04622f3c0a680f70776260400680f51a72182c04489828777030407d875b0b1616143948cf1131e26342f9854d0a46255438a8881103213bc215811b18a2121c22e8988823708c419d83330652002423340f781f608c40a687590eae16142be8511104e23943228d4b0e5219fc34693a3131503662be8321024203ec3ab875501a2034c06c402f8afa0c8409087570eaa00bc07b80d101a61c0207bc02f0afa0c8407d80cf0242074413c832f065203dc22886592632046c9a48ced143200340098bf704aa136a08dc23106762f3c199832900121f1c0088153035a2fdc64d819d12a903de5e7875b06660ca407b811b001200440a981ad131e17cc4aa411b979e03dc19783290236095432d8ba1252909e62c7858504f1046e5e7875b065e0ca407b825512d617c44b240f78016004c8ae8153131100be07d8bcf0bba08c40a6875b0eb2351c32c802f104e352c35d8d390b9e26041ba936319e100be07d8d470cb61964118857d0642048406781d10676161419983290a2203dc3e483bb01d200bc389875d00121f1c0d6811a8ebb16141948115001600b420347138b1616140488488877703ec14c81fd0576338207bc0fb179e1e24927807d174a31440088cf0819f15f41908121065e0ca49418061019e))) (q (ReplayFast.packedGroup 6 0x476286864b0c822f7c3ad87570b1e162c2c287610026003c8ae839507ae4e941b88491023a1c245328b790bea2d0a08ecd2b189633b45fb83bf19c5022e286858f0b160ccc1948081943206b43b08147072a4d140b3407f837e08c4017833d00b6001c57d832f064209bc0b3807f01020a640c9802d011501fe118802f0a1a0cf4003827902a62f7c0a6875b0eb2162c2c28333065e0ca432a938d023a093c247814b0016062458885cf06d6112426c850b074601fc3938d4519be31e41508a54829708c413c802f0b1e1614199832906420f5c53582c30326051c0d6411d805e163c2c2833306520c840078009035a0f5c0c98a6b05850206118802f067a016c00381bf029a0204045800d00124cea045c1530116307c5188bde81030474118802f067a016c003815317be05342c7858b0b0a1d840058013001e022c1eb8831072a0ea40a5837109b2059c2488257010245ac305872719bd020699f8d26805b0024016852c80b7162c2be808108560a042568281000206fc1188bdf02a6176c017850d0b1e1614197832906420dc41ba805b0532062c10782c3273203841d4826f02ce05ac57d803507ae260449881d119b22b2c89d405b84620dc49138407050202042158001037e2f7c2ed802f0a1a1d643ab85850afa0cbc1908193092a195402d84d90a2a0e8c06b826f02ce2bec48e81450d0611448bb405b81020a0426d842b0a1a19540178193080e06fc3ff823102a62f7c3ab833306520ea4233805b249214b407381ad0ec2205427585bb8d1227f224ac08d085614345ef87570b0a191c03180671436292c1068207242a244c45b869318f231342758494880f0a04040850d17be1c242dd86471436083c9cb84071a8916ee1408081085600040df823117be054c2ed802f0b1616142be832f064216ec26c851501c2035c0c984ad04de489c1b8816707460dd40b5807f0dca2bec48e87610c6516ee1408081000206fc118802f0b1e0ccc1978321075216ec14c818b273209bc0b3816b012a10ac2be858b095a0dc41ba8321065e09bc286865517be054c2ed858f0b0a022c1eb86e3130218ce49881d10c17176c69f881119b116ee286802f0752020414084db085619540df87ff0462054c5ef875b06660ca40c9805b2492039c29681ad01161d8437286e317ea2c2c4bc88150ee203bc54a452d805e05343c181a52675136e2158bdf0462054c2ed802f0b1616142be832f06520c8403082c30a2a12b413781930752244c45b8197075a2b2c26d931d1261136e190832f04de059c0b5842b0afa162c256837106ea1d844c087eb12ea126c6504281837e14345ef864105021c24611435997be1c2411881531a7a10ac00085db005e05342c58585065e0ca4127848906b2326c94a84db075a14848c88bf7033a4952290c58b0b0a10ac244875b0eaa33b49d2834b15724e4c55a44db8b161614244800117be00bc0a6857d00fe0ea41b486e50a2a03849d28a9686b308c40a98d3d029a136c0af42818a1a19042968081085600045ef823102a6176c3ab858b0b0a0cbc19482811a7a0d6403080bb1896093c24484ef01ae03840c98511252a136e0d284db17ee0eb41df8bd519d9144655b890d00e625b2277c32f0a1a1904194852d049e312c11881531a7a00045ef85db005e1d5c1d483ad092a22cc26d9295156e243454d8073273225b226dc14d0ec2057c6998197263912565b98abf00ea249a1acccdd08562f7c3ab85850afa0ca419082c318ea145427582a1161d0a06296808108562f7c2ed802f0b0a15f4194832106b20184161851503260ea40cb828088cf1d6c3ab8b9886b3023428686410a5a0204215823102a61d6c3ab858b0b0a0cbc194824f0912022466c8c3708ce117c1168b7918fe18a43b083588113162c2c2842b091208c40a98757092a022462344958462119c1148bc488cf162c2c2842b09121d6c3ab8ab715824e9422f86291302310a040c1bf0ffe08c40a9850d17be1d6c3ab858b0b0a0cbc19480810d1614b4320864b133e334c695870908ce018461f824f091208a455b8ac1274a18a44c08dfe88cf2f7c3848cd3005e1d5c2c2857d06660cbc19483210586319c28a819305420ea452a89e3108e08be062897e810314345ef8757065e0ca419080811a5a1914329806500d2093c6a28cdf189a0b0c63c870904520a8454d408182a6307c5ef814d0eb61d6411787270102023451c85f30e12119c69185d10b9e1d844c0816b06ea323c4ba8ce688cf14345ef832f06520c843228653088a01a466e826f0586097445b44078936244a1ddca190b1e161401883d6876b29f453f86e314f50ebe927885a86f7199c219917b10b50b4e2ed913e859f1d7c3774281875a4a2a0a9d389005d05462dd91e90bf90476017833d0501046e91384d922fd03ee1e9800d079d03de55a85f1156d03d63ac875716862d045668aa2812b017401a403f88be45da017c23106761d643ab802f007e148404a80dd17190256118833b0a421d64017803f0eb602542f880dd170d03462ab82fb244100fe07d8bdf012a28e401f8693092a126c34582310922489c1ec8551179e0ed41db83af005e177407d87590e960ccc1978329064203d45f78883175e260441291931a462264068826f115a273c17d873a807f124407d8231007e124c07b882701ea) (q (ReplayFast.packedGroup 6 0x4523d6c53f02291ea60af828d02b51e8e0d2800b116a0a340af4771839a05a23b0c53b01011d760ad82df02b90f5620c840087a30f542c183d08eb7159c3a347598ace4caa3abc4510d091d562ad8561089d1d2e0df863d8c7a1e0239ac50924e91ca60ca82d903211c4e0d981f102c91a4e0e081908d230e9c1b7868f898e046a346c2af032519b61e38383010119860ca863d82ca064417e82870b2518d60ca8593032118ce2b281248c170c04092459383d20b6402d458f850e016a2c5c4330f16204a2c2c137026215f60df80448ae7121423484868a5b461c21945218ca6112a286c41d0c36079c31e44ef838205a226dc4270c6d125e26284958ac20202233c73f0d5d10b63108625226a0592203c651042d0eee1d8839c81bf0c042af80df02410d660f58a8a86a308fc10943378ca20852199c05f03ca0642197c4c90db90ca62b785710ae61b94178930086430a543e9427d84fa196c36042818ac60c24356874484f30b9c39042538b7e4842128d21104631c84115c7670e45082e26b86de83ab168c0ac417f8cda16720a9c509075105360c882ff0325052e29a853b089904a601e803703d60172091c17b04c6059a016c02d255d0476016929c823700b431a40f7805a075207ac02d23fd0386016921681bb00b440d408d805a4872040c02d0b25016e0168336805f094c1918250805b00bc0168acf00b632bc0408c1280b700b40a6802f067a1674324805b198a0204613405b805a0534017833d0b3a190c11881530dc21d6c3ac805b1a7a330c2ec808d0df6064c0ca8197035e03743f185d10ec205ac3d78c9a81bb1764017931d23560eb44228a15074d0236016814d005e0cf42ce86430462054c69e85d923960ea41ec83ad011a34cc05dd31d2356065c4228191035e482a046c02d029a00bc19e859d0c8608c40a98d3d0bb21d6c3ac85cf13020dd491d4081829a00bc19e802d0b3a02ec118405b829a00bc19e802d0b3a08c402d8081194e023405dc78107de1bec8e5408d80b63024040c23102a6020414c80f501020a6406e845908aa1d5c01687550e0213641188153005e06540d781930176053419e859d0eb21d2c2be8333064217648b691ab227245cc4228435011a124424b8123039e489c07083d9058a087c8bc865d0c221854503862b0c5a0bc409487de81c300b4321805b0eb21d540fd82570d261a440b38a05158903763ab802d0eaa020414c870109b210cc8b9916d01020a64118815301e90206017802d029a0cf42ce80e10df608c48e583ef01ee037424d808122d903de1188153183d0386118815301c203d665d8781183d03860168231005e0cf407080dd244d03863ab802d0eaa1c0426c8195035e0f642ec91ab0b2a44ec422917b0c2a1a4c21a40bb805a00bc3ab87550a1e0b0438040818eb21d5c89c917303fa10c432e8b1680b700bc016833d029a4742016c50d005e0cf42c2857d06660c841188153005a016c32980bb039e06440ca933d041e145404083a88177143402d8653005e08c419e85850afa0fbc8e583a71436145400382bb0776064a02dc02d00b62f7c2ed859522f63014046c231005e0fbc08d91ca81170a640ca408989b2472a03fc5fb0bf2065c582405b846200bc02d83ef0a1a4e3403f405b805a08c40a9802f067a0ccc1948321039e06440ca82c300b601fc53580818776001a03fc02d195d016e0348cae805b00bc2868bdf067a1d5c2c58585065e0ca4190805b032a05a410582c3005a001c911842d00d20184320824f091202ec03f8cd31a5630fc38482290a2101fe017850d00b606440ca823102d2082c19e802d000e0c8419482c300d2038403f8333035a1d840b2842d0d560dc41ba858b065e018405d85850c821224127816b17be054c2ed835909de022466c81d119ad01fe118805b02d21434017819504160cf40168007085a0c8419482c301c20ea42c5832f00c202ec2c280690c821224127868b04ae06440cb8153034a0f2458893a500fd00b6017850d00b606541908329046205a410582c304ae06440cb816502a6162c2c28333065e28641dd814714d606b4004926f004600b41278489274a2c4432a868b00ff0cbc194824f17be03d49a0405b8462054c017850d067a163c2c58333065206fc02d800700fe194c323864d011602340408192811b08c40a981bf005e143419e805b000e01fc32986470c9a022c2c785850afa082c15d81670a2a09e4501408b97be1d5c2c58585065e0ca40068009001612149d282551622308c384808d156e1c9c99c822d194101fe118802f0a1a0cf402d800702a62f7c3ad87570b161614197832900fe1a2c320864b01160034004800b24de121412793a5162203d4695929501ee148207ac75b0eb21d5c3a58709011a2adc5bc8b7d123e1cb4314862d04fa04b426186c310e61f84115822318fd022e286807f0c9619040df8231005e0cf402d800717be1d643ab858b0b0a0cbc194808b023a09340a5801104f212240b3934306e20d44611870902fe0a045ac865d01e90a063ad87590eae0a0432e8b9d0bea29d20bfc75b0eae05fc555414b80fe08c4017833d00b6001c0a6875b0eb21d542c7858b0b0a0f5c1d3814b0d6a0dc40b085d107290a063ad875714ca17d45bc414b8a1a0cbc045811d029a1d6c3ac83330d560dac0b385cf0311) (ReplayFast.packedGroup 6 0x181408b87e0853704dc098812705360a7c25a80c313f627f4464860713f11b8e09b8127026604d44bc89a51346230c47889a105360a7c303c74f0506130c0ef87e10c0b21cc2e4c7090d8104be370857f063e013c3a2868b0e8e161c1938721026204cc2d6812f05360a7c2e486051346030c4fd4605896a1a2c09387510506130c361886f10e621343f08605076a046430081370262232425981d313f218644dd46058c0204dc09885cd01862324259840913f2185c4f845cd8c0204dc09988c3096610244d08617132917262c383270dc21c8409881330b761c344d245bb818614c44fe44b5826204cc09a88f9018623c21dac7510506130c5ae86c2825f180409b8131024e04cc09a89dd11ae2c3c4bc8915161a1d3c298828309861b0c4378871109a12cc585861715fa15542048824809f161c19386e10e4204dc098812702661644198813508221d342dd86e313ba235c5878979122a155c29883b5096a077c0ed8b0b142e48442e485cb161a2bdc2618413103e04bc3b580ef009d12d609989790b0e0c9c3708721161e14c416a813113ba155c17d8135122a04dc46b874d024e164419884b50fc2226c439873d0d16173458592110b5a181458685c715ee104c26087de8c0b161c19386e10e422c3c09a891509861c2436245cd824e1f844298135122a04dc46b858d065a105425987df0b5a130c36e8b0c896b04c44ee855705f604d448a813711ae1d342c6832d024e09fc13b828304f6285c5648b0d15320ff458584150b9a1b7450c868b0d4a2bfc39e8b03096a2f8a2e6c5ad0b9a10f457b8851098220921fec5910662172490843b58b0e0c9c3708721026204cc20885bb0dc625e4587853113ba155c09a8915026e235c3a6857f024e164419886010c762c2c30381df082a18141da8afd14760ff451e8053903e1dac0294a3d89721304581836b15ed1f6e029876b0fb528ee2c383270dc21c842dd86e30b220cc4300863b1616181409b88d70e4e04c44ee813312f22c3c16a82fb026a24543a68127063e28ec51e81cf148e285c0b080a51591291e0ef827f0c521f6251ec6010b220cc431d8b0b115225743148cfb0eda341251dc587064e1b8439085bb0dc62bf42c88b0f0afe28ec20181bf0e1232fa51dc3ef0e1230822ddc13102661bac37285ba8dc704c409986e3045f08bc4f14a398792003450583a911ce03d41b24a37850a09ca519c50902a6111c29d8a3192320202515c1e1035928a629c8110944f0dbc91383750922240a512c2550425288e15381929197280c4654a21837e059225dc4bb0cb21b0250fc7670e8928762b28120943700cc3d74a19852219dc36f4a1583d6017a506c47b08fe0202503c1c70329280e1b8841b244d2806915822d0b2a27fe2f6866693ef02e426584d1088d27be1d48419239527b62d4847716f5163e15d800f047a084410b8597267a064c0ae81e1060a068c2c749eb8fd245cc4d449e98576064a1d5c33d075527460e181b500b5273e00691649393019c10b82850431035600080d5007926de11289b5828607f44d9c197135b0a640c949ab8706481a24bc4190c9e052c3279275092e11324d4c45d0865269e2529226933f176456847878f0e1eca4cdc433237a1bba130d1c5057a064c0f0865123962644382805b0eb2098411b821293230c6415c889110d5263e2ec9066931b0e142d085d29317067409f49878e7e187a4c1c23f22852606004809892ff070431149758bb24c724b8c45b11fe4dc24b6c49b22d5259e31d85d692bf11748c5495d826e04c41f7804692b71c24232822d0ccd25563638680929f1c249454935a5024a42498c2d50e2924be0cb81429257191c10a492991621f22493c28d050a059a492c4eb0869248e02d82a904dd248607181158a720452334c5d10ba6134c14886690db6193412744b383be105421e44af896615e4257491f850e078c0b08186923b0a0c360491b89d610ca48cc4cd098a0dc248bc4a1244d244e35b86b1093e1b7a487c597040e057a0d5c5770b0610020d4c1a90356016a481c43111ff461c1a448fb8612158c356874891e70724022830702d1239e1f783a686cf0cec1b5881b265214ec1b3463f8c7e4b8490848e586de489c26383948daf132436b48e38f161fb2470c42900b9237e20e863691bb059c18282850059236e2d4815c91a306940c948cd8e3e1c8c2bb85370e921c12465c39506e1231629b872091730a240b348038366062c40148b7832606540d1819f116b06f402d48b382ee0a2c0b348ad83164b7a401c1770322064c97c81d5037a0a1440147bf834a1efa286c41d0a1a06440cf92109157169c44347bf8322064c0a687be914f134c35748558a822152448c30d06060652442c4d3099e0d9a441c30505fa0652440c30d0eb121ae38088598e0a190c39147c7802616a43d4815f02b6064c16b87c690ab09e4390884f85ba064a424c56706121d1240cc819074d20f630f88318c4a079c90848278ab2020426384c506cd206e07b856106ce13140404819802616a45ea83a9265213342ad85330836020240bc3a7102b472c408c36f244e1a3e2ac868e8f7f002c0d288b50f461efc0af480385ae016a3ffc7090ccd1fde9b387148fd706bc0c847bf85ae1efa3f1c2c101d11f4e16087028f8f064c0c882ff0f7f078c02d47af8a86)))) (q (q (ReplayFast.packedGroup 6 0x232445182c9096a013c196812702660c9c09789b103b609fc0c08411009627e43a9841503620bac4e6826d13f616c413e927100a201bc038877d138647d43dc86c510d2195c09c825484fb09fc0ed813102660c9c1988017003203bc06980b7035a1e5409c87bb10d106c613f81db062e09f416381b0809704dc09888c9024e1644198863b0c2e13744f8804b137610241768ba70fb5060625a827f026e04c406188c903b60b24093859106621d34178827d0fc20c5c077889b058e01442b684150e7627e4300863a825f04c405080c3026e232445184b5009e049c09983270b0e04bc0c0830f04ee0a0c13d89cd13f6270c1fe89f9082a09b420882a30d161a944fa85510e72226441285bb072319d439142a3826204cc06188a304da104409b88c9082a0b242c6832d024e0e4436e92ad0b7627f438085ad0cae352438a888911162134412872f096509b62c6857f065a0c7c35186dd143e4ab20c0c0a1018604c4451804f02660a8c17682eb05e226ec4e6841102c213744fc818113fa154c30e85cd0afe0cb418f874504da194438145cd8e7e17942f891cb225234722a9c57f063e154a0c0c161065a0c9c2c383310e421c8c06c81808aa71d243a386490e0513762c883310c3218ea151c0a1018604bc09b81311192013c0938133064e16442c383310546074c0ef89bb13f218ec1ef86010c3618644f389f1082221ac20985530e421cec2dd8be285470284061812f026e04c446482c9096a013c2c681270fc24a4418b888d25020b1c18989e709ba270c15189fb0642195c33a85bb09cb1c544fe42a38142030c09884dd138612d409b88c9024e04bc164929125020c5c163831313ce0f7c4fc87d50f9e1f8444683270b0e0a8c391867d097627ca26ec1270142030c09782c925224a0425a8071016d12ee03980b68547028416480c3009e04c409985bb13fa1c5432d85f30cae270c0698a0503ea0a8a1efc5910662172c908431388260bbe05b81b181de0142097c1310ea61d444fc83fd13f5028625a81370262049c09983270b0e04d44a388c305de02844d28723025e19d433989690136265c162827b00ea12f45d4827d12a20ff44d081df036109f60ed81b1926a02da097c587064e04cc05089a50e421c8c3218131128e0bbc44f84b50b220cc44d1812f2422268413e81b1058a25a414dc67b0b3906c609981371186077c26182830ea2195c2bf8127063e1f843ea88730f821b1448e85b10d1625443a48601026204cc4a3889f014a06c44b98963065a0cc40b081819656060213ec133014226942c3832710b21c820ecc6430e0904be0998587064e1c843918643113e1c1406cc57f063e1db450f40a1826204cc4a382ef026e230c25a85910e0e0b2c09789a30506130c050870101b216b413e81d903a6077c4ac896313421864972427d8e0e1c0426182830e9e04cc09889470afe049c18f87e110e6201442986c30d161d2430085cd2382268430b89950aaa0f7a06cc7070506130c05087010e9e04cc09b88c30afe049c2c88331063e48444d081df082a1f8443980d90d86470434586010e910366383870102660cc42c89211134216bc4c28873026e230c20a84c30e9e04c44a381270be2036413e81190ae909f6261858d0afe04cc2c88587063e1c44294891d132e1a2c1a68749079e0e3c1f691ca81431d3c0998137118604c44a3804f0afe049c2c88331063e02843a284110aae09f42d692111342077c31491ec84fb04c409989470aae1d3c09b88c3024e09f44d081df082a1f843ef88730e221b1213ec1310266251c2ab874f026e230c0938591066218ec300873b112a226444d91f50fc21b140e9871112c6209430d8409132902863a78133026e230c0278131024e164434580a10b5a1b0c4338873111e1f840ec81d303be25644b189a125ca1864300873708210286345804f0e9e04cc09b88c30b1a04c409385910b0e0cc49088d37134218a40ef85af0b6217c42f987e1130a254406c8959113621cc39b86c1097609f42088657132e25a4502834d090a193403582190d5a0282097c707025e1c040278bdc825f1c1c2c6857f065a0c7c09787450db6190c381412f826204cc4a384b50d4602944b9404f8afe04cc18f86e1009e1d1409786a30d420a6c18984b509ba030c4ce80b112e5137609889cd015a27d2189c13113ba2c0c0588ac885371b842c383270e4204c409a829b053e0c4c06289c6862704c4099893d014a25ba14dc13102660c4a097c04f0b0e0c9c3708721026204cc097829b0627032406386e712990a6e370857f063e1d143458747026e04cc302829b09ba0c4c06288bf082a10244bd861712ed137614f84c30506161c19386e10e4208bc3a784e509ba04dc09381330b220cc41da88250b5a21c490886c10e161f7c2e480c5117e077c4bd45c9826e04c446381df13bd0a6e2c383270dc21c84117829f0afe0c7c3a387450d16172414d4605826204cc4f080c512f908be0988133045d172609b81330626031417b88bf12c2105430c897a862704dc09888c7082a10244ef861713ad0a7e0988133026a23bc06288f685370c3c18984e509ba049c261882510e21722097c6e10afe0c7c02787450d16161c1938721026e04c40938591066204d409792110dc60a6c4ee88d7161e24545868b0b0e9e0b5414184c303be) (q (ReplayFast.packedGroup 6 0x346099804b0036031c0648131113a0c9c2c380d105960b144a689390e4619ec0bf40d18036012c06480c7026204cc2a684110a96250430e893705da180409a88eb113a15244a2818112960a0c09b88bb00a2252420a81df009e049c8e085af127e0dac1188d0a80a3012c00d80c7019204c40998591066218ec028854d0a96104430b894080a3012c00d80c9018e03440288131026622742c883310c764844079894d0596148c3a785ad009e16341968127104a15d440e888b0f7a492c3f787150cae034c49f837f068203644a586db17ba1cfc38040d98cae04c409a813311d616342c382830cb202dc3bd894281a7195c0688131026622742c88331242203cc4a685ad026e22ec09a88eb065a0c9c0b883df129624cc141865b03b621a449c80b7027201bc12a40d1826204d409988eb0982130c49f81711295014600d8131009603240638133113a1644198863b242203cc4a682cb0e9e180409b88bb026a23ac02781270ada10242098941127e06c430d8171082224dc4a582f103a60a0c8f6401b8096013c09b8131024e04cc19385910b0e0cc414f80d1114224f446380d901a61814141801b0ada105420489df13ae18ec0d8861b04a2180420889b9045e0be40e982d523d9006e025829f01a61814261828301b204c409980d1127a149409b88c7009e049c2c88331003610442a688250aea2264028863b0c021cec188826c80a3012c14f80d30c0a130c09381310266034449e852501b2006c208854d04f9006e06c804b053e034c30284c3026204cc068893d0a4a049c115857524961dbc4128871050604dc46388a10b220cc413f921109ba16b407989b90d8a08bc0e98659062601444ec801b13a509fe09880d101b2012c14f80d30c0a130c099893d0a4a049c115827d8aea0a0c09b88c70b9209b6925876f05dd08ae02580d30c0a04c409980d1127a149414f854909c6152c4ed89d7045618740ca42318e7e16342bf84b08457130c0988133127a22842bf83270b0e0c7c3a487470d161a9c381859d0e4619ec32b8679137e24744ec807123dd06c62c883310c2e18ea069c0d902620344450804b026606c411580d30a9215344ed81810821036609880d1114204cc19385910b0e0cc43a9874d0e9e277c20889e324220364391422b82620344025829f009e12e44ed813111420604193858710d62f7200dc131026e231c099893d0b22161c00b801b09e227520b8c591066205c20d8c131026e231c2c88331082a104c4ef89d302e3171c90840d3809604c409980d1127a149409b88c7053e049c2c88331104a201c2ba888b0f7a470c3b7924b01a6277c90883fd0b8e26bc4e981db04fe0c4a069c04b026204cc068893d0a4a04dc463829f009e163419683270b22161c31381df0362195c39186df045e16b42f885f313aa034c0b889d9045626fc13d87cd0626005c27889d2845704c409b88c70456005c028422b864e16442c38331035a0f5c2d18145069a174a0b8c131026624f4193833100e6197c41c89bf002e06b409c8145135e09fc0b841b1826204cc49e83270b0e24c44f187230ce619d44ec89bf04f612ea097c3270b0e21aa068c04b01460a7a050c66b0e45012e0988133009627740688b0b01420bec17b841109ba29ea050c133009625e409889dd1152164419880d1161618ec90880f30d120b542988601026a24540508b0d09860a0c097813711ae013c09381b10822155c39d8899113620943f0840903a62bf430d8a7a83631644198863b026e235c09889dd024e137430b8a7b15fa074c2aa84090fbd03ce19385870461034609a804b122a028458684c3050604bc454813312f204dc46b813113ba049c193858701a21a2439087230c8606c407982cd05362a620d8c131022e2772079c119082a077c3ef831701e60b1c5c140d182320b54298841503be130c14181170fbd0286097804b115204d448a813312f204dc46b813113ba013c2c6832d024e0c9c2c382a3014209fc13b827b142e2b2454c83fd04da2c2c20884150aae06c439186db06421a243458af70a62130406841b1826a245409989790262277409386570cee19d457f86890a5612f43fb412f809622a409889dd009e04cc19385910b0e0cc43a9874f17722c2c344822b2421028602582c90546028409a8915026625e409b88d702622774027858d065a049c193858706620c5c3eb9291058e1e5c0d8925f0f722bdc13e8a170f4a2bfc09787230dbe1a242d685c702e22c2c09c84150be601445268017035909f602582c90546028409b88d7009e0ff413e841516150b26454813113ba04cc17d82f5082209b456442a38266012c4bc813113ba0c9c2c382cd05aa2a641c8868884fb04d448a813312f204dc46b813113ba163409383170fae497c0d88af7064204bc57f852b097a04643ef41b18f2e0b1c2608312825f195c33986890a621c52050c13711ae076c0ef8a1707fa2c2a025c04f026e04c40938133096a028406182c911462324025856b0ae215bc25e84b90982130c4f989f513ce27ec0978181082206c413e87e103b6077c4d883df13f109f62c6813104fe09ec4d889c30cee0c820d8c58d065a04c444d888d0e721a2c36d86570ce613920c0c58d0afe0cb418f86a10dba287c36d412f8262228c09982eb05e227341368410809704c405080c3026e) (ReplayFast.packedGroup 6 0x14b41a447d58f961f5241cd14f223e208c0a083490b6a1992413c5d90fae15247728ebf103707048e24807a456065c349480589d20e7a3f5c7b50f921f763ea81408faf089c3eb834b0fda1d943e587db828626cc8a447d7875a0ea426c843306f620242fb918e8363089c21881b11012453c88f81430bee0d2a3eac16b25f607ea3e7c8091026453c3ddc7cb136d1df62cc8e9d0efa3a6c3dd928d1cf61f3627487c188664b3440447bb8efa3a6c74e87951cc51ee61a085aa8f4b018c3ccc26704291e562ee923722551e4e38482a113351df674e86a39d3212e460084dd0d451dee35084848edf16549278521007d1dae0f281ce8eb33a8c22d8e9c8e971764785473d8bb239ca39dc59924f51ce62ec85db1e1d1cde785845b1df51cbe2dd8ede8e2b01ac10a46e38bb2176c78785090dc51c4624e83708e1b0ea4535815309b239ec7538a5505320a8413a8e948c0b18141b8470b845a15ba371c51f1e16165c1d483ad14be0d2c38187ed05320af43e591491d8d1af60f081ce8a43136429046a38bb23a82350c5330a760ea2348c001144e0dc450183eb071202041e583a901c204a22c7c58f0aa51a262288c2108ca14ba33ec5991dce116c2328ee124f639aa33cc37512e119d62658673801202722c7c5bb1dda19c476082270b1d19c615e82748cdb065c3f545cd8b2a493c30285cc8cc3186474c8c0109b918662dd8e9a892f14240a984972395185e29980808c0f1fb42e64605892247722f9c5dd237117be2dd8ef28bcb16ec75745cda60a0d222e4c197135a07e2246c2bb173d122e24685810915171e930839e8b7b0b0438245bb8bba16c61d88ae08b5f15bc2c7c5570ae30d2c3f687e90eca20dc4ff81428aaf17bc2f581430aae199a2b7d157106a2b8441b87650cce17dc0a1456d8e1217fa2b5c5ef0bd6050c9768557906e1eca2aac3b11d81154e2ed85dd1ded154696e87e68a9b139c2f191768a93176c775407f9dd61c2403f452f826a04cc04d8bfc8a57064c292c2992299148e8a79139136901fe333885b10ae2174927883323761d941a5807f0bea050a290d1950751147e0d3868c8a370a84275916a8a330f2c04044f1844e139615084eb22f913761f68816898739bc2328efc813f025c8e9809e897f0e9c8e583ad09b2462a25dc45b08ba39d225cd17715c212d626c84b3875a0ea2233c07d245603b40cb803c887b13ac2ed9176882b06840db819080ab1d3402a42f38bb20bca209c691244d10462ef89e48813004c97b440585fa248a0e8c5d903a10b4629782d087fb177490943c1825a1e621b3c5a906cd0eee19c8826876b0ce440d4391870219b2128c41904a108c6322823086ff019c2c74351837a0592199ca1506650cd62ee83ba865319840b443218366462218bc5a524f90c4e20283c0862314c4498430f8b4a00442419206830b194c9b54183830a0cac0c142fb8002243a17cc74b0ee10bde32491c885eb192423342f18c8e0d42129c42704a50bbe0e0862485db0c1c50e42eb85ca286a166c4d30641082e14b820a85930ce444242c780d6148213cc54104f10b1632992bc854716a499442758ca609d214fc53f0f250a6e2a286bc85070eb41d3427f82ce05a40ba8173116909f61a583ad07522e9474d427b85ce14f4390427783823c2a136c141044e089473a42518b06162420d836506c61694244423188ea112c0009206845f0a9c4e8422b8a3615dc28c41df8c8e1a120edc4bf0b5e1b0a0e9c3270b0e1c8a0d8c227236210c20c0cad11046199a0bfc6bb0b7905c618f832d04dd04be38187010c921d62093c5df132503ce32584a5089d0366393869a81a7167c36385ce81a307040b240c78b3e1b1c2e8401b826204cc073801b178d0286422860e80a70cd41cf405189ce44a2027c5db129d012e0cb81928037163419681370262049c09983270b0e04d4027804b0036032406388eb117601444a4875303be105406880d30c02014c208812f05e21c8439d894d1126225c44785230596497c42687dd0e2a10f426186570b5a1b7c4a540538096006c06480c701a204cc0988051129204cc098889d064e161c02985230a3e2534050894280a703640998137026222ec20a81df0ea6049c02940d381a204cc025801b019204dc09880c7117601444a4841503be1d4c44e813511d6013c2c6832d064e161c0698723129a148c16580f308221c041788d410c5234dc0b884b90982130c4a2893f12961b6c2e1869d0b3905c60988135026623ac2c681270fba1f7c447827705061ce449d894b0d164ab2079c587064e1c8c2a940d9826604c444e813511d612e426189450302252a069c0d10266012c00d80c9026e04c406388bb00a2252420a81df0ea6227409a88eb009e049c32b80d3129a148c16587151116209425e84b90986250c4a2894b0cee060449c841104f60ca2069c1330096006c0648131018e227419385870e42190c14d8587064e1c8406881330096006c0648131018e01444a4886b026604c449c8587064e1c8432181371176105444e813511d615fc093831f0e921a2c2ce866b0ce2250c04d894b0a3e01d41da862918890346025801b019204cc09880c7113a04d4475857f064e161c18f85490a9a251420880d10e921d1c35686a71276167438187230cf219ec4a189390136084c03a81f71869))) (q (ReplayFast.packedGroup 6 0x74c93c86a30922074c1a088ef0b55074e10d81d3101210c445a46a39d3a1d6435148c78696231c1d683ed074d231e1a58349075a0dd446383a691eb165c158821911e30c140ca42df854e0b7c0c948ef8f32165c017825506560a34148828504320af415d88eb07c20dac1f6896691d7472c1d385590a6a145246bceb708b63ac246ac3eb0a31232601a91a90079231e93185d680ff01fc084486985221b7a03fc8690ae2166493c807e91870a3c45fc4cb239d01fe44f807e8e5f04cc09b803480ff01fc397489b85ae0b1204ac2e105be226c04a407f90d215c410d88bf1dce302c03f4095864a0b8416f8094917f21a42b8821b1d46300424b8ea703031c242ed818090d3170c43448bb8532012c0a1483990722b4245ac5af1df922a627485c6913b099c0b14879805e0814493819305be0952434cee704363a642b58ee0904f018c493824c8f330b7c3a5c2d703251cf6158874a8e6f1c243774689828617fc41987b080ff125c2a4807e8ae301ac032802e8adf447c411834b0cce0eb438481531d4d15ae2b7856b0ae119f68b484308a570c1401641d38002086c8a7911f02860d2c0cb83ad075221e401e41099ac604240e9426d8f9602cc0ff41098b3209b493d826d068216ac3ac85c3068204242aa86890652070439b85d91ae6089c413852a8b873b9c22d8ee08aab3b0c22d8ec884db0d042d5868908a2165c261889f0b86216443488a304da0dc49138a03088e112c070805d0ab6000408d803684db0d042d5889f0986170c2aa88690e7a1a24228867d0b2e1134250884d10b20ca441381bd03260a640fe87c3229e09b40b58167255a09bc3cc832306de0e1c08e808109ee0b0a33ec3410b56130c33e889f0aaa21a439e884d0d1201a444e48a3863a0cac0bc9380913b0004194889d104e06cc2c1805d0072150c01a489f9dce119473547dd82461f7444f814c913b000444e88278342227c18d882691430c34358489d832622742c783cf0079227e0cb81a7034232a402d8257037a05a244ec1930b1e226e01e8425006921be3be81c1082a05a40ca886785fa016a33ec4c3068216ac344867d10b2215c28c83a9074e13cc1f080808a330f1428c485787d6245a413c197034e32a402d825726491cf676484651ccd1cee6ae84651ae5155675184651cc5130e25d84c283a7155439d81d28e1b0bf444b46e386320c94191826f0312059a288c5970a21198635d843a8b1f0b6c088427d8b0606ac47241d39ad215546b18869068215546b48d630b56170c0e9842b04fa21342c7427d9d46398c74a8ea50452097413e4511893a2464225448f84ba4d520e9cd630aaa35a41a085ab10b2170c42b8661109a1c3439e86e3026a161c0998c2503a6301c247825d104e1442371c4dd0dc51c36426834122ae20d457091390eca0eb4136814302d6219a330cc010cc221bc40b83a30e19215e1a088568e1b3a8c3868ea0892b472c4f78494913324a40fe489785fe05a244ac1fb015a01ea449c5770af2123a447c5830b12123a446c73f0df902c63f68348814f2a444de80a71209029605280b1015a23d2052c9c1014a24222c7c5bb1de6163c2b7488b84ae13ba13ec1fb26aa1f242ed85dd249e3a9c74d850904f922262ec856e910b0c2c092486f84fa3a84927886b8bb216523ccc36b0f3221aa433c197109a059442c85c30b2e219c9138a0310de00ec439c1e500b921be07084470a7e123a433c19710b2059c9568165060a09bc195886b06de0e1c433805d007614fc2a28ab70bee2a8a426c84d1cea0894764486b86d6175c20e861b0c7509b60a0826d109a3b22434c3410b560d0442c885790ae0b1c0c28533091d215e0358597042a09d417e825f0e96161c2c8885690cf12840408c25184249046034859893a0e241b84857894212745df80808b87165c2528371244e280c2e185c507121acc357816504d218742b3875b0802054c1e58509091e111a429c16b04ae058a413c1fb19521f242fb92b8900f0504398c7310f651f7628f805b036649123d2c30d0e8d1e660f385d68efb0704394474b854e1d2c0d9805a8e970a9c0c881a100b51c2e0ca819102ca05a40bd88830b251a4639286b08aaf01ac3cc45559ac6201c3be85550aae304477e83410b5604242dd8ec31dda089c26e856f0bb23bea2abcefd1cde155c3854675844e19d22aac555184216ec77984dd0e9612e22aac77d06821e942aa85aa8ce71d943e587dc8aab1664946834102121a4433985548d230d040848691101212e4513911f07da209c11385d91d8d1e963be83410b561e942e685bb0bb221466078ef10fab070419447a58f4a1fb43f4924f0eca20dc2ca8a010e7b2ff426e873c8f4b0d2c41383ad045a0e9c1f6873d097119d65d283b10fda1f5446a46738fda1fa43e59173086610c424883710b8a059c12b92051d8213a473f455586960d242aa837506e212440d841098012165c03187a5042a097c33a838909aa19cc04b8109090919d61b8836f0ac212b42628674909b089c1168e668d231664004800700de0d04219843109b212441d483710d220f2c1c484850a5d209e1a58349075a0dd41d483a709b20fb41f0936f0f6a216c0a0866502d61ae40b293230bad201e4138ee08aaf08b42ec85571df60d2c3f68765100d209e6b1877d1dce1cbc41384b88a5b) (q (ReplayFast.packedGroup 6 0x267670b89091c7507b60f6921093333a7c2d48ed4925324a48194997838226560c8814902c9264e39f81c1085926167a289091ce92606060806c92fb0efc70a497b9e822424738497982d60342296c1c1032206540b4816505fa14b2458c8b112c1148622e87bb0f9e1fb429089a892ef07043be819102ca07a40d6497384ce059a44cc4651131259e12b87708b1f25042c7896692df1eec5074041834a0644032894100d223442c78b0903ca05342d1806b0002242402091cb0a120b0c1918799030e055a4b4c225028645440fc4083810625a40e74083834a00040f281e31612020c0ab49698002069439783211192020c083815702ea016a4b3cb0903ca069400088c890e7010443949639282145244cc22911312586113894892b3143c8e549518bb202ea4a7c225028125362cb86c90d5d252e3838688882b10542cf85a7038206224a4c7b50f9226d24a3c5db01ad25163dd88349287143c8e5890f8b2e143c487494180020f2c1d48539007924fe1ec93168f771d943dd493d8bb224f23b5c001034a1cbc0338209054e00d413f876a927b176c863493b88be28023f5c2250fd524e63e487b5136d04f60cb813c90df21bc0e0893782d20a1c0b24935844e148a06fc0df239524ce0f781889263070438549298b524312491c5d91e0524762ec8fe0922f17647be491584c605a2487d34f0582187438249098b0a18f2482cc451e8618f60df863d16a123e63b287cb136915ae22d82270ad523de14c8a06905b20b479948f188b612fa06fca07038e037c026418982ca05a414381888a471764291916c91df17642ed903891c71c243148ac0914f089c418d1570a47148c568452d84c6164a0d8c45b036112ae22d852c81af165488c8ad1249e20cc8a7842f068d00a600083a9074e12ac20f805d02520c9406b802885a70a8416944ab800220c401cc039006e0b94255487f844a4d523c3c22d08be1e1a418c0010752035c01b47838542176c8a645518f9621fa03fc06b00fe04243c185a51bce019c0318de51baa36046cc84e90bba0ec42a8912a8f0701ac6f3806300ce04246f28ded1b021e0c6cc478780f61e1c9d647e5875a229a336c1970a3b0af40c9446791c60d2a084c06b0212379a1c7c3ad01750c4603380630002165c28f82bd238a064c02084ab006e0e8c52f87028213119c2d28dd50212018c4138d808213119c2cf83d907ea04242ed806700c60c4425c915708ba45cc78e849b12490c4603180670622176c03380630b2e12e48d5915708ba21148b98f1d1ec63d9c90589250c5206bc248860d032a1c9410486b686233d847e190d708ba098627585df22ed042623383f507e60f942d2859f0cae019c031806b04c2042486e426180ce018c000851f057a47140c98041095600dc1e583a300360982084c63707b234246868f6921c611742ec862902120ea41d6834b0fca1f9c4228833241619b42fe41098746145428e85810d42042429c8537071e2cfc5b6899916f22c7c205849909264d9c188442f885e17f23dcc2670d651dbe2cf85af8e7e20c44c344678ede018c2d788f70752136447783f507ca0f6400087b908ce42fc86c90df133e176441091ab22ee211422888f1114f0dd41b1446787521364000859708ce3d6c7b08f630c5245b42ec9173235645dc21a884508a2124424d860d06c63d9c1c98725114d23de1e485aa88cf117c1d484d9086620243c2914f000208b423345af8ede16846ea8063118616bc25f48c388b611747b245af80c60fd42d78f651ec6116c46145af87ea117425c85af0bb2437a2d7c22d0b5d23c69059251035e05ac0b28dc291df282c2d548c78a3e016a3b7c06b20221dbc2d2900d00c63cb422e84bf07ea4054461c5d9097122d638386fc90f30c2c090482788ba12fa3b7c063202e3cb43b787b9201a282c1e483f50752405426c85d9007d1dbe0318f2d08be168480684bf07ea179680a85d90edd01fe0358ee10bca01fc2d28ece80ff01fc03380631dce39ac7418edf0f07117c27485dd22ed17960358ee100fe018c73587951dbd01fe03f85a51d5a3b3c0358ee100c639ac22e84b90a9217648e281c11dc901fe413806300fe019c00085e506461e0a2f2c1d30bc9209e0e9806b00c6019c03f8ecf079200045058251095604a22f2c07f00ce018c00085e50f0700d4014803d07923b3a2f2c4ab04aa209c3c1813703d61792413c07f1d9d17962cb85e500b623c410944ab822200cc25545e58562016a014c111005212ae29c83a883a7069c51141098aee16042554035806a00e42a18110812b042404a81d285bf33fc19a4095812a249c2cc8007001200bc16f8254812b249c00080950002179204ac09504a91a8e927917b0c334b1c1a445ef90f21e6441345e5812a209a0e9c07f03a604222b7cef908b63c120e9c1d30ae215bc2cb8451089a13642f28a8f1d5d17962b8859708961274250844d09e6230c28c832702660cb44c082548a33146404083e1074d15be2f281d30ae2086c2b785af1d6d15be7518c01092e15bc75385db15a1074e46b81d30c32086c2d785ee83a7235c1a085ab03a61a8c00480950b3249e41b892271406018c0418389049a04a419688d48d471a8c01783410b56086c16f825506360cac196828d0522231c3f687650286065c0c884dd039d074e35185990922) (ReplayFast.packedGroup 6 0x14be48489510bb220d425c88f908a2086c2978a1d902e271e194898787b226ba4a8c9090b5a35c4198c86f07da0cc431f897e929b245c6dc4947877e25d248bc9091ad120b62ec83bf033a4c720b7c16f14e22424416859f1de520b64848eee904b0fec5038373038e01341808a1c82df05bc39988250b3e36c2412cc91102a3a7a3decc99102e0fbc751475b8e661d6c2cf8c9909ba40da3adcc9109ba40c2399d0130b3e405a0b7c16f0d821ccc2cf874d997e205475b4733996620547594253922e3c2a0b7c253121220b436085d915a2446441a84b9229e293c47c845108a6115c10d821d044214bc40b832907b206bc30a86110c5618b46b9916d227224242cf8c150eb604fc3a6816f0fb21ef439988248eb7167c48481970eb6064c783829925e9231e085809a8eb724242cf8c17065206cc0de881707d60f842cb8197033a38944a08081093e1b244a686b30eb6098c46346c18aea242436049179a762052430d0830b3e4222416c9091e06167c78547e1a1ae167c86f42538856001400087e107da13748e583a7244e0dbc198857f0b1a21842568253130d1f8620a85748d833b9c2cf8ee281bf0fd406f4575a0d2167c832441590de25dc20a8d008053245c014838e88273e2c0308f2e871f294c03089fa80530d042d685ab0856165c01484131f1215d47c885d90c52267c2ca9119104245ec527838f09b210d4248849b06e2489c7ca84fb86ea0f642db860d0d721c94357441380c23cb461884dd1e661764314882d0b2a21148bd838f09b213ec28384350922126c9138a031e6a0f64040860d0e4a2532014c5970052104c36085d90c52267c8b69119104245cc527838f09b210d4248849b06e2489c1ba83d903a216dc179860d02d61ae40d787250d5e05947d4438f8bb2472c1d483d9071d1b0621585ad0aea31bc36088168b6b16d409f46c187de297a2bac3ed09ba15d4913857f0b1a4a1a2bac3ed09ba489c2c88c770b5e23aa209cc5d18c2049426c84131f8a1764314899f22da12e4410917308a6115c21a849b093215d41dc8343104a07442db88710d8115d64cf911f0bb220d46308c5d263a0d1c0cb819b03320ddc47c81930aea087414c87e104b644ea209cc5f10de3e72092cc5f23960ea41ec83ad1f3a21bc4a88fc480530d042d685ab085601844fa8a8d024a143c27d850700520c9c196895d049614ba014c4d90b2e104c2ec8629133e45b488c911f22e6293c21a849109360dc49138a0306ea0f641f783a301020d1c30684d3077e1c9401486af1ab5104e26e84d91f02176c2ca917b086a126c2cb84dd1efe104c1f08081093e1b244a683cb8d660bae184875a824b27d403083410b5a16ac8e583a907b20fb41d68951188a0ea41d691cb07da01840928e33138e06744a38f80824b0ea48e583ed00c20fbc1f583cb11aa2a5c2ed8f81019e0b044c880e785d604940734a97875a018441a80d711f2065c10d81930322033c0a68f43055a06cc42a805b0dab1b5434149f580c2360248bc9f5152e167c48b8aad98e63f1c40a8e8c90230e8c40849178b3e01847b28c4909ba245c25c881509752aa612e80d8953f0e2454dc49f06e12a5e54b8c6b1f8620547444a998d4228c254bc061152b3d846208a91902a39c2546c6a11232121a40ac8e707de2052545c5dd15012a26544806b00c63daa544d0a700ca3d3a543c4e90bba44b2542cf53217242a403085dd076228ec7d94a8388be10ca540c3b1147529fe85980651ea529f67d98069216529ee7a9859f1ead279e4f3806914f33edc2cf8fb294e726d42cf89c094db29b403180671e3d29b67d780611e9d29a65368a6894e341c42cf907494df43f42cf90f494db01a40358fae94d3429c0338fcc94ab29547cf481f8b2e4aca400c801103d299e2ee8a1b906a4d543b28a1a94c301bc0364a5f9ce601847454a5da1da01a47e84a5b94b601940308fa094b73cfc0348f1894b32424607886f1de129566318a5494af17648394a5394a63cf252ac86f1fa1294e4848e6c8c731c4c31c486f90de25da528c45d26c5285e50b806900c23dd2502ca050b46169c87b4a4d93f201847c585a31f9d27e679785a31ed927d64fc806113e9292e095812d00f127f64fc806913f9291e523806500c23f32523cf6b00d23c7a51ec06900c23cc2458c465116128ee2748b911447116c1ae4a1f877e119e233915a8d8305b43604a1ba3ce253a50ccf2f00ca407250bcf2100ca3f62505c3bf171d03560d280d511a12816811859f203d17263da87c90b92050a4ffcf210b3e3c92058c45d0f7602c24fed0eb0b3e43ba4fdce8512123e7a4fccfd30b3e3f3a4facf710b3e3db24f9cff713c3242474e49df93c201844ef49f1a46a00824f3d0b70b3e42ca4f2d303208d278e2b4812093c33f642cf8fdc93bf3ddc2cf8f7493bb39bc4848f3e93b70eb40a949d99dfa242483f49d780ca018474389091f41275673089091e31274e1df819d004124ee42d87b51275250e0308f5912863d524e6c19d085d271e2d38597019e0b049a7850f1456270e173870293833b24484904c937f3e644848e7e936b26d476249bd9cce242479b49bb860204824dcc19d245526d6484904893670efc57049b185ca064a4d7c1af05e526b6145826a8ebf176c3af8736934b3e144848e7a93473ca44d0c9091cc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205c1f78ec88ccb00a43ee87ef0cca116c5138d5d07de294a332cc491ee2205c1f7866491ab03040338a6d116b30d440b83ef1ccd1fbe2cf87ef00c642a466a881707de3b123f7cc4115223db23eec0290fba1fbc1df88b51e9a01fc7184895a142018c7b247ef80521fbc2ec8895116b018c43248959eba3d8c06f8e6a8fdf00a43f7806327224282432cebf1212410a3f7c0b10b2e3d3478e88c31eba0d2c29787e9108245cc219891b09b23da4309c51d057a184a3eec6570b3e1b04031909c816301840338f4c805300a43ca80b08fa3165c16080cf0c271c0c0cb91da839b0fec0e6911712660122058c0290762177405887d10cea1f742d383b10bba184c3d38fa68c27169c4cb89091d1a3a2c22d86128fbb169c1d885dd00c21e9c4c240b18fa20d0405885ad0b5600a42ee83b1072e219433a89a50fde1f747d288251cf91fbe43283410b5a16ac4d287dd0fdd21961a085ad0b56030403089a30fba1fbc73280db1e851fbe4bb890914bd1f764ba8acf106a04ec47c47d1805216c62ba80610b620ec42ee8909236e3e722d8c3b10bba46dc74145759e76242473540b180520ec42ee80b10aea1f4422d85b08fa31f443ee859f1b851f7633a8fa28fa301844c2859f12f5036e50381c707f6036c0264575816200a41d885dd0aea116c51d8ba50106493c4b046c19eca167c7b040b180520ec42ee890901621b043d3c45b082f2e9420b8a268d83199403086c10d87167c6b946c19d1219d640291210fea0dd493546659cea167c73840b180520ec42ee86c108b628ec33a80839e5a01847c44029805202c4041842b03ea01bc036845b045212dc1d683bf0cca13641d480d51ca6294472d89971c81199622d8229096e26a41bd91730bd6455a1bec7a70fde0df225bcce306961fb43c587cb1129076e24d825d10ca2bca041c08303b612dc6f28a570052116c3099072810700a422d80b103b612dc6f28a2707b2020a309c99f23ba447c9b940838b4624247778613010619942ec8ef08ccb3bc471083bf0175184e61d8f6f0bcb26bc19444b783b600a422d8de5144e12d61fd8d6a8967472c46a83a8854b1aec24d843a83b702c41a081db12722574014845b097e0f6425982a51ae112ce05885a31add0a962ec82ca83b7076c15280b10b4600a422d84bf07b24194833898f059702ec25a9176854b076c06f8eac83b702c44cb89090162168c014845b097e3b942598ee2816300a43ee88b5096e10ac1a0865700de122c0fa802f0452116c2cb80b1201e105451387c91096216c1ec81fb03fa4bb4332825704ba096c12c829905961c2435c90251fea065427782a50d621acc0d790210fa21c941b585d923ea184c0ed8a9c896f116c25f842b0682195c037848b03ea00bc11485ab0b5a1794526841507c21f2442d81fb03fa4bb4332825d04b6096414c82cb0e12065415293230fa22ad48fa85f10d8612dc67145e58a420d0432b85ab08b6179464289311fe51f761a080290cae16ac3ee88f115a500a6014874d0b4e2b9e83a8ae592123bca56bc25704364d5256ac0611d191d6e1f684dd0b2223923a6c5a709321d6c3a64083834a0534041819092bb0fbc4ae881692730fb426e83a70b0e1644099813716120f5a3adc4990b4e168c4cb89091e16308450e8f048933169c83485a701cf2424773402983ea00a422e80e70932403c5288a2720421c5e1fd8e9a8d7b204c3f68618893307d401480e70161105622e86a28163089421581f500de01b4060845d127202c43e78789249e0dd4218807d00f60d2c2488493093202b41dc837105a3340c67a82d081cf14840738ff3082a167c7fe4415904e0fbc1f6842b03ea01bc03683410b561814477850f019e4d3c160871713221af2073c521104e117420a80e70b5a1d6c528c5d90c09039e413845d0a4210541f683eb121210ac0fa806f00da0d042d5860511de143c06782c10e2e264407383a88c0b11743028a50882b24243998415202a12ce2ec84b322ee13644f748f1958a23c41f78d60949b0fb447847dd88b606c41138491093613944b0924f0a5e0d2c1a483bf06ea0dc467990cd1ca6433c3ee9060916b0d0432b85ab0b5a22d45268ad500c23e2462988151cf52b567968c31102a398a45ac45b036212444b0924f0a5e0d241ba83711eba01847df452fa49e45ec0b7c34b096a10ca014c42b00520304036816f0a5e22d4569cff512123a6a567c5d903a20d0c302c3750c091dc61b981cd0ee20fec176804c916b2b1c6dd83410b5a16ac2cb890912ee2b342ec8629133e45b441a9119107645cc47c8a4f181e0ca40d782f30c1e0f643929227144e12441a18925086a04ec77b84d9116a17ea566c9091de125de000886f25d225da563d06112123b7a297c02908560304036816f0a5e2b145638acb98fa20547494ac99d42325440a476f87da137491385910afe1634475876f09592b1e2d6890906623a846008a1c958b3fcc561c9091d3112ce2ec83d9080602ec2ad84b28a5f14bc0b7434388a2267c41d8821229e18a40e885b902820d0c35c821b158617e2297c3410b5a16ac060894d0a5e2a5c55785d9106a12e447c821b158a0f6440b895d18052b16228899f1076208431485d905e602ec0d78343032216dc0cb86b90bf62b0e3838682955f3ad465c8814952f20944a8cc0309b9) (ReplayFast.packedGroup 6 0x5b43ef80550ea6183c60e437786ee0ee41a3492382720cc44ae8905924627f206bc065018226142cf897b14da294c53c8e65104a035c4824a7980ca04e41a0890912ee035c7394a6d80ca25ec09c895d1cca2ff41988817065229364c38e728edf04945268a5502761dba533c3f907d202022ddc4a707f2489a09dc5dd2545035e09c83410b5a16ac2ee83b1106a035c47c85bb02760d0a52fca5f1212209483e4a5f9d6230444378efa8edf29540148df302720d042d685ab018200a44ae876f1d623bec4ae8c11143929560148de6949b00a45198a4d0b3e380a526c90920f528ce77c859f1df926fe86a859f21a111869138a030b2e26fa1bcc37908c20d224dfc3eb146504960148125137e296c52689e71f3129360148069208e279e2ee8944937f04944f38a4d00ca27544ef89be949b00a44eb806c94373c744fec2251435279e092806900c200a44ee89df12123b0a4efc22514cd0b7e1d8924f0ff60b7c1a34125824a277c0348f9d1f3e257473e49df805241bc4e0d063123b25747584125824a00a42d6859f13fa279c55680290b5a167c03489df21aa34a411284dd149a4422092c91d1382049452a8faf12ba39fa52ac02914be04e41128a6d149a2952536c22512ba2ffc26e8a4d1d15297e523895d1d0e01947304125827200a47d68fc11f7e049403285091e3a3f2c11285db1435285e1d68612938301a401489c1142e297c6688a69102a3b0a52fc909044a3bb460884dd1df629362ec8a1a942f018403489f19ed6257473749c180d226764848ee0923b00a453e89fd142e08944ce8fc318d6137448e8a1a933b00a403490d11a421374291910692870fec513476b89d21daa498c0951339243e29b8512816702cc0fd476b8bc21daa3e8c4150fd502ae05584308ed71c2c8bd92d722651c661fb92268e1717842ca46138a1e0ea22dec22711f115262759176815308a403d80a903f50c4609a832702660cb4165c24d01350426440850f0b7900a62158029059601bc08485490bba1764188870b0c26019c3b589971599184e309806c8e170c442a485d90bba0424864899720c10c4638c854906221c2c2ec85dd0212019c3b5ceaf104a41ca38cc5490bb217740848a5886231c2c2a485dd02120b2c22e83108e1715242ec85dd02120b2c0378029085601b484d8613a156036c760454985961e5449881091bc912fe2cb86128623019c7df807f201e394c0ce894282130b2c22e806f005210ac3e885d90bb612fc084895d07da1af47878ec70eca14748e28067032e078474583110ed6250c7134311857a306c2cb8ea10e16050c785821b04262abc441826704be4ad438c805a8213176c2ec81090b4e1524772909f21c6270428e831113e1152608485db00de037c487854900ce14747418197034a250c70f41098bb617644fc8ee5213e438c4e081090a3a27c64f88e5693f3037c6b449f1832e250a4e0d09f00ce3f12487c06d121e42924a1c3bf01de27c41a5470b8cae3a844dc80951c4d0d160338f91068a48ac3368fea83a71c2c0e981bd03664c9c02d49318c0a0b2a46ac67b0dfd1f4616585b188ba12e21a2c45d0a5e216c4ad42cb8fa20b2c031806111aa00a41a285dd0bb242ac4128ec0868b16c42d180290596018c2d387d1150a018446a859712620d143f9894315163b04857882521564464314899f23ba293c410849109f70dc427d9226868b42b41a28fb692630b2c03185b10b4e00a422d89c08fa31f442ec88d512ba0b2c03185b100520d0449c8ec68fa323544ae82cb00c616c42d38029085615543e88ad0868b0ec427488050fea1fe488f917326da0d123e8d1dd22ee447c24884d906e20ea41ba83ad06890b2e01485b111aa0b2c06087d10bba17644988f6f104a39b2498c34112ba24e473947d1885600a42d888d50596030403685a70b4604e43e889f9149a209452f845b15163dbc8ee843d09223dcc498922694bf16c42d3802911aa0b2c3e891b91ee129367368a8b1ce927e64fc8a811ef525f614c88d08fa310ac01485b111aa0b2c060806d0682169c4ae89390ed625f425d8ae08ed706944688191029a1daa165c7d100ce0b2c51dcc2d0bba176478f84dd1e450b2e2d387d100ce3c9422d8943185a168c79084dd102e3c8c1ec82ca928727fc53647d19e361f442ee85d90bb6250c7a747d18b4e3d5c22d8f1b1cce44644ae9177106629b426c84e707621f447ac49ff8762105a46ac8d5137b018c6c04931930e4712332c70723f110be88f83471076453c21745b18cca0ec42ee85b10cea24c4031806713a924c6014893100c226fa498c029137916c62d88664816302c47d680631e391b0665288151d5119963608063005219946e648f192123b02332c8f112ba1b0403180291d5210ac1a086650b5a16ac47886c100c21dbc0318029126225740148c07143924c64ae8ec691e31b0403188d580522192259c4b30a0a13e428c46c188561b046c08665068216b42d58a530ede25747328e7317fa28723d3c3d905e51b066c0802911a9199601486650bba0ec4360806300c21e9c51d8a728f4f4e4453c46c18cca0ec42ee80290d8223c403386750f4e27fa478c6c10f4e29ea3f7c0671e2d1b0605886c114763c723eec0951c351996332806300521f743f788f108b6289c6b283ef1b9923c60318cdb215a)) (q (ReplayFast.packedGroup 6 0x193c221864506e2489c1ba83d9068e0d2430683b108ca44043939102885f192c25284fa88433f5403490f0877b1ccc2d385a321b10ee60cb80ce86fb177430241998bba0ec40cc43798bba27fa19ac5dd06630ec433a42cb894a0dc212dc1350b0e0c9c099832d0b1a312424282ca84b307d40364205886a461c1a340bb853207fa02accad09ba41f2020c45d0d7900a612c8041005201ac432404184b20814020805504b202ec24c405584b201545624259827601020fcc1f900d201ac73f41f99d0e019c76140f1a44e035e1ec83fc817711945d287ed0f16096a020c0f10b4e035c014806500d601a402081f9017627ec82290751d5e08a4232816d143e045c12c8e408177169c2d1806b00d20d044ae86c118063acc75b8e7d045224e440b8aaf07b2176416980bb13b63aea0fcce6512ba3cf2020c5a700ca01ac03490691d5a3cec83090431f3a11940208229143e38fa078c0d700aa3fcc5658ff481af00a4032806b03f20cc42d183b906fa0cd44da806b0682242406b8997132a3b1c4c380f0866b08a423280691212265c19a8e851de2287c2ec82591c410cd64ca89971212168c034834101e20f641de8a1f06f2265c484806500d206bc17983351c4d0de60328069182e0de471243bd9d122ffc2f28e8a86fb169c2d183411212265c7798c211e0a0df478543b98b460d04484899714a625ec5fe8e7306fb271c078437986520cd60d2858f11a10cc60fc802900d601a402a83350662195c23289a512123a541148a1f12610cc602a834106f20cc44848e9b18023a7c50e8ea086f301542d6859f0f7a2812198c33112ed0cd6014806500aa268a0fcc02900d6030c0fc820484b325f48a041f983f2265c2d380e708ca09642ec899f106a1e1412dc7cb015109664848ee4840b00a4032857483f3015456141d3907a16bc98641a79b0a018c6e741199cde018c76140f18b4601e6913836f074e131c2108394805300a4078807902320ec42ee81a703ea019c4f28fa108ca2e9489187e709b213b441984bf2101069e01480551fee17741d885a320f629548238eb102da41f4314899f12ea02ec8ab911f1076065c1ec91390bf2064c1b7829906ea4e540fe416d81b6209208cc909005235b2078ca55005203c407cc91d20dd03c652a8055005227cc2d18909132e3be46088eed143a3bea03cc055005227cc2d389d880ab01e4014805501e2019c03581390bba04643858a5e81e3019c031806b027201fc7e08f5f1caa03c4116846503f103c61d989bf0bba446c3ba87770f621f9c42089cd068d01e6014805500d6018c07c89f100f211941168657027201ac0b6806300d627c40fa806701e22574758806b18220d0450f85ab03a6388a03cc02900aa01e407c419b877e388a03cc06b00ce04e452f807902db3bb4688863d20dd01e62ec806b13b2018c1a0895d151a3ac46088a330652205c31481af07b21844421914f107601e471183bf033a10ba03cc81707d60ca40d981bd0b2e01e41d683a902da065c0d3818b0286016c10d825f042505b6033806b0a3a258a07cc05500d62952078cfc101e23a1a04accff24a101e640b83eb0bfa17e40cb870703262504102873d0daa146202ac09500f201540b680f9045a11940cd81f98766119a0cdc139033624246da419b8cae1f7207cc0f900ca01e46bf4199a22a1c2a0b6c16d00f237344ae8d6482db01e44324125a59e0cd207cc02900f2373a078c95d14d10256014807901290316232822d107102566e780691b2901e602a896100f203140788065018216f403c80f9012a2574412811f822e20d204ac2270cae04e47328465143e025470c40f98b7a1fb448480650cae03e41df873b069503e609c8657012a3532078c0c1027200a452f85d9005203c4758895d023241ba078c9091ad9031602a802913ae03144ee806913a903164b087890b7a21743f681390682195c2d585ad044e22c4232834b00fa01ec333840b077e0ef416a80f909820df203cc0290b7a21743f680c5121201e2062d06300ca15d4232895b174a0d2c83689db158d01e6113865702723ab47708c0b10de0194772889f11110156062813b00aa01e406280d70b5a04e4360895d0662301c50e8ec681af23c482240c580aa2192061c9091d7d01e65398055824a1dbc4a680d7044a01e402a80c501e2045c11280c2822f177452b40c38186045c6dd81198762445208bc7b5109617240a1825d032e06440d7920b07b2489c2528dc4818741cc1d880c281e3218453885d90762445408b859f198232f40784117996232d4078c2250f6a17244a7814304b609640cc819b0fb1031606088251d5e0ec42ee80c3a22a252202ac079024a1dbc4a680d7044a0194060813906821fac48489770f12493c3618639120a0de41bb80c50bb218a4061811700aa2712062c13913be296203cc1250ede253406b80c100f22a5c4b78aae80f32534092876f01ae019409c811700f1030e098811f037a0ca203cc7eb249e1e244ae822502721b0c19889230c720de41bb80c3015e028c02a80790bb2176c0628d031e1e17a42848abc8187257411280c101e205ac1a880c3023e18a44e241178f32249c12540f1929e453c4cf80c392ba35c202ac2251496045c08c80af014601ec03c846301e2030c0fc89690f8a1f0c0cb8199108a453c0c8894f035e) (q (ReplayFast.packedGroup 6 0x104c25a873b0faa1c5c61d44b5818212d2209c0d720e60e3e0b68eae81af0df401480011b76104c22d838f00c605447b88f6d01ae260a1c7c413071e00a422d8001085603043b8822b1bfa13ac3ec842f063e0c9c161801a8fb33734190863f00521dc46fe8df5054200043148b7f05a62c2c12b821b02d2062c0af4771805200142ce864315cd104e2ec87f3082637f421e838e8e2f01846314413805200148ef8dfa86fb0df4209451988ba1462209ca5108261ec225acdf70ee235aa209c4b51bed093e87f8d1d0fa9066612787d9018e0cd40cc8c891fea1f54810424f8332031c22e8379049d0cc660087d4849f408438b87b083330cc4127819908251f666bd80611b211f1673d80611cc51f0e89584e713d51ef632087aa8663031c3de85d906623a6a3dec5d9018e24241988ff48f63117451347ab8d8e1a123c9c3ed09ba489c2ce88eb0afe16349d847858c9a01b23abc64104921b1c3ab47779fae01847b9475da156019c7e8475b9fa601847b8473b9ede01847e8473389d61e4a36ac1a502bd1b0e47592268ceb116c3f946398d8e1aba2fcc5f900c61fba2fccf8700c23caa2decf2f00c6401a2bacf910aea23bc302457580ce402c22e8029000a143c2ce83a90c860eb481b8519845212da127ca51018d081e276839e82a300040bb816704060572063c151018e093c103427b8d0a09ec3404421870e18ea127c029000237fc5e8842f1b79081e6d680c7800200a4032806b0a32096421082070b7a15d40bb842f02ce05740ad875d063e1644196824f25ca031c13745bd80ca35ea2bac0651af914660028029040e01940d392a3084200a410380650002286461d842f1e791086103806502a2361a103c151040e176c2ec85dd005200142ce864f0886489c21082590bf1108601480050b3a193c87d902721fe10846dd4259800a0fb412c44998c962d2a210c17701a1081e2228206873b08a43ff4207840e01ac03484211b29081e0a88207254615d4951839c885f4b7c0bb815d11ba056a1fec92700590e760358029000217241ce930b1b750e7600290f904ba2dfc15f90fb165643da135c30904d50bae35986af05d6489a103c06b25462b4488f85191d36081c5bf825716a23fd2103d0270c9e12620a8c34102a217641ce82070daa24e47004207873a05442ee85d9040e291c87680c10c710e760a885d90bb6081c014800500ca069c8cf8c4f09ba3e020d3c5dd0bb6467c7b9417f9b3601846c24151840e0ff40d383fd02fe0e7401485bd02d616b41a081510eb61b0c700415182a2380427781c104ae1eaa0a8c5950ff62b4441d88210c5205446f9439d923a4a8c8374151805200041d8815082ff0ff47fb8c8d02fe137433a417f87fa081c51e8f8d1fee16543fd91ab0052001450c83b1073e0e74276902f07b216748ef836f244e190c8168375092205fc81543fd840e0ff403480651af20d042d6875b005216bc002919f00d601947aa8f8105424a945a5864b1efd0ff610383fd0e6601a4217873b0ee21dbe03292a31cd91cee0328d88885f01ac88c8a4f15a220840328029000218a421780d702ba059c0b289272611035e0b581d106ea0dbc06b8d828e67019401480051e7a0ec452d912909da467c7a4446386061d221fec065040e00a479783b1000a284c1ec8259a44e110c2ce420780520d04231825907fa081c2ed85d90daa24e48868fdb1a4a4d3c160850f0f7e01540de91cb13de0ea4097854107ad1b5664684dd2051081e1fe85ad06821d6c36a83fd08c6081c33a45bd800205740ad816702ca16f44938203060a1cea103c029040e1dbc7004207969600040ae85bd040e1cca3b7c16b0d851b56568911f07fa118c36a8eb087fb096423183fd0bb2177452e816d1dd91cbe3df81a50e5d1cf64b381fe81b73e8483e80db1d611cee668802c8bcb1a1c33f8291065d096612c84630e760d042f284dd127232322f2c029000a16742ec85db221a40a4692865116561efc85a91090bca397a39dc46304b22b4488f86d51ad91cce6688a1d21691b561f7836f06ea0d1c1d688e68d8707441ba836f17a2271a33ad029191a287212cc25908c600a400283fd0bb617742ce90f30ca2429a31ec0c1254618e6776877120dd0bee10682fb034609fa0a8cba302a10ff62318ad1223e0ff46f945e588ca08a450f425988c6030403782588b1f1a8422344638bca118c2c7860f80d600a4002859d0886489c1f683ef1d8d163e2f2806b005200142c785db0bba167432790b08b1f17942c78ad08bcb001401485e5233e118c22285db0b3a110c91383ed0bf30fbc7874445805200142ce8443088a0dc41d4837526f917960348029000a179421085db0bba16743278fd6884317242f28029254601a4002842104ba0afc9268fd28bcb172401480050b3a193c22186450bca176c2ee8d1d2206409c23282290f7e287c72e45e586e20dd42f485e504ba2dfc15f91028bd30ec464345e5a20a440415088988b9300a4002864b0b3916f60ae8ad702cd130638384c08b5f267c88f84fa8b1f447c1fe857580d6373228cc3fd200d118e4cf911f08c613ee0148b4b088611141b883a906ea4dfa231c629133e447c2ec9119149e2084217846287fb0ec41a38cff07f9118e23184988983086c34344bf832e063224cc02908cf00142ce44638bb2) (ReplayFast.packedGroup 6 0x1b021bbc0f90be605fc03c904500c63cf20bfc0791212046448480290f2203e40608079000a17cc0bf879306ee018c32686471ce639dc25d84178bb21fca1bbc0f900f217cc0bf8005005203043c989090f223b1c2ec84171d961fcc524855509d60dda20bc0f900f217cc0bf80290f2219044848555097105fe484817e87bf4a8c54443778c863b320bfcec100c639b207cc07901f2035e20b80d681f301e448480f181f2018c07840f99cce018473f40f180ce398203cc029000a167403c8065088603e4078817f1e8617642228f3c82ff006c01480050b3a01e407c864500ca07d44848e7302fe13ec3f6884d0ce505fe2ec876e81f300a4002859d00f2110c032825906e6069c2f48e6c80f305fc03c8377027603e21bbc377018207d40368029000a167400d890907be15bc77d85d90b6609745bf93551e02089c3218efc8b67242401480050b3a0d046088eff102e0ca432083d9035e0bcc77c875b153e1dea2b7c9091dd90f7e2ee83b1222a1c2c77d4377805200142ce81f502da3ac40d8c4ef03821f540b886ab0d52059431083df06e105fe01480050b3a01e400d817f00ca01a43258645147606c4792825384ba19ba0bfc07902fd093e134805a836306c403280691e4d06c67ef80611ef103661f7922680f3006c06c807904ba126c05b85f30a3606c4345842b03ea00a412780c1000a16743c9895d04a6190c78740b7893606c412e85d90fe645b421d859526aa44ec22b84530f1e45cc3a8924f043a10d427180c9016a04b405b8797250221c440e83770d89093e002859d0ade190c12790788adf41d40b890fc873700a43994311a6aa10ec22880c681b301e434581f50036036424d81b11f4e24240b887710bb216cc3f940d9805200142ce80790c86097424d813b062217643f9859522ae10ec9aa845122f6218c35c821b086a036434184d90eee21541d4431182760c4434f92cb12ba2542188c029000a167432180790936097434581f502e21c5c2ed92a50b2a455c8bd8863086a1bac34d41718faa05c4277407980f20cd4188839b062215ba399c0050f2515be4ae8d74873741dc4848ef480f30c4403c41db87121b442e7407980f224240ed431187360cd401480050b3a192400d831108b6089c513875909ca41e41f78eba86230e6c19a8029000a16743208649085607d457387330bb612e44ae864111ae11444ae80c10c82006c09c8029000a1e143c98311102e0ca41ec81af0eb63c2c179856e8eb70ca40de81b3102e0f841f587c48e672574789439b805200142ce86410c921ccc2ed839b0eb612e401480050b3a19044ae85b28f8b048c54f91cf00b602043cc88c68eb71a7c3ad845b0eb10e6e273839a8e671ccc22d87590df50e6e1d885dd07351dc67f480611ef91d6600d8607844e06c433984910c0d0b3e38382ce8e77495c34347339f0601847f747179fd601847c0439b840a0f641cd87f50ff2447c8b98347258a10d2102c36f244e0dd4248820487970f2c35746fb9f5601847a4469f9e7a01847cf46698436252a2d9c45b15aa12ea069c6c701a617540f892628b373dbc03190aa8b230efc98e45758aea413a2c6c5d90b0f11743f9457580ce3ea225ac50f09360ea41d68ce2882f018c0338f1883b739dc0308e8e818f1ae48a240799f5201847a3401b818e076c528801b018e076c3d883ed00f22b220edc1db0036257403c80c7082e12d42ba8e631d4a3a9c0318e950aff09745bf4575896a176400d80291696257403c80c70c8610ac3ac87f31d4912d600d895d00522d2c03c864d1d2a076c063801b00522d2c320800523be17644ae807908561d6475387331d45105e060842b005200143c98ac883b7105c2ec80c70c0a076a20bc01b018e076c3d883ed00f215d20edc01b00f2076a193d15710c6036218fc79902161a8404d41db92ba1f12099cc030f7e386203cc0c70036257409980791ac504d622d81da80f3257403c8005005210ac0608793026901e603c895d00c6357203cc42b005200041a08939169601e421792df02ee16442c6932302ce05742e8832704921a7c9564079864225740148b4b068224e400080c100f20f641f0831f035e06f403688e906f20df460b805a86fb068c8d0437985e635c218fc329032a0644394831f0b0e0b0c57181998df60ea2099c13300ce0de4014800508561e4c0cc87b086f3019c031832d985a20547304133865a1ec41f683ef0266294475a432d8266257473280611cf90c9e2178177064e19a40ae413382661ec41f6819987de04d65288d70826700a4000834112722d2c09a842f25be05dc18f8591065a4c8c0998166826b257409a80611abd04d66c38341127236245e18a1c8267174434f826e8037031c00d819881af3cdc0308f988037035c1be8029000a12d400d806323a2166a00dc01b0266018409a8bc30fa904d60308d8882670cd4215806d06f2114422d84170492367c3ea81350266026a20bcc730faa3fa200dc3b10bba001400d8061082e15fc595859b876217742d984e71b1d15fe22d8d8a803710ac01480010b3610bc96f81770b0e15fc0ad85130316006a2cdc42b00da0cd41d885dd082e116c6d08469032e25d46ce40bb84ae02ea25ac3b10bba0cd4002841708b63e9c59584b500c2166c7a444b58b363eaa209c49b0cfa4bd206bc0d706fa)))) (q (q (ReplayFast.packedGroup 6 0x130444390e11dd206fc8bb913b10a60d0a33ec16b02c517ae0bf84eb0cfa45da260c17f0542006c2ed84eb005217ac8bb9157106a114433e887b11f2190426086ee8d87006c2b884eb054218f40608029000a1b0c36288870c5e3ba2362c0050bd61db483246c382fe03042b8801b20d218bc773461989de1df40e08619032918be0df87290c5d19f6150801b085619f42e146a9a27202ba34fcb511442220c8ea467da1be177c89d88af20d118f612e896c8c5f1e045a8861985fa0b0a2f5c2a109d641ac51690668bcf15c4060842b14c1166e3268b4a8ae3001401491b50036166c2b880631ecd15c601485e7041a166c2f5806700363f2422e801b21c215c486645eb8b36018c00d8f670b3600a42f3820d003618bc2d8459b8bd600a42f3820d003607d430c80b10936018c0fa859b1ee612ac7c0459b924a45d42f185df0b35186603385eb0052179c106801b08ba18647df839b0fe518662f586190bcd083600284ef041a167230cc45d0036126c8ee860f1a163bac86782f90956438a307c5e30bbe33cc76f82f9219117ae00d81f50bd602c430c801b00c600a430788c28c3317ac00d8063087a3da2307c647169517ae413845d0856006c25780670936338c1d683a90ab61454350853716de338c2f585b08bcf179c00d80631e75179e00d906b0bce117400d849b086245cc83690610bc6455a2f3c01b20d6019c3078827085600a4002859d041e065403183410c8e122c22e801b095e179c30d86188c6314541d445e7893647742f38b6c8c5f43842ef90e88c33117400d906b0936477483385df20d9183e22e8ce306961fa48b9849b2122246c7d4410982124d3a303c49b064d1816274857122ee178c845439b8736178c7f544ab8bc212aa300c5630e8117a632086c705d5172627488130ffa449a214c429072916ce2f188348b5f05ac98941258bc604922b8c4e90bc245da2b7c49b08b619f492045558c5e18c4396872b0fbd14be12e849b0a3513ee2ef86f0864f177c19343118fe6097424d8310840b13641d6820489e3116c30344bb86fa23a402d44ab89d229221efd17b07bd110e000930a87bf21dc274882e849f1f2c05740cd80020c841be827f11d2093a057c1ff015e03321cdc5e10bbe3f5a169c45b0d79096622d86188363089c1bb417f88b613c2092c4e7105e4d6207cc5e309ce1eda06dc4eb095501e622d88ff14450156274907880830c54342403d8e921bf200dc01b02fe036c2d7860e803705fc00d891d00aa0014014817f23a201e401e80c1073611743d883ef0c0a10f42ec8f0e803705fc01e80c100f2006c0148005073601548e8804101f22d2c3d9914f0c8e20dc56885d9024901060bf8079003601043b280f882ff036c0bf81b100d604ec82241b182fe04ec83781b102fe01e408b86048363015409d803d005200148e881b121e6176c31e41b1800a00a402a91d100f21ec41fd85530c09015602a803c82ff05fc03580db027623c20bfc13b01b600a4002817f0362176c2ec859d21fe194485541b1803604ec06d80790c0a20d4853876503623bb2104c5630e8d06c65a88a21037e08240b581a7a70a06320bfc02907bd036e06d801b00f208940d38259000a00a406d919f003601e4112803d05a605fc0d88835068b176487f4259800a00a406d919f003601e4112803d04b2167447c84430c8a1fb40d8837106ea0d2423282d3220506c62ee81b083f311740b741b18fda1ff48f840db807a07d402ac07900de260201ec0db00d601a402a803d18ae13742d78fb481b7015406d803d12ba07e202ac01b00f2089401e8055034f23e43f684fa807b00f403580690856069c0fc89091f31069e01e806b00d210ac03c801b044a069c1a28271036232a40fd87c92272493c25d935522da177452e44bb832e006c09c8029000a16740c884430c8a489c1b885710c360dd454985f5068d0d162e4803c836309747d441a7803601e4112803d00d200a433983df0972283c7454055803601e411288f9034e283c06d80550079069e01e801b00f2089406d8673034e283c03781f500da05c44ae800500023494885832904ba06cc6818197033a064c72f92231191069e00d8079044a19cc42e803d00522d2c0fa80db000a477c32081b1141e0496884895b2219036e01e8079003604e401487b100820fb43b281a701b62d2c092904b00ce191c1a28fe8824b294403c40db807a069c03c80410eca1ec41f6845d003600a45a5852f01f2036c2ed85d9127642f432190ba81f300a45a5820d041e059c9c3819281b7181403c403d807a036c07c803d01b624240fc40f99f42019c82340db807a036c0928a5d20de176407c4125807a04946de44b9844a28845a8816b04ae1116398894e824b177407cc01b13fa01e206dc601007a00a41ef80da807b01e43d883d9007a03e41fd81250f2a01e21efc4ef0f2208340d8412594a21d7207cc45d024a3a140338ec0807b01e422e801b044a03e425b83ad077e0ec4020822500021e2c3b2807d028603b40cb803d1c810dde3398834834f01e4020817f80361eec03c40f980361f4403cc07901f2019403588b500f203e4032842b005200140d383de81f301e40bf89e5005203e41bb844500c6001406087930b3a47444ae864d041e1b0c0ca83d9035e39cc73c81271ced11161bb807902fe) (q (ReplayFast.packedGroup 6 0xa84275899b0e123bca2c6d00f02fe432a25bca7102fe3fd2130c59f0b1a257425b82608b1b13841304571818207d43178ee702fe3a622a8cff304db05fc834426b84d6384413584eb0542370413690c90676154448d880d10261e6c127455188b6221c87e426d84da154422d8b4b12ba190478545518542246c40987cb03fe095c0b381771696257456486410a9305fc785426d8a5a116c136452d8542246c4098ee50f9622bc0ff426d8a92437a135c26d08b609ac29690cf22060cec443452d8a5a2d2c4ae86411e2514b62a490e684d709b422d845109d60a842ef826b15ce146632087ab087a086c38381fd08871544377426b88b6110c248826b01b217a46b942cf867a001a135c26b0886124415084eb08b6114428c85df059e3b9a28cc451019a138432086c70f5610f435782e30e8e15dc39044e188b637b225bc45b1ae509ae22881f50886124425b86410d8e1eac35986af050a09aa25bc45b1b85110e2ef8a1084db09b41308dfd0886105e06081f503f218bc3b287cb136e3a9c61483290246105a221c8271d760fbc836426d888612dc270826d1bf913861368b4b0c8212d60fa80c10c5e0cf403d8eeb1cf2468c35e84b50d8509b6150891b04da204a25bc4b704c241e225bc261067a01ec3b684b709c225748d18e7889c3468c7b444b78bce41b44ae9001096b23e41138f12888745bc2184417900622da188c2a1015d0be6320895483f3204c3f681f885a3161417c420d84ae19f409f41c98b0a06fc3c08a2103220ae40bd85928333204c3f6816f88b605ba058c7f301073f2403390a280f7006c0cc81c900f6020c3ca80b0826b12d482140839f7e019c84d407b8392006c03d85dd1bc901ee03d81c900361e546f2407b8036066416886f100f600a41068083026a0c44362420d80360664378807b00520c4410641c9833201ec00d84170162209c0e4844300ce3f2425b8fc507ea3a0a25bc01b0b1a02c225ac0671f39110e00d8199016201ec7d684b52145105e03d801b085607d420b844300de209c036850f07520eb428c8ce30936072487286430211110e0cc807b003600a4002808323be04d459586c4826b006c0cc86f103ea00a409a8442882f01ec01480052432105c03d802901aa083220bc1f500f610ac037845d044a01b450b84b6841b066400d86f10ade1b120ccc41700f6006c014819909c208340e08ccb09de06540b282b9050e18d2270c07b0036410c15e8a071d59066600d841700f600a4002819908ba116c90c8894833314b424d84e10036105c03d8029000a2e3c1d6859d23a2427c75f84ab0f02066484d452d89c20b4420b807b0036428c15e87811dd1138616884170036410c835906700c612ac79d9061131e16c2249cccf0d31105e21580c103ea01b403d801b00520014000849305a2105c2b8845b0a5a006c270457180f6006c01480010b8607042b881950532104a2e1c01b005200047f9906b0e5e126c5058e3e882f10ac06081f500da124c168807b003600a40028001082e116c303852da432405c68085c3064214b43c04607a0ce41ac83485d90623190c1884417885603040fa806d0002105c2b88413053206543c081b3037a302c25d8e988ae3341480c88e9064222dc296c2b90975105e833841720d5138675685f301be4182249c07b005200148ef85710a5a006c27084928ae30014014921900f514b622d801b1bd9138600d856f044e23e440985e714464332249d06921ca104c14c87811dcd0b4603d81c98052035600291de80f701ec00d8df0819b09a40e4816880f701ec2b8801b10c901ee38b845d003601ec6f7825d09361fcc3748430815b0974303407b8e2e15c40668029000a01ec443806f085601b400d8ded0a320eb405682d101aa0efc6aa42d180363214168852d20290b4622e801b0bbe16c48bb84e7201d02b61d68ff301aa01f61df8e3e80f7117400d8225096e1cc433987eb10261fb42f38789135210c41a4807d00f6139c2708493081602b41684731844a117400d88f91026179c4d484e720c11cb60b486b10d66158c3d2472b9c6a018471746e99016204c42f87cb0d361ba497a470b84ba0c9a221d2d308861c2a38bc01b019a27d46cc463b8baa07c431d470b9f8601847b046f19f9201847b346c59f8e01847b246c38c5e3a9a30ccf0f0bc23bda2f3c7ed102605ba2c8c5d921150336066857100360304836862f1dd515263208b4a859f0b3c21ec6410d8e19fa066c0c10ae2006c06686190d86410a1a1c5db0e6d03362f384eb0ae2006c01485db068603347a69005213e2924851843d213a267c314883b0f6e45dc850845108d2092432081970e7510f600d8a49214600a43db91770eae4282066c3430ae21524150801b0bb613ac060842b00da18f436180cd0052001444390191a0a438423487bf032e164472c40cd803613ac150863d005210f422d80cc8d87006c27582a10c7a176c01487b722ee455c228913910f607f483486ef04361c1c343864120d5033680b8d01019a43922a4c2a1068613ac2b8801b0052001431e86c30a92221c80c844321b515261a1801b0bb600a4000854908b6405c86c8d01085d1b0e00d86c5003617ae21e84c188b641a21a1c01b0bb613ac2b88029000a0d0c52490a30f6e221c85043438036176c36185eb09d60a8431e8029000a) (ReplayFast.packedGroup 6 0x8c63258556841b169411841fb8c8a0c5a0fcc5dd254d06de42d8a0081fb03f4071417f96a228843c080b505fa475205bc50d0c4102a60db805a80f301e40548335016d04ce0e084ef02ca0a1c13783090859039e48786fe819b07c431f40b7816e24246b540c9850210b205bc3351b7502a62f98de500f302cc06480cd067a257403c80a9026635d405b8b2b02fd02de12e849b0a3635da03cc95d067a07e403c81fb08ba039c5fe87d5016d039e03d80e6816f02dc73941fb84ba126c35e84130862240c3b282991016064c42f81970b6a1a6203cc95d00f2305c3ea8f030a4202da0fcc95d00f2309478383290faa205c0d787a71e19033606480b303ea1a7c6b440c98166033419e80c912ba04cc05488870b4e05fe6008331143a2b22054c33d00f6001c215817f09861af43c587cb1aba02a46b9417f801e3582099c0791add032603c895d067a01ec6b780c903f2039c5fe83290faa293440b40e781ce2efc3ea40c9867a01ec3b287cb019226dc0d781c101ce2ff473987a7102d039e93c8d71105a353206ccd81001e36aa066c0b3016a35a2064c19503220a640cb820d03fd02d60df8585122a0332059cdb9014725746b140898b4610ba03cc0b50936097428d807901460cec04481f500f602cc064859f243235da064c07b03ea022403c80a3016602d424d825d067601ec6b984f117ca35848d18d5c816b022403c81f5014601ec6ba80b3867628840df8b5102ee05ec003826f06321c34183818d06b20112057c33d0ecd028e03c80a30936097428d8df1039235a2051c0891bdd01e603c808901460cec2cf9219015e126c12e851b1d76257483c84e9095618f447b908a815f167c19d921921223ae44ae80e720ed028e0448079015e126c12e851b04ba07d4138842b095e126c452876720d901e603c8dc308b607d404482710b5a10ac6e2849b04ba15bc2098be508622e3c405880910261e3488f87cb069207ec205821f01460dd4060837106de0f042b080b5095a03242c084c50a262b7a051c95d1d26168c1df813280f3370c22d808900f241ac209829920c23ab42558a0720cd01e603c80891b8610ac257845b03ea09c40608341015e126c12e8413171e2b7414c83ad0d420ea4242850509a24c8448880a3139502be044906a80f302bc04480d9016601e421581f50caa36ec5a5895d0b46105c75340d9811202cc0bf856f212102ce044908d0936097428d908e815f02bc04480d9151602ca057c089085607d432a80af1696168c6d540d9a1ca14bc87340b384d6433a057c26d20d9022606c80af0c9202242cf84e90bba4b8c3e087f908a244e48b987ab10ee086c05940d981120cd40448a8b1bd902be04480d9015e093c0738db31aee05dc510424f86761db407384f11c25039e27482a10bc617243d0824e815f0364044825b09d201e46e1859f0c820984228845d0f56039c7a48249200101e6274845b144601e4406881306ea1e6c3e59121015e178c14c8605140e3aea188d1cf0b02044a12dc4e904b6370c130845101ce371a130c59f09ca371a12dc17f1b8d036604480d909d216b412d83bd1bda1904130845108ba1eac073901b04923da2073c5e301cd09862728df084b713a4511880d10261e6c3e583111be1039e2cf82a10a31036604480d9018207d43178d6881b30364834859f09d2039c228906d0542178c28c40e789ca41b206cc17f20d9022604480d901ce096c3f885a315a5096e6dd84f10fe2167c57240e7811203646f24003800610ba066ca21037e033431a40d981ce03642d1895d1ac225742cf85a30c9207d4215834104c2048c54f837308ba116c12d881706520fac1f081b3037a020402d84f90d1a0abc4e143738fae35ca130c95d0b3e10ac46b87d71d6d039e19e876701b2168c130837308b6039a1b9c26101ce1f5c5614261898241a43eb8ff281b30cf48ef408984c2036425b85a30b3e12d42cf85a301120fb41b9922706de17142df81670d5a187a044d0e72036116c11388f91dd6204c1fa8089086512de06c82611bfa0cf43b68df107da13841b9c52d07da030421591cb074e23ac26c83ad06da10cc1ba91811011036613080d90b46167c1b9858d0b6215221b9c59f0b460dcc1f684b706de489c2e2849102ce095c28d43738ae2154206cc26101b20dcc32087910b8513963638641054213ac48d84e5101a204c10d91bb0f960be40ff870704ae1a4437645c3854213ac83085c308a2183c28c45c38542246c4098edf0f961cf21b9c26b06e616c62e182a11236204c3e5888b03fd0dce27590751d5e0fec1b9836f092219e22a4c54908b641d22a4c943082d09ae865858d08b6139410d82291eba02fc0bb906081b30cf4443826b07da0364270c79106de489c35586a702ce172c30f40d98856030406c8d62896f10ac06080d9082f3a4c0bf8eb684d717ac2b88177222e1384272821b1dce02fc1148e6a84c30984135859f0b46105c25ad1030ad6409a20bc59f0b46030421584b7096a036420b845b1e2512d6873845b082f105c25a44b7818210ac25b8ebb01b30fbc47580d88a5b116c84744b7a1ce15ac80d426184d6168c2d68261096e29bc0bf9020896f167c2d185ad1b8212dc4ae8549159112de296845b0fc1098613585a30b5a177c13084b70b3e03040fa862f0b62170e22d8ae68b63))) (q (ReplayFast.packedGroup 6 0x1a02001c5a300061672128c2512465215600d91fc8867117c21981b7901245ec8a781b6909f0af4425c217109e08623d7d21b244a0e142b0884a85b703ac07282db0f5d214e35d9332909f0a140ca8193110600b21a4c00f06911ea63d480a90321212e0088365240e106423e484386de0dc420c83668f6f01143db804c8d130efc0ce86888c17039430580e890730efc0ce938e8fc7143c3f148258b2e142c412844e905f13dc950410f88ee4c6204cc10f013103260e080c909dd20962cb850b085e113230bc5970c2e113a3acd22714061d6240ec509089908062cb820111a920660c2842f0aad205e0338217139200b240ac651246214ac246481183ca23820f8c1f1050e016a406c73f0c410ad615a870506120862201c58909920dc4201480b8ab61002401c2c305fe064238fc71f05ce213a3ffc5a50c8a4a7a3fec30d0e891fc63f88071003e006446747f180ea22f400e89648fdf11bc3f687eb0b0215dc1b587ef253e192c25847ef88de1fac3f6836b0b0616042d083928fdb0d8c1b080010b2e11323f5c4470892165c93b42958b4245c44c68295241e486a263c4c701011fa6515934e8fcf0b643f0c2b900b51f7632284791469135e1c68af480ef221c3a2407180e223f40398a3e80e301dc0388900852f0a5c26b91ce8057109401547d985ae0bfc02d47d782be05741088593912e164a2f5d13922e621ec0fe84330cbe1bba2b8c01302ca059c2b885eb0fab0c141fe4719a556216404084a10e311f1e23580808f8b25649a7850f058204ba3e0c32100b60ade15b87708d571d840d183210b0a1aac02d47bf87921d6a3dbc41f0c5d106e269841b01011ece25392268f6336d46e182271b491eb621b868687cf0f9c04045658aca089411690b88acb3dec1138f528263019400884770261157e2af856503091eae15d82188a430ab429040a18c5202848d542e98a8a0ba408847a788320e2c1b247a586460a3408947a189ce44ca098c13108950f0610c82150e1a0b5c02d413182620f021fec13107f902a609880a886fb04c41be447d826211f2262c1310989079e09881e6885f04c4217452b826214aa2dac1310b691436098850c8b1b04c42c640038262000a25dc13109750bee09882fa811304c4044479782621f523c9c1310f7d1e3e09888108f1b04c4533478582622a62259c131096511860988460892f04c424b44dd826213723bdc131141909fe098827e8eef04c451c422f826208ba1bfc13106fd06a609881a8880b04c42024771826222da3b7c13113a10d9e09883668c6b04c431a45938262164a1ddc13107750ed609883b48ec304c43e3439182620e423aec131102d0ca609883288eb704c440c402d826200b208ec1310239046e098811a81ef04c407b40f5826203d23acc1312451037609880dc810304c4040405b8262016a2e3c45b0b8d185e09892270ab6280c22585110c2d1d5e2f184e700a500ae0158a148ea317848db473d86721694443469d8d3a12b2304c5a90c111cee327844686b700041ad473789ce257a399c65308f2090434344a98bc612a2398c5dd11511c5e03182ce826304c45df47158ca20af410c4137857a0b12098c137026215f45e44713875a0a8a03ac95311da01d44ab4445844a11121adc35b08991bc614c83428ddb0cec8e846e98c92223236ec029000d11f623e848101011b1632682148d870a540c3c1e9030d1af616482cd070a21a42b846b78c8e4b6a29dc53b09111ab60ba81668d5705d411985708d4f1584256450d801e168c35341df847e169c0ef43018ca601ac180850c8d4f02fc2c9815e8d3f099c44d82308d331c7c39184f50a7a155a267c6dd065e133c225469182ce078c0b4468f837605940f886228d1b1c7c46285c50e4119f631083f70e8919e63a487630ac60612268c4cb09a2112a297c64d0d6214bc26488688c5f07bc02f4149828a052434344c5898a14f40404487890e49fc244460f8556101a303c4e909ce3f2a302c2fd04e517ae2d4815a8bcf06940c64093840201ac2ab809301d1172617087ac8b8b11c424a45c3851222fa2dac28510cd06e60dc91888b17117c2c5915a8a570a1428e852b2389044e04b809d0a7e044a0e2c16d000d029e3238216814b029405340a9838a02a22d8c7130c41048613281208b1b28c42014585856206f40ca45718026236a2b7d053077e39022b6c00102bd015602a90811f4213b4837405580aa13ac2738f9e80ab01547d545578ca601ac226442f8d4210ba2a8c41d0c364c8a1d1c5350746145a2a4c5350a2d14be32682670d6d14b61628a3704e914864d880e28a333e543938f9083d707ac82a905b08be3ce20f5c1eb25ce3cfa0f5c46508ba41fa013c1eb004e06b2289c06701c61436183821889cb068c0c944e1808a278c02444c18ca61c5225bc64d0ca21d0a25ac2bb031912ae15882bd0e891256322844c83cf0c140f3805a887b191423a844a885f131424a44178696067492943c18782481a209c3b3073d0fd6142828b0d010f5e43b91cd10090f061b4868f08990ef60b5880687371584200437da40e0d94262876086e70e1c97085ce821304244ac43498492450a19ac9ef0a860f5a198c3bf0ad90c5e02180ea85f30e5c1cd426d867a467a001c5a3000509ae2cf82f884c3167c21e425b801e0df2127c33f233d) (q (ReplayFast.packedGroup 6 0xbcc78543bd825a047c43a85a50b422424782412d823e1e5c09688750b4224d4704412d823e089c09683bd07bb176404ac99f26aa208412b816902ce06bc0b5809505e5082e43a85970002225c3ae83eb0f3a1e141d4836307060dac27c80e10796082c04d413d8d76126c12e8493248104b608f89090259047e09e82271b720f7447c80a3023d0f766dc84dd07be0444032813d044e001400081c507ba1ed43e487da87bb3ac41ee8eae87bf04440308d9287bb17741ef431382523542174c8750b4236fa15cc8750b422a5209ec8750b4a370a096c7971dca21d42d2812d044e3b9a096c5d910ea1694773883526aa45343b282570532059c0c9816b0279044608882b8821b0dac086856107a904460fa88750b4a0444484884c82231e1c1de410d90ea00041b1836f06e2246421c84870d4206aa039cab512d601cc485402790ea16a401482e907ba2ad45608aa7121614a43a785f7025a12f452082e5004e04440868a2911a6005c3f78abd081e0c4c55843dd90ea16a401487530c5a18ac29185f107ba2a8c48382e5004e14a409684bd0222043451488cf002e1fbc5528aa10a961dfa291c75305d22adc555890d0bea149c09684bd148a0b94088810d1452005c3f78abf15660c4e2a588010625136e26d88df06dd0ef63cb89091ae1077622f92430cce12441b8834f06a607721c7c8751506490c26c849107520d3c1b842f784ae0ef217acf6f1ec6257473942b99afa0ae411282f505ee148c55742f7822e251217ac96f20cd0ae611288750b4a16841c7906920ca1f3c3dd885d11ee418c0348f9d057241ac12e92eb1a0617b44a242b9844a21d42d290690f7621742d090650f9e23dc83181f50572198c35c82f50f0641b217ac8750b4a168439f82f508821ba440f85410b061fbc41e42b990ea169483485970e0e1c24836873f0dd21bfc22082b905ea26b417b48f788be2a0c26c91e30cce41ac38387090dd241b21c7c9e709ba0e3a43ac8f710e923fe22f830291ef00a44848db6908f065c4238d96916f176476b48758052359a181c5d9133e4774410849106e2489c1ba83d9060649423c3c673141d02ae9d687b522f6117c055878690cf0a6442f8874908f033c6f148038bba4b623a3c26904fd18ee44887468b9f027404d8061108d15b631d85ce835b0cac19181ad0a5f200c0c944d389e6020216bc6bb26ba2bca0f2c2d7043100d60f081e5006901de19e807688cb195c232440389a6100a289c1a310cd01d6005856c80e301c403a40518bc6014220dc2670a5d0fb61f6841a85670acc28944bb801e12ea438c59f11ed1c8e030872290b7019c45b46398c8218e23ffc4750ffd20762cf885a8f5f193c40e47ab8b421eba2d8c0670f55156e0d985b08747156c1d144e5854e13920a8c5a302a1076e2cf81da8f7b167c3de46f585ba1bd2434c64b10e114d629a8868904b01a441244bb864212ea47ec6c70c82167c33f82e30f7923de0bd86d30ba10ad619c9184807b194415a803c91e300043d34425884a4c42476ce6500c63aa2475c41d0801127e24f808088cb22c422f846521252386835849b20c5158e41085b888c7158c23148dd8e06157437f46b185fe00b227cc55b09f20f8404043bb9132140c04043b58eb60f0c1e383bb076a472a118c23104ce1ac246dc1370a5619c240bc2bb267a205c0c9472389ee11cc224426984d2098c02d458f846e08ec02d454585d2151405e872286fb00041be837088370cf432584a50b3a11841e5841b09e6163a20dc4a507d6106c1b848d7876e25d246ad24f22f60962463c5d9133e18a48d748c38762171a45fc24922bd22f6033864d0576212a45ac57b116922de15d821090f3064c38085411a0d1e9e1c287a68e270dd43894047808e21e40244633861618ca45ac3f1107922c67a88f5708b63d2a457c5410e411bd637a88c491530f0c04048a580d20044167489f88ea125244bc3e124651b0e124846906921b0c34246b3842a1ac616b82c48607316c17942098d661ac4181820885af0b5c3868691112d226e2d081309133113c226846f894211bc04047f9a76a478a1bdc45f045a0dea3cec3c707860fac1c88a9b01011aa61d087f90f3a1aa244bc92700b51eb632286f50f5922561c08080911b0f941d347a78b420dc41b787a70b420df2353c3710d4e0dba442c56900862212445c64f02610d6e2d284750c8a0d841ad920690ef142c22447a18bc61e821f3c3f707cd21ce20f8872890b14fc24247d5848224aa3dcc5970ec7059c0ae81650faa056a216c6ad047a085c10a809f06420232184c5590a2d072e0e5842d061205a23a1c33b23451cbe6b68d6500f2357a36ec17504c6058a2b6c72f0b321b7225bc1c10ec60c3425b86ad10ee1d1c10487430af2099c3dc92f90dbe169c11f856d0d6d21de15e830d0d5a070425b876310ee08e4190805a90ef084c10b816110ed1d8e18686ad03c2016c173818b005a12dc10982670ec61c0c3a146ad84be1ab2444c233005921de000930e84171cf4904820a909f19444274871800221be2528533889e112c9138a030ab614cc48c80808b6b0b5c2da48698ab610640404867833e224402d45d589a61b6a210c5d508421742430c1e306560c7431a437d8ac20df2165c3850595034e363859f0c820f2c1b580d290b71b1c32087bd0a7a) (ReplayFast.packedGroup 6 0x17642d285a10b2e24a4314886b235645ec422811904ae098c08886df086a1244913893f0d5d04660b3816902d606bc1ef41118052009c2ec88750b42169449491ab108a267c41d86290b52165c89d8299022240f4373804b0bf5044626c86290bb21c0c38287070e4a231c30683ad07320ea481140c383ea009c05885d900fe21d42d285a10b52165c08c80c3207621ac12e8327235644ec8bd88672079030e43a85a90b42009c0fa807f0162046408880c28233124424d9227206a0f644d783bc8223009c058807f10ea16842d4825704ba059c81a816b07ba18a44cf83030cba158a061c0270162176403f88750b4216a45f280c3206a327464f8f3507ba18a4435899f06060184111821f0cba197c89d917b104220ec22c84551f2a17ec463829d086a16e42db84e303ae102c3ef40c38fe610ec32e9354816321d42d4802700fe24247504039804e21d42d480391d4101fe43a80270b52369201cc95d2041009e0138039137a009c088807f208502ae1f8808080ff009c08880c28073009c43a85a51bda009c088803900fe02ac3cb9043004e01ac83140aba1a601ac84f407f807208b408c80b1018201bc01388750b4a168421580ab00da05ac03f816704be099c10186d9095e1e5c87086bb09362aea03fc06f018210ac036845f045a009c43a85a920ce04a43c5915b00fd04a6409885d11ed00e601388750b5204a401c812d00ff01fc71f412d80d608b4058802713721ed43c4915b08be418a01cc0390253009c08880c3004e01ac4ce85d9045a009c43a85a908be02ac92a87f302d606740b3807f04ce396208cc027022221d42d285a121b2427403590d108be02ac0b581190bb21fcc86d897320c9046643a80270b42435c3cb90648163009c08880b100ce030c09a40b18222009c43a85a51f8e3eb40358fc108be04640b581350f2e059c7e282670bb202c208ccfad00d602ac7e0410d83de1382078c0f1021a298c32f8a74821b197432d8a6481e329145218659147d039e95b85a1244e0dbc1c181d2804f009c070c797000200140e28d6280e3165c8e282bd0c3a039c382402781c201c401388750b42136c08885a50b5203c406b806f1b26019c825904d005e1764314845f045a2ad48ee8353258503c60388027022203c4825876b0d824112078c0271b8221d42d2802700e203c40868063018210ac3b5899f1e7a453c219922b0cda0152086d0890ed641d2078c02710ea16944ae8eb7004e257408888ed004e257401b887500e210ac000806304a208b4038845f004e21d4078834f06e212440db843081e31d741f5895d018210ac00083a909b2145429c858b0625038601382e880e301c403580271b7902861c18a9a80e3009c01cc1111b6900de43a85a50b52165c03191c50a3a0af40f081cf06320c6c1828a24804f21d42d285970b5217bc19481b3037a00dc08f871f1212009c2d084db022200e40968efb1df20464780822d11c500e643a85a50b2e16a42f78329036606f401b811f0e3e009c000806304a2242407880390eba0fac3c2863b0eba0f641cb81af10ea168426d85a500e2038405082f3057103861798f04814308b422f838f156a4d3455c407190ea169417a827700e23c3a01cc0c110ea16941158039014209dc787822d0e1213ac55f40a18ed621d42d285a11de623fc77740718e1213ac1bd40399ce61dac7364037804e03c4060890910ea00e401b834f07020e0c03881111d8e1764761811125b23b02042c293117101ce2ec80a080e3242419481bd036621d42d485a50bde1684000875d04160ea437184f901c2016c09481ac806f00e401380f101820ca40de81b310ea16a42d285ef0b42165c000837106de158401b889704161e1437186a711020d8c02d858107921e3c95981ac806f242419480f1004e00e41b8800110ea0dbc2b083d506c621cc042803700e20f64088919b1d8101c608888750b4201c403990b51c96429c0ce88d680e713a47604071a16613a48544039804e2604078402781e2030419481bd036621d40358065004e225c3ae83ed02a6242443a85a10b52000402e86e300b606b41e48038804f019403580f1065206f443a85a90b4a17bc48485a109b60444086922706de48cc4d384a1088210e424e834f10221b8c3a4808100e21c7c2a3884d10ea043403580c10b42136c6e8859700ca21d41b79227088227dc1a78439004d01c62cb806513ee01ac21580c1022221d42d285a100021bf43828545031604a40388a7f0aca1fc472640719afe01c40ce8e4f0c520674039822d1ca104360328875021a0dc4501834f06a6202c3f5415390ea16943ae83ed0a12054c44083c7103d04b643a85a51df9047e28e82bd0426097c13392b500b61c6c68340f190ea24242d084db0222047c09680f11d8e24240888e7f10ea16a42d285ef00d208b40888875133e21ac411917b03ba373a078c909022203c21efc2f319fe0742096c909022203c443a85a90b4a17bc08f85a109b604b4116806b00ce21d44cf886b104645ec0ee8d9a825b019c4848e8a823f044443a85a51b42019c6e94111825a044408f88750b4a01846d0411f825a21d42d2811f1bd90ef60b4893703120c74137411f823e04443cb8909025a019443a85a5077a3bf4785876b1bf10ef608f8329035e1e5c48488750b4a0ef4096875d07b2))))) (q (q (q (ReplayFast.packedGroup 6 0x199a130c4a50bd108363bd867e83f7192c2d08475041a23f4130838d071622bc0fd929f0a6e1302104c64d04120862135c01b09c5080619f86710402152a105c3b10bba0b1c228820b24b21c1c10d826a887b14ac38a4439a26e0da21fbc06b0611083623a835b041a0d842ac854887470e142d0847507ee48941d18360861311d421e889f08aa0c2204ec65123a2009c04e4071887201c22b3c7a107b24b549ad45658766445225fc299097d158e322801b03f1157e1d9912925fa2b82295c52b000a4742295c651057a14ac10b455d88a213642ab45238a460dc22a5c715004e47422a2c13b13f5129e0b4864d096e244a151c8430545047e19c811e84d31b1c32085a1243615141b98123094e05e4134877b11f9151e04284d48a8b48940b285511319030e8f280c2823f047c8da426984d2016c45081688a771934133818e8a6b05940b381af04ae049c5dd83268a6305ac0b28167035e095c35f45298b52190412484830f7a1b0a244c0130906173c5e941fb891208340fd86390aba046a125c8fd04961ef2038c48903f601c429a922688731294250849d0b4a11d422a84390101149e8eb805a8a4712f41b745158ca61aca27cc4a5090913ce00987a689c7192c43744d38b3e1e42266c4f50b89131e02d817904e513062ac84c683db07b431044bd893a1e32257c5670e8112ae2b08080881725d438981d087c7094412740ab87c602aa07bc5a508ea07ec07b836087cb0a840fe403787ca00da1bdc40b06f51216329806b0a6503d61d380f50751102e2358383081614441b0437b912e121418d83eb06f5127e329806b1095124e13c872105c62e5a03bc89100ed122623a8645088d121e22784490c8a224a1d2c3a5094212741ee83e106d611bc18d87ec874b48cc250849d07ba0e92242c897074b0c6c1d2403980720034167446380160b3a22cc58500b511562d286450bca150429b87fe889b160c2c484890871110638184630df910e61c08361083248ca219d2b308c64a62216c4a7093d108e1c285a10ad9103e44b84c90102158425392250dad102e0008027240d0fde1c2835a871f13741c743f3945606521efc04700be4c4418e92f287bb0f1c45443c1874e13e41d44399874e0ea41f0831a871f1294231437b8fde020204ec2bd0432085c5f8825701390d8e2d4824e86ab0a643af43538c9604c21a7c5cf02bd0d161df8346819b172c06643378aba22d218dc4ff09a50c4e41e87fd0e8a188c18e842286070c1417e831d06320d520b9c17302ea016a17ac3851a1d0ba642992c5185d0b1e3de866904c10ae6323823f03be1adc10b87bd0da61812095c241014d007e09585310fed0076903853b06c9006600c88c1003a262200cc019003e2362155c651058a08045f8429d8ca60cec073859c851317742ed83448387009c2cb8754836b1a842668080805b06d40e1802d0fb2064a142c55f137503760138597054e0372140c1b3054e016a13bc72700e5098e007842c84a3009c30b422b86320952111c4ff09e61f1c163409d8e4a044204bc09d012e246424241d7804e075a10fc0270b2e11342cf82170dea06da061c58f0185082e2ee8ba5076231c203fc06b06320c94155807e83e301ac34c82e30c1d07be14081ee8377016c34781bb02ca07c433e420384ce13ba0f7c849244d024e2ab8069058a09d407480930b91079646a859483bb257471241d7894a185a0e9c0270b2e23d440b41b780d6194c22584c10d060a2c35284ce810f126c043418f83ca08520b6c28d0fb1054e1738a2a821b0c740864135804e165c144828f042904b62d3924c8253009c2cb8267095603760c780dd042d047e13380e682231aec34b40e78d22009c2cb83c1124e0852061c60f066e02c612f805a80ff194410c8703042e0b8c142805a8073009c3bb403787e60202014c0a1004e00041b787b30722020458e83a4804f009c43a85a900fe02c401b8029007216f44ae8e95016201fc0138037005221d42d480390b7a25740318e62807300e443a85a900fe009c01b80290bf202c40618063238e1dac79940c3807221d42d4807f004e00dc01485f90162402c795876b00ca402201cc8750b5201fc0138037005217e405884dd0b7a00e479580651006402201cc07f004e00dc01488750b5202c426e85bd0bf24b648e34037816201fc01388750b52177401b84dd007201ac80340378bba1764058807f004e21d42d285a90b2e23bc805902112ba471401b81b30b0a17bc08f40398bba176c058807f004e21d42d484dd200e409c03380388053009c43a85a90052030c0338d908187009c43a85a900fe369a014c07f004e21d42d480291b4d01c61c187108053009c014806b10ea16a46d6403981ce0fdc03840298162030c1cb84dd12ba02c401388750b4a16842d4802900723a8c4cc88ff1d25030e058802710ea16942d48db1004e21d42d085a91b5e4b6474d8ff5039a23fc81040b190ea16a40138daa80ff009c43a85a900fe3fcc03f88750b52009c561407f80fe05b46b1879700ff21d42d285a9004e36c4058812d018601fc43a80270b520444094806513c104a601388750b52268403f411184520f72061c07f0162030c0888129025b009c43a85a10b5236ba094c87500020f74314899f0606197432f882108a216dc3f288c6822321d40508029004e) (q (ReplayFast.packedGroup 6 0xcfc03484e30f2e001c45180910a66124425081c50a2a1ae40728ea71d4a1044750409180d2138c42c809081cb01a42718859020202462cb8645084e0dcc19f8069000e07142508503244e15a4224848701220392080c06909c6228c19f80070f2e21641cb853309420a240e283870a2a0dbc213829707b210741ea841f0b3e1b4c2e9816b0202136421b83a10fea453c0a0813f0436065c343829b013600ec00a4101867e01a40038495017a182c00a829f0202016c38681bd031907161fd8081038a005228ac38706de107419485d7037a18cc0bd852100b5038e28c80e31b7d0b862d88817060a4cf2115c071045614b2071c65300d60cfc271851501c6037606e859c81c701ac28a8257090a138c2488f091e0e0c9c781408f8ca601ac19f82bb091a074c91f8a7701c610dc14d82e1011e179412a45199ac601ac271851503de14dc035851510b2138c242865308aa109c28c45379aee01ac28a8257090a12442718d71064e35d2262c537098a155a28cc51906d6156430d92b08ab3059431085c10f2114661b7861f0b7e1e421ddc3bb09ee22621fdc33f251a01a404084f707f5109e36d92ad2649071e03481c687f7001c901860a838f13dc2e240f7a436489425081ab07aa100420e80f7052907160348577020613dc3054049867607141fd8d0f038e188c0248191084e008c50a41338bba04ca1f4c3e924651416365868488cf009c23344d3804e093a214c4290942011a099c13322ed0ee61dc801c89834b6400e44a98b561bb2232c8b108ca117485b438b89420e2a251c19722a9111e2f0855e888b17646fb4439a3be37ba219cef9111639c2207c7671ae50ffe49080ea81ab009c06a43f7817a1f7410f812b04821eb21f1c64f24110aae15582748403193c10043dd883a0ffa1e0c3ad24790ef62c086a6871f16841b0437d845a162a1a9c02702e10c364d581f28067184c3f18033019d0c2628782c1269e033c0a987c5061a1c02166c1f3067a1d9c16641fb804e0df20f9c1fb07ba0f0202bc057034207ca17cc065092d0b362c4858109ba108c207921a84a700241674209804e213a101c37525dd07ee1f581f18a0a472a0bcc4a31126111a0b8c7af0e6a193c28480f3094205c201ec26d004e1cd4250850901e61ebc19e803d0cd607c209bc13704d905c6219853d0e060e3c37e4137804e125a099c4510871032612e887e813b01ac39980bd02560b74462401d9b2600740868d5e803b007404e8d930982032409984d31d0504ce2d0826924361eac3d39225089a003421687970a8a06aa04ec01d098216846c980c9013a27ec16581fb06a617747c48e8314422d440b58257088a19bc792401d8982364c064809d13f604dc0b8801d04063eb200ec1710b423eb432682670e5a04cc36682670a76059c0008063059a00720b8d21b244a047c24883d91f7212a47d841378982364c064809d059605e47d641338c8216f2064c09d1b2627ec0648171026608247e481f5026e0fda104c09d026605c41048d92826705c4064809d0982364c1298f891f9207d409989fb05f216e4184806514350b5e0df83bc84a705c4064809d0982364c4fd83a305ae033417c85b7074627ec17c82531b410b5e7cb8f951f1e3e4c2f191ab1052217c12e82d7022205ac068851882e303240fa809d1b2627ec1f185591f9205c41fbc2f907ed15661f18fc90ab20f8c2608d93019207d404e817113f60be42be89fb05f216e68ab913924823f1a2bec9fd0c8a226c78e455987c63e22269c1f502fd0f8e2608d93013a0f8a1fbc5b91f8103266cc85591b26043473f8d93013a0324104c0cd021a3a3c4fd82f91d22082474340c99b26130404e89fb07ee121414e849104ae17740648da11b46134c1938c2f1fcd043651081bf021915666c984c1013a0f8c2ac8e8285231b6c9568291042915666c984c1013a0f8c5108b5102f63eb40df82650c6915165108b5107d218bc176857c87c71e5c912921b0ac2242429184010746496a04ec4c11b2602744fd809507c60ce48ef80b5004e15647d68c590bba172a04ec09507c613046c989fb0bba27ec04e8c590a8902767d682bd243e1e042ee809c812b0f8c2608d9313f6172408f86492412264c2ee890918b23a246ca8e8d044e025474545c99b2613041f189fb0bba316448485230b92172e0d88e8c8b93242473f809d98b20ce47468e89013a3a3a291c2952436489420e85610f2e10021f1cd9307c602d473d43e3898227ec2e58f891f1e3e542e481f518b23e4c2ee8523054a12441f18f8c8b97364c0e48e7a8b9331647c983391f0e487c7c785dd013916f6363872c8b73181c52443a3874601c22dbcfed044e0ddc7ca44c189823662162ca2d15a20a648a781a68413139c524417980d6099c34f8203058a082415886cf00b60a040bc889c8ab3099c38a40cd8192034427781c106e203340f786208a9315f40df8933144115160d88fc681bb099412f81c101a203740dd420189ea4a8209bc1c1077904a612780270c9e0af4338813723ca0804061867b0cf206cc094452b87ce1a3a10fc24108f2087a17bc0d105ee13ba291cf8f1f2619847c3405980b2011a086c10d0311134e7f08c2f1fd113062a28d9688eb008c153818c88ab1914269412991ba04a406843af86761d9a1c5c081070e148a163cba5075e) (ReplayFast.packedGroup 6 0x6c473b8f11017a1f743c7849d073106d612e83f30bbe0c9c9aa913b0922089c150800106e2489c2998a0307d619140da88771d190fce00084971d761d741f083eb029619141f68f128097046c0488eaf012221a477a83f300963bda1f9c09110d2093c2ec8ef504ba27f489d81b11cda0a6477980090326167c37183f287cf0ca41f3875c87db17640d843e7835e0f64093436d8c16150c2c68081093a112218ac8250f21052e299849d0732052c040404b8bbe4a9429a8835053205ac3b2804b027d046e18a83fb00363aaa079c4a50c9603cc1f6844b09fe0e9c1b6931f02350c561f383150811103e2ea85d088130b3c00d8ebc87f70b3c1f3431587ce0c541fd8e96862b0f9c18a8ed707f7006c167431587ce0b3c0138499062a0f9c167806507f6177c034840913fa39da204c5df04ba27f489d82a11cc10fee00d8edc87f3177c95243e781220f9c75743f5844a3cf21f3c3e701223a6a1f3c091062a47f4760806501223bdc7788e6d0bbe27f20b8c5090c9e0cec3c881d7004e11843d784410cd605c21b1c085239d0c5609b91fd0122006c76842df8b06223c28b855685bb08a47fe42b39e52089c7a2422b803608aa12ac06b0ca61adc11f85a704ea0bf413983230d1a0fd2115ca8f15a20c9c26c911f09224aec224418782ba061c0af41cb8e3e2b6205fc243017d04a64e4825481fb03f411540e3872e178c30c40919ac6038c0e5806b09c604a46b181cb00d6138c0488653053f063c12b8485092235d46b883271aed0a2e132825f0475038e07188db0395038e6b181cb0ca601ac0c7825f04ca038c11dc32100b608e41538274823b0aec1bf8a7709ca2482071c39701220a2407180911ac6072c329806b031e095c242849109c635d46178f0b064e3c4a048c1cb1ac6121424e806b0122047411d80c381861334295423b80d6138c329818f090a127418a825f04ca07bc1458325047618fc13a82dd0d0611c41f3428b89c606ea08ecd630396194c035818f04be0994048833b0516474408e85ab232e149a145c33b0396194c6b1806b031e138c06e421f80b608e410b404188f21f7424e8653043e05b4120804084d70edc415422b8ca60aec24685b1012614b44e483050bce08aa08acff100e23ff2049c65305761234135852d012608e408a82b281fb0aec145852d060203f2145c37f04d7194c15d85b1060614b20e8c3b324d9072e19d826b0c9e0b7c6b1826b01220a2c0e58ec502763af42b882a3023a05ac1ba81d11d8d072e14f85dd072e0fe40e5813b06c60fec2488edb0cc23b621fcc5dd0c9e04e42158f071e0a09749aa82bf15a2447c1fc8ed5133210ca1fcc5dd003614cc248843b0cba2e920e5c1cb09de4664068428b9ac60244145829f80e20fe2145cd650bba0a2a08ec24f256e009c128829f0239100e2f081b087f7193c9138a030a661004405806511261cea135c33b04d6192c16fc1d70b3909ae6b1809104d60b7c6b243f7a232293c35d8727082214c4248930525dd0b7e16f812d07ed0fe609d8d6687ef0e5c1fb8f131e2a154c12e866105d20afc9aa849102d639e410d82510e1d0fde1fb8f110bc603343848f0d15a218a4463883b104617ec1d884091db50fde2f180cd04ba35cc08887271ae10b7e16f8d771aea178c32283970b6603343e591ab10be4bd4150801d00d214cc2488aa91ae10b7e1cb82df1d4e3c54789822704ba06c440389790c310b7e2f1828b9ac206c46b9426b9ade02460488d630b460cec044886902ca194c2ce4165a5f205dc0b283050b46228c137828b03821082048c5ad012209ac46d8d6484d7358413583e31acd09ae19d826b05be1f246ba9241081d0f9e1f3861e82e313740b842d584ce129a00fc2d5003d040e356810287770d04232409d843e02721d0c287098d03d607a8364869f003c1a74035864a00d2131c06304c50e2e14987a4870f15dc262403d89ba00f2165c48908d10a060de8280853f11ac237429b8a82124a14bc57908050a5603583f684c30cfc407412d867e04b207ec06101f9081e2f18206838f009c2884179804e23d20b6c0630fa904ae031812a8283078c0b6410381ce1f5a07fc069077500be6e380e3072e178c017801d09da0a8402480ff134e0f6435440ff854213b46e08a2d1b8900be034802f017319140e38533014b12741c5402f809248b443485e3005e3fec7ff8ffd04ba0c9c15f84911e52489c1b88a03028100be024922d10d209c403485e302f200bc24e838b09ee02e400a8103014902e627b806901fe029629280e8805f089c034922706e2280c1fc8389010213dc3918449005e02e429f80a501d2010c14c84a3032105e69168869211a422412e832726aa1244112922706e2280c7a2814187f20e24391808081c7038c048817902823b147848071072e178c130801d05423a7c8a68f0484c3178c03482b51d3e27f4738417982f202440718ec504c2129478484911e0e1c2c7814261872e07169138a03080215e446541798f2e05060488dbe820323ac91240f7852a108c931832b0db5024607180911ac503962f185e1211502461cb809105961e5c07b4091872e024400e879701ca192c6bb84ed1aca0a840a040e5872e039409d8100828335c45168d7482033af476d857f1db90396252886f134e280c0328261101605e4200409190b2))) (q (ReplayFast.packedGroup 6 0x213c06e808f003a01240188dc709da44cc1ec802f06dd009601e82610ca60fbc1d391cb093e0b8427f8285008e01340128424811f194c15d852d13920c0404740dd807a06fc14e8a210a92062417681e90969017e2e182ed013608d4139831d060a017c022409180d613dc154810501d1016601e849d094212f402c8080805f024401e402b87662b842ae9128804700f40158023022a36d2015c0230056413c0158023007a01240df8b51018e24dc039826f01ba425a015c02b007a008c4ae8dcc8057008c01e8049005e01cc01540dd90aa0c6438688f306b20632017c397007a008c01580dd02320e5c011833b007a01240df8a2116a2072449b816b04de0c6438688f3031a0d649168007003a006c84c9003212a13b4162402b818e36d2011c02b007a008c08a8dc4804703fc07580dd004600ac6e24023807a03ac01581bf039228845a8802f126e05ac12b826f0e1a23cc0c68197004648b400e883522761d94150813f207d03fe015803d018e371207bc55f1c8d00be0df8b51126e0c0c137402b807a00ac075802f022a09c401e80490b46093c09380730b46093c01e80dd04ba01249aa821b01ca0f4407b81710ade2b6a07bc25d1b6e371c1158dc081cb002c36a402f81d600bc06ec03d0092242408b407387c603da017c25d005600f4024913b26aa20d48ab886301ba03dc01580dd0f961d9414c803d009200bc0df8a2116a224dc0c6816b04de065c181813f11e6008c42a8da8805f097407585ad005e05c47fa80730d364904248811a81bb00f419d864f0392167422a82510396080405240c7822a0b5a018c0e5006101ce1fa8ff4809709749aa80c7087500c683985df20f100ae12e803d01ba012419d804b068203fc018811504e201c400d8007259244ec9aa82990436064c0d181550d1a01cc015811120e100ae01e83ef0756239c42b802b008d01ce2ca924f007a1914343845108da11c44d9834b0f1a0a0c720403181fe012c01e80dd00920b5c01880718bb61642018c34104ba4d5489d8299007a012419d8193032a06bc00d800700e2005401888e702e241c4039907280e3006c10d833b24f228ac19182e700e21ec207fc04b04ba00f42ee80ff022a177412e913b053200f402488d10326065c6a88dbf11ae370207fc03d0b2a493c3fd82d701fe158c11140ff807a012419d806524f236fc6e08da5105a3542038c0650c8a11e426786828097097401e80dd067608ec13680ff01e605940098071245a012c4fd913b0542071a136c03d00920a24025893c84770e5c06e803d00920a2407f8165002648b42d489090f2608c66a883b71b8e20ac6c9416584ba012426d8127022a09c482b816520b218a45774115837e28845a8893704de1c3418385e70f6d03fe12e803d01fe0b5c111865700e2045443f8f388447072c9aa40ff84ba037401e8065056a44ec14c80491212065482f905720b206bc13b40dd807a242406e864f0092097407f907120e6045c11140ff81fe00f448480491b8103fe12e85e1007a2424327913b22320a644198193032a065c0d780ff1b7d088e88c913b10660a640c98195032e06bc07fc62900e619942fd40f7807a21641f48385243603dc11180ff087e0d6a111c3a301ef00f442c80f683970acc11282dc81ef0fa407b922482e341cc393907882cb4164393905e824f18042579226823304ec82040f380ca468a075c95d007902e603480b90079024624e8428807b358c04882ab01e6046401e80eb1cf9046601e8ea9007a0aac26e8eb5007a046415083f91d71046601e81cb1d7500f615584dd02e203ac0258223007a3a3c74883e71d1500f66b282ab09ba05c40258223007a3c342bf8f0e807b00f40b282310542177c15583290eba06bc1ec81272276095c08c4231855613740b88d768233046478340f38676192c07980270b39088e434864b094a0aac26e803d0112269c1b882eb14060a5c1ca40eb8556137403480ea83970aac0e5826d055613741a941cb97ce00f2088d07520f2044489d86e5053223442b783d10395071e88182bf1ee506d6356823a807b00f402582aa830b225c1d282230309012e1d2804b06f501fe0ce897480970dc491383eb072100f602584f91aea012c03f803d036a137424f881901220a6426c8a2d1d6906d634584dd00d6194c14f8eba81bb13740b840c387c24aa2048c65300d6063c12f849f05020ca201ec07f007a012a03fc04b036a024403f80dd1d5d01fe04881b5009601ac3298eaf031e479412f807f0122012c75780c303690376329806b031e0cec11880dc80ff1c6492384f500fe016a061c4a90dda071c03580c2836b06d40488eae836b012c04882311dea012c242865300d6063c47d8257092202447788327036a3bda155c0911ad506d612782bd0555012e048804b09ba3abc3cb804a82971ed43e4813f097e07fa08dc7dd20e9012e6b2804b1d6a046c434804b0002024477884971e1e3a840a583150c8a3c2c2ed81b082973c3412e80911de21d7419483e107d606f40a586451e16089c6668807032e05ac0c9816705860c8c13740eb8a1629ac3ae89ef07d60db2025c11b00963a4c4348ea50002024474d84971d4e177c9528299054239ec194875d0a162214075404b8096046c4348001092e06d475c8f150bbe0e621f9c2270e121a221ccc86913fa) (q (ReplayFast.packedGroup 6 0x1fc6f4404180721e5c77283ed1dcd00e601c803d800221546b34039804600cc01e8005004e477c02288f1243200cc77a8eef027a3bca019c8970eba07cc1c181fa802f045c00b8d69004600cc26e83290eba06bc1ec80cf0082316401c81f3070602841b884910dc628ac0c98299109a026433981fd102644e421880ed08be3572076d16d1c1d033e6b480330eba0f6419481af059e13740118017019e39a47378e7309e239d417983af1ce1033e00a875d07b20ca40d981bd035e137428f84b300b60a5c9318101004602643e888b71289026677c82f31df502562ec8ddc806735a404c8d6a802f00cc008801718b20b3c04c8df9044e0bdc0988376807b00c477640178066005c6f38011059e3b7c00882cf007a007427480cf012a3b9a067c22705ee100c77240958b4a04ca019c01701da35a419d9279021e387419d927909e201e404a84dd06521d740198e37035e0f6471c83af05e6077204ac0951c521e5c067934f075e1fa40e286330a41043e19d92791c4503b600b80ed1ad2359c08780330e5d043e77684f100f23bcc04a83af019e1e5c7778197128e3bc2076cd69013317740234017802e008c24b8ede802f059400b82010c9e008c0768143021e004423b86030896026428084d10961050e0b281430382193c01184ef01a2095c0b5814b249e1fec0fc8ece81db03b41cb8023049e050c39f81c105de20340e183dc8287193c0118ecf088e3b92076c64f0c0613642ee83b7033a0e7c3fa8773229e00840a180ed0436451a0b2c0231c3e0cfc93c413b8bfa05ac1ba859f0c4e174a098c5dd088904a60138001100a13a41e0412780f6375202bc027000207f48be87c908a21fec02b410d821a4022090c40f0ba5046e2d2847b06c1023e2d0808f0b121b341c6856c8163019c194858513d21d740d983fd110a216c29080b0823311744d94117822e3582020c2cd0081045e4848da4822b010c16d411189d204ca086c03120390416065879f09f504061c4817b0bad03fe8fe8027240e26ac4e785bb112903f619f927a81ef0f1444640eb9102031206ec647109502e605c8a2a818f191c17040c583b221e205cc319064a073c39440b5850e1ad2052c5a50c821b24106403380660c22047d209011e195204ec42f089d024e22884d9092900de23d847f0ef600dc0f840918b4a1914098408f8b4a16241c686d10ad9017e22f839c809b0a5404e4047809a0114023803103620cec02f89fd1b1616948ef404d809a011a039c03d0039017e8ab917313fa017a023c031008a011c09d80b51acd011e0238db680af4b041cf40458bba015c1cb8dc5008a00c496c89fd003a00f46c6404d809a00c202bc05700e6178c2f08dc70f2e3842039c057019200c4022859522f6013402fc5671b1d015e2ee805680b31eec42e405781920114018804d1afa06c462c8d8a809b0e5c01e84c0808b015c026804500b2178c6e34059803600c419d859522f61a8c22e805924f2159472484e71492391a02ccf471e92126c9ad4045809a01142ee83af006207d43d8839725b220d400e8765125e033a02bcdb7009b04ec0228de1009a1e5c6ee404d80620cec2f081b11bbe167c90c8de309ce178429a816b058a06fc6b34045808a04ec6db40478b2a44541d98d5100360cec93c84151af9011609d81f5018e359a018c023006236b2020c5a1067607248ef83af0a4500c60208397004636f401887ab1b0a12e401187971c02486c9128561092216843d5833b02021004496844d0d7209a490c8e050822381a020c0231b7a008c02081cd1ad901060118e010046178401889fd1b0a00f40868d6c807b018415a40318276008c6ec402f876e0142015c76f0329009627383b322624b143ab40238046192c0eb87908047008c012818500560984009802f1b76008c0128261002600ac01780fd00d6213c5c58230805f0374242402b807a0bd40394025804601ac329803d0676009442c8533094202942c18049109e00ac01792c9008e168c12a8093009900ae19d80230ca6009401e806b0a6602942c184a124f211cc950882f0a72011402f8215043208d4158802d06661382012c057004600942428041005600c40238dc480631214035803d109e012406e8fff00623d1c82e9085018a423202bc02b007a0124011806b109e009419d927901e6121406e8653006241dc07b905c8083008c0358653007a0104024884f090a098404880dd002a060c04780590b0611c41c385e5036e05e411b858f0c6e00b402b4091804601ac4278255047e09d403586b705fa06d2015c091007a008c035833b005e4b243298049004a1214079849d0942011c049802b0b4602942c180ff009b02e41ef402b80d6213c018809304aa0b7c1ef83d91b76446452785950ff600ac0758727145e18343148fa2808f128401e802300d60cec9648653037e0a7402385450242013207fc06b08e20ae2015c02b1c8503ae0158e4881730dac148856c812300bc0118db705160a72023c6ad031e06e42028265043d00be0238023004a1214017803d014a02442c184a1027601146dd404780461214017803d014a011c048c6530576123405c882f012204a2023c023090a00f401780a50b0612846db8045807a008c13081bf053a2884090804504ca0e8423a862e805f008c01280dd1b76008c012803d00d6) (ReplayFast.packedGroup 6 0x38fc0ce928b0e0e1a1c32180ad20d9023e09c80e320d604e4071811b023a046c09c80e3011e046c09c80e3106a1d94091883120c641a417c87dd017a41b424884d9064e07dc516408fa0a215ac834808f20a22b4441d8595249e20d43b28e3f105a0efc0ce898b068a04ec8324123844e22ec8a6411d928a3cea08dc0ab0272038c4c740c38bb23702055c13901c6028a052c22d030101de2ec8e00806f1d840d1875b078e0f0c009807725a2144c01b40778eb60a6c3b081a3078e0f0c2d380c307e202ac3bd807705921a0c122811c80571904904802b014900de09183f101561dec26b402b8c821d6c1e180130b4e00dc01582450a0902963ad83c3053602943b081a3033e0ed400985a702360e4c12292070a26016c33b88830d69056e2dd877b0019046e32085a702be046c0c3409395c2024c894411b8d9609ea015c02b033e21840ad402b8236068c015411b8236057a0c1c1830f2504562858a6b022a0eaa0c2c5970f25060e013846282fb19442ce8005087905ee0b5840a82f3130c0cd8ae0816303ec4f4933d0616222442d91590a0e02c201ac00b034a13943c9802703a605e40c8813f006a08cc02d41438016074c15d84e50f4616c42f38143060a016a0b8ced51db24bac76d416d8bb64ed402f4165a4c649a41d3412988f211a41a480bd025219140a482e51189052e37584348287067c0ad81e3031904fe07281a50b2e168c0ab8191123e085204fc09f022504ce00782430716057204fc311013d04a60328479117d03ce19d925c80e70b04039402b8fce00aa05fc0bf0b46003c17f80f302821ac40ad4125900a4d7c1ae41238152189208fc20714120f9208ec0a903da064208dc02d032101260248d6281ff16ec05083e90101003600680fe821f0d0471e410d8d5a0b5200fc74f003d042e01186a68203177446140a58af2029207dc067023900a644b802881e702fc286404582720112076c33f01e503a612482ca817f05f405f40e39212005a06dc819093e136437840d18c8e16943c840cd867e19143b440af84520f9200bcd61002e021e0118d68802f005c6b640398676042a00bc03900f6005c29d87971aea021c06880af093603340438039002e161c524937b09d2139c789801d1cf2191c120848c81a300e403d801701b6034440d80e281b7036c77440e381b63b92068c0cd010e005c2f08a4909d203b2066c03900f6021c00b8edf0a763bd424d80db1dee038c0e080cd01a213bc49b801d02d609940f789250ab6202402d914f054e069a071cef709363bc40578587064e4dec736825702da3bca06dc53b0ca21c5415e881b087a101c95a867b01c5021e6b6808709ba35a2058d33d14ee22148e54087807201ec00b853b1ad200e400b80e9010e3c5403d80b101f61d74747864707d613ac06d8f10810f00e4074801700f6126c0438f0f016203ec3ae8e8b0c8e0fac2758f0b231a04044b8408780f6043424d875d07ce0fac789845b010e0404481410d8c8e03ea06dc0db231a04061ba83ad077a02c431840fb831e097c1948281109503a600b807b109d03360e0933c8187472c1d3833707860c4a01ccd690072030c769801710363b7426e81251da1030e0808017023e03ec06640399ace005c08f80e9018600e2074c0e91ada005c08f8739021a191c2d28b4b1aea126c8ab9173086a35dc2738d6a821b1ce456891ab1042217c6b78d711aee35d41fb8d72821708248e840e981d2359a07dc3850d4e1e9c1c292ab09ba160448c80fb071d00e69128385243600e42b083d5023612b2061c0c3002e16849128385023e1a9c14b856c8203206c00b40e38676038a076c815003903a662c8017023e0ce4071c651057a47442a592b5004e099446682e3080d033e908897e815f038c30c85df1de1005e6b080171ad10276322809d0929023e19e807b24f1011e2219148802f359400b808f015e023c02380cf10a1011e77b8553008d02be0578d6a811f13746b8808f01d2008c6b6833b0fa213c408083e7021603b43b68e748217006c3e88e7704a638ac2788f110eba0fac19481b3037a030c2a8887103b6016c040879902161a8404d810d0f6a1f244c5816b02ce095c8ac81ff0a420a84747410da49e45ec1a2837506e2124420689250a423a3a080c4f10fa21d74194801b1cf23c4c129859f1c5a17642a88595106a0efc0ce924f0eca0d1c2d7813e81d3008c194875d035e0f6407482f31df103a63ae83d9065206bc6bb8bbd01d235ba047c08f09ba35c2047c4dd004604040618d670b420e1490d9225169615b41f5808f0d390406194875d035e0f641798d6e81eb01e46cf40ed8eba0fac19481b3037a030c54f812306c6020418f805a81d3177c2ca911906ee1a8c527821d0442115c22986110c2a1d4c2aa40cf8bc6011a057c5e1008d01fe2ed85d91c2101ce2878613066a03a2020c16b040500e601187ab0b42486c912844d073500ce6e7807b1b91005e6b2801700723a6400088551d2e008c019810d11e2009c002879723be48647508ea51d363a8c74f85e1054900e600b804109a600e4770807b1d9d010600b80410072001401391df0f2e01cc4458edf1dd23b9473585e1019101ce3cb803900823b8476f8ee50bc245b42ca894522e61fec735812900e50106000802701ea0f241d680390f2e01040578deb1aaa)))) (q (q (ReplayFast.packedGroup 6 0xba208dc0710bd5014e0388052823301c42e3410f80e20f5a086c0711491042e03882a4807f01c401f410980e24d52081c0710875040603891dc81ff01c48ab40fd80e24462078c071073d039e03885fe818701c437740bb80e244ea01ac00b006a029e031823d027d023e038914a811b01c441a405d8186490a01dc0710231006603887f2802f35a401d8d6d0032005c2d38d7305a61f2c01ec0170b4e35cc2d480270b32001c0a781550202059c05d81928077005c2d48d6680731ab432682670d8a059c1098001004e164c0af4031a5f208fc20d84b702d100666b48031004e165c01e821701ce099400b86ad0072023c2d385a30db235cc2d48263014e122c2c085890e3a03f48cb81bb09ba017404682d9079e03c401d801881fb01c405385891ae6005c08791570b2a118c8b9924f1ace09640bc403d8062005c2d385a30b52023c086821b047a03fa018c0170072023c08686ad006235cc01e821b047a08e407e810301ff03fc6ba410382ee4be408492de81ff35bc0388d730ff2455c26188370e1205c207ec071002e0a8c2b884f306ea05ac6ba88531add00f60388017007a15c40b582a306ea00e40188d73011e03f44298d7481fb005c01e84f31add00f607e8197002e00e40188d73011e0434356803d04ca06a46b3810300e203fc46a8e2b10820cc2081cd730336013a07fc0710ce900f607e801702ce051c01e810281fb005c356815f172e0564000800b001e03f40b48281042103f6038801702ee05ac01c803103ea095c07e84c30b9a05e207ec0711ae603f41748ed48033122c6b384c300323532053c8cb23d6042a018c08f0d5a191c11f80a701fe00c40ef827b0d02246429e857281ff0cbc5c28370811f1ab404780fe821b00e46bb40a7847e05dc0a892df03aa062c05340ff81fe0432087c27d11ca10042bc84ab119504260f38120820301c40118ec303ca3af207fc26725f103f600b8edb021a3af2020c2a3008215c207ac0712355029622f80a481e71a8c06740d3a2f6493c0b740cf80e21652061c07122e902f62da8158815705d405540b7851e0a4c0ae409580260b3a049c32109ca1ab422c407381c60704349877d00fe065444885130d5a0b0a038c5db00e601c404985dd20f1024e03880bc80ff038c34981c1032a22b405b82ee80e301fc039807109ba025203fc07301c60c8403f86930382024c0ca857b07e222b406740958bb641b2049c0930d2607040ca88ad01a6224428986dd0e8901fe039807e812307d40064077832208bc0c94075804e0014503820f0b3901ce06180e301861e5c048813700ea01cc03b407581221efc03a809480e7024406180f3012a01ec03980c301f21ab42ec80f51ba103e6190809a81e70c843b080f30fce1dc2079c33d0026001c2d491df0d5604dc0ba88e90f72042403640c38186031404840d3816e1892064c027059d00ae37c86f70de600aa062c4dd1b71024605e80908137026c3b840bd8f2e04c2055c92702b1026e15787e081270b4400b40918bba36ea047c26705e20a040b440318b5200c202fc18b0c1205045cb40598b2a45ec83588e104ba10ec15292ff26aa1ae48a99068806309ec5cb402b832a472c3808891025d00960ca81e123960f241e38991018a04bc30e88811a0e054c0e780ff0055007e1aa884a802304e40718db5001b370400f8db9027200940598031001a00446dd85dd1ac60cec8ef80d501fe47f41ab836f22420074160934f09fa0c5a008cd6307d204e40188dbb1afa371c0b6802f1b86056c6a8400d9b72009400f8011001a03548fe400d9ac604e401280111b72007c2dd80ff07d247f407980a108fa009c1b4800d0a860cec2ce81ad0c82473c04d824d005a1ca2012cdb9003e04e4059802500be023c6db8139006201641d781cb1b7604e41d887cd0772496202cc13900b200c2047c02308a207ac3de824b0d8e167c146832b0841017e6db805f0c920ebc00d8c39027200c40478dc30272089c0808a8b08b60b1c26c801d0e0e1f4a047d0751c8215bc113845b082d017e00d8c3900e204e4018805f021e023c06985e904160dbc248819d06ea39241a3918726b5023e0e88e4901f2391202fc07120f239041f9907501a61b1c2cf85e906de0dcc2168375103a086c41c40259b7202cc00f802501aa017c6db8139006201e66be87951b75017e6db8c391aa220b46df4025827236e405980311b6e009402ccdbb1b8e1f0c6be402580e204e46dc80b3006201641af8d51105a41c4012908680b304e40188079003900c6011803120dd014602c805e808f0a842758046803f04e40718db5011e04e40718051011e04e407190610272038c00f85e120cd007e047801f0272038c028c0451b75007e09c80e320d604e407188350f96007c83380c91e76490483480910b4a120c83188e1015a012c321906c803f04e4071801f01923cea00fc08f003e04e4071906120a2418c032805101fa38fa028c3b30126229c834401f8272038c833813901c616543fd924f106a1de4047906120a22e941d885f30ad6114c228801d1062086c5758e3f08264da40ce805113a6137c1ed801f2515023e09c80e3011e1b04821408f815604e40719067023604e4071808f20d6047405e906305f22294048906d1f3a1e0c83440bd9062086c113906910da120c2d283ad0792) (q (ReplayFast.packedGroup 6 0x640068116804b00940238dc4806f0094023873d1b8900960188047004a028c6dd4025804a00843458047006201146d24025808e0094010801b0216370c12e849b00f6009c0008103008204bc01b810901fe040435c8643043645cc228868302be10d413c86eb06d2417a023c329003610ac0718019008e01b403181750071011e071806302c201aa012c0510096011c01980251c150146071804a808f00c4019802100321a2c02380e31ff201146dd84dd0019011e0198dbf00c605d4023803301f23832023c04b008e038a025c0331b7d011e010801b04ba126c28d806302ea00cc00d807b065200e43b8805f1f7900c60198de900360084215802700ba1a2c08580470062038c6e1864300b100de00d849b0042009c0808451009500c6023802100360174085825d0936014c01b80270206040408486b908a2086c018805121bd011e02e8053008e00dc010906d21c6038c018821b026101760238df1004e001421c4053824e006a028c6430d09011e00d8db901c600dc0108025019e45ec02390e109360974097814b0081011e6dc801b0042038c01280ad1bdd00c60138001006101060918020806f1e5c0208ac5003600840138005006e41b459591df1b86042c83540378036008401b8dc3008e05b479d40478dc200840308f9d015236ec1508052806f1b8401387931c7e006c03d9051000a22ac01b802f1b75010601080190272038c020906d008e370c02e81310afe019409f4047803604e4071802100a21c2479d804700cb01847ce4041803604e40718021004e00148ef921920d604f46e140398f820ab43b840338066000401c87a71b7100e600d807b1b6e00ce000808901c500860108033004e038c01c806b110612ea01cc01b0856038c00c80388067006c21580190065008600c8db48037006c020802080c7009c00087628043008400c814080430194034802300423cec78e8f2d004a3d9c2bf813100c63da2010c021016e01a40118117004a01d47dd90c10afe01cc86180638436018a03ac025004603340348027049e01d4114807280eb43947e3857f21cd008603a821b004e000408b815f01ca065c01180691aaa00846cc407580ea01fc325806900460064013824f169641b46dd83b1023d01fe011813120d501d608b802500e7008c084825d1bdd010602080190f2e004202ec027000a221c8354041816e006e00d8dbc8063057c0ae819702f500960008027064200940af874b00b9006e6f3801b01c600c4020801b80363762033c4d509960dc2020c0e30032019c020803980da15c40ba803880d7009c12d827e80cf038c2b8816b01c6000404480191b9e37fc7028e0304ba0472010c3bf004100ae01580ca80c7009c000815f02ba07a40ba809a80bb0c843a3404181d2151c187403f804e00041a7836880731d840d187c080630c843b0802583461d1a00cc039003201ac6de40198032191c23340198072370c00c807b00c63ce40338f9b00d607ac01f810109d6126c82f80d520b9006601c80191b7e00043d380391b71006601880410072006403a8d628033009401380010072018c07f811110c636ec02e8f431e8e006424d86bb0d2a11447a48f3b004e0004186405d81fe45cc22f803f25fe246c26c909123960ea48e282bd01d50096013803900c600040a78f3b01fe044422f803f22e636ec48d84d920da0ea428e82bd004901066e1803981c60c8435682fb09ca016c1588265037a0d441098145031900c601880671b4100c6018806300ce00e40208fc902a23c72020c04108be07d4080849b0aea1aac071404180c6019c0fa8f2701ea20a406b804101c500e60028027236900c60318067004e00e402e80311fca3c84326845f02fa2d2c7f3854d13f500c601c81f500021e9c0418067004e166c00e80311b250176033800100b900e60338001007201767f187a71f8d00e624d805d00c6019c0008f210f4e3c72010c0ef02760082018c03904ce00c2015c79b01f9000e190803d02ee000c039816501664be405e81928007000c0bb832101f200ac459807f02ca1742059c1770ba222b44598770807b00f405989090b523b3c0118016807b02cc01e8023122d00f605989090b4602fc77c80bf0166024c48485a70b463c140cc87cb007a3b8a05fc74d017e034c06740bf8166379c3ae8329130e137470040a9801e3e7483680a9032e02fc82182cf0542019483184eb00f618f4828906b0eb614a41d68dc30e12046c41f80e6817f003c38b40a98dc23e740619061030638fc007846903261d840c88dc320a202fc38483bf20ca231c83380c90f5214bc0548027047a04d408940c9801e032412d40c381e241a4029829905420552029c6e101e241a40949063024a21f423482490692056c27680c30e0e039471f83b70e62014c22881490c822382092c7fb22f62a1c092905081e313b40b3834310fa1fec8bd80f1075a0ec482889ed024a418a0b3c00f0542410c053826b1c7d056e27685a9151e41420aac12b2085054e12b810882a3117c00c414f867646d208fd043023e3e720a0c02310c904fe79d8225208504ee3ba80fc811f023c0fe40b7804636e203bc1a100ed01c605b91ce808f01c4023405980e20162092c071024904c6038848e80af01c402b412f80e24d82025c0710095048e03892a4824301c40e8411d80e2) (ReplayFast.packedGroup 5 0x142c7ce4015804e0034001803d005200fc6e180cd025a005201fc027001a000c01e81371b8e008c07f913910f63cec057800d000600f409b8dc701b636d2013c03d004e008c4fc4027801a000c01e81371b8e009c40c849f009a136414c875f1b85009e01e8023001a000c19e90430122009c7f9403d801a000c4e040018002025a01cc001022900de000809e806b00040994033800247f2018c001013900b6000874280570004089402980020b3a013c0012345007e000844a800f0004003401b8002085a001c0e30126000c0bf80868007038c001809302fe3b82001c01b01c6008c3cb895d0eba0ca400f83d9035e000c04c401b807a038a006c01b001900960a381a306a2016a00dc9091ad2038c3cb895d0eba0ca41ec81af0036030400183791add006e071801b004a00f400f402580020b3c009895d1d01007e00084630e860ca43ae8039064602ac442818b07fd006e000842b01c6024c3a183290eba2214231808d01e61f2c22e801b007214841ff8175124e09fc14c818b02b2095c2d381ff0775006e00087430659003600d8db9001a358a00dc0251b6e000415a8001109e371c00d8027005600a478c84eb005a165c2d2801f1b8500b60a7810d1e8d00ae26e81d313d24cf44ae8777017100a6000884f1b8e006c08b80a501a2370a013c001109e371c00c8e3f1e76009c32688bd10963e7414c84eb0055009e71f906b0002213c6e3801b022e02343b28d6301be419c0138f9d09d604141be829901ba370a013c9e9018e065c9158dc2804b009400dc02d005241440138035005200c479d882700663e7499e801b008603ea019c0010052009c0188f3b08ba00d44278dc709d601f48c540318002213c1bf80a8804f009c0149042805b000404a4029800204e404a8004804f000401382cf0272004c0028db8804f07d4012c117018a0042010c067239d006e00d80b080130024053401b830a050a00cc001171500361f7854f040a239a002cdb71ac6045c00091fd001e257403c4001803601ec0238db7008e00c40138001006e009406a800d005236ec00c836906ca0e0435e8041006202840138047006600140008481230610b43ac815d016a061a00cc047005236ec018802501aa028401b801b075a00643d992272466020424883cd021e010403786fb005e1caa00cc047005236ec00c8031004a02840138001001a01c406a80370042006c215841906ce07ec35e834d079606141e981ab0082018401f80550436090c016808b00ad00a60068025006200a43ce875a8083011c6e1801b0082117c2a680471b8d01060238d7c80330384018400d8062011c02480470042))) (q (ReplayFast.packedGroup 4 0x340098001001224247344009801a002c00081211a9d0006006800f000a0c8400081a5001200b40bf88c9020e004410d824300b606f40c68299011e3afa008c00d034a00140ab814d02e500060028015002205fc0004011801a003c00286ad06fe00dc00c82a700350006002800d0002007400880170009007625d88e9056d0006002800d002a003c0008323010a00aa000c00d002a00440078037034611a45cb8d690042000200cc00d001e165c01a825b006d00560068005047a05fc006823d005a3afc00680050642090c123805b037a086c00a818d028a054c0b140158532023a008c0ed001b038c002c005000636ec0068011003a200c6dc4011800a045c00a8db90092004200ac0031b7600546db82bb102a371c1d880031b76003427387370232370c0958d7c802b003400c8015000636ec40a8dc71b72139c3ab8491244e0f648cd40198032354200ac003076e36ea002cdb90272003400280130065003605b8dbc800700540c18015001a000c01e81371b8e045c0138d6301ee004440c8653093e136418d82990dea0ac43af8dc308da007c26486830b1e08dc03b4027801a000c0624015801a000c01e8023002a3e740068003007a04dc6e380291b86009c0118a6b075a013c0cb819100723ab2014c015001a000c01e80230062) (q (ReplayFast.packedGroup 2 0x260008023037e35a2001c005001a0c8435684e500b606f41588351028e0632000c001000a1e5c00680130016000c6eb8d531bb237740048ddb02ee28846b34009876e235c0178751108d0006000800d0016000c0048d57007637ca004c7951ab204846f340018002000c0068d83001204e406c4009800a) (ReplayFast.packedGroup 1 0x4484800480030004003833b1ad100060028009000a002c00080230006063414c816904ae02ec6e5400b8016001400683210049002e0028937000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40255 : (runProg 6 (evenMask 217) (s40255,get4 s40255 0) p40255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h54 h57 h68 h69 h75 h85 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u11 (R u3 (R u1 Z90 1) 3) 11)
  have u7 := (R u11 (R u3 (R u1 Z99 1) 3) 11)
  have u19 := (R u11 (R u3 (R u1 Z102 1) 3) 11)
  have u35 := (R u11 (R u3 (R u1 Z103 1) 3) 11)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40255 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7500 u19 19),(R u65 Z21 65)⟩,⟨Z1281,Z5307,Z1281,Z1281⟩,⟨Z2027,(R Z6114 u7 7),Z2027,Z2027⟩,⟨Z2787,(R (R Z6865 u4 4) u68 68),Z2787,Z2787⟩⟩,⟨⟨Z489,Z3873,(R Z7617 u19 19),Z489⟩,⟨(R u32 Z1431 32),Z5551,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,Z6362,Z2180,Z2180⟩,⟨Z2994,(R Z7072 u7 7),Z2994,Z2994⟩⟩,⟨⟨Z705,Z4959,Z7815,Z705⟩,⟨(R u96 Z1601 96),Z5734,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,(R Z6590 u35 35),Z2333,Z2333⟩,⟨(R Z3155 u117 117),(R Z7157 u7 7),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1037,Z5147,Z1037,Z1037⟩,⟨Z1845,Z5853,Z1845,Z1845⟩,⟨(R u112 Z2477 112),(R (R (R Z6755 u4 4) u35 35) u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3397,Z7289,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3760,Z7542,(R (R Z272 u2 2) u5 5)⟩,⟨Z1312,Z5381,Z1312,Z1312⟩,⟨(R u112 Z2067 112),(R Z6158 u7 7),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6893 u7 7),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z511,Z4212,(R Z7702 u35 35),Z511⟩,⟨Z1485,Z5617,Z1485,Z1485⟩,⟨Z2226,Z6396,Z2226,Z2226⟩,⟨Z3031,(R Z7091 u7 7),Z3031,Z3031⟩⟩,⟨⟨(R Z773 u75 75),Z5044,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1647 96),Z5771,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),Z6630,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3208 u118 118),Z7196,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u85 Z1124 85),Z5183,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5871,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2551 113),(R (R Z6790 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3449,(R Z7416 u19 19),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z336,Z3816,(R Z7578 u19 19),Z336⟩,⟨Z1343,Z5439,Z1343,Z1343⟩,⟨Z2122,Z6210,Z2122,Z2122⟩,⟨(R u113 Z2921 113),(R Z6963 u19 19),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4761,(R Z7739 u35 35),Z618⟩,⟨(R u85 Z1512 85),Z5648,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2260 48),(R Z6439 u19 19),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3075,(R Z7120 u7 7),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5065,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z5799,Z1712,Z1712⟩,⟨(R u112 Z2388 112),Z6698,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3258,(R Z7221 u19 19),Z3258,Z3258⟩⟩,⟨⟨(R u85 Z1187 85),Z5241,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1946,(R (R (R Z5960 u4 4) u7 7) u68 68),Z1946,Z1946⟩,⟨Z2667,(R (R (R Z6814 u4 4) u19 19) u68 68),Z2667,Z2667⟩,⟨Z3536,(R Z7454 u35 35),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3854,(R (R Z7597 u19 19) u35 35),(R u65 Z437 65)⟩,⟨Z1390,Z5490,Z1390,Z1390⟩,⟨Z2151,(R Z6315 u35 35),Z2151,Z2151⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7038 u7 7),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z663,Z4893,(R Z7792 u35 35),Z663⟩,⟨(R u96 Z1557 96),Z5692,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2307,Z6532,Z2307,Z2307⟩,⟨Z3105,(R (R Z7138 u7 7) u35 35),Z3105,Z3105⟩⟩,⟨⟨Z967,Z5104,Z967,Z967⟩,⟨Z1759,Z5828,Z1759,Z1759⟩,⟨(R u112 Z2432 112),(R (R (R Z6734 u4 4) u7 7) u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3324,(R Z7259 u35 35),Z3324,Z3324⟩⟩,⟨⟨(R u96 Z1229 96),Z5265,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,Z6036,Z2004,Z2004⟩,⟨(R u49 Z2693 49),(R (R Z6846 u4 4) u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3620,Z7475,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3697,Z7515,(R u65 Z66 65)⟩,⟨Z1292,Z5312,Z1292,Z1292⟩,⟨(R u48 Z2039 48),(R Z6128 u7 7),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2797,(R (R Z6870 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨Z497,Z3877,(R Z7627 u19 19),Z497⟩,⟨(R u96 Z1445 96),Z5577,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2185,Z6370,Z2185,Z2185⟩,⟨Z2998,(R Z7076 u7 7),Z2998,Z2998⟩⟩,⟨⟨Z715,Z4985,Z7827,Z715⟩,⟨(R u96 Z1605 96),Z5742,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,(R Z6597 u35 35),Z2338,Z2338⟩,⟨(R u54 Z3163 54),(R Z7162 u7 7),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z1041 u68 68),Z5158,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1852,Z5858,Z1852,Z1852⟩,⟨(R u112 Z2481 112),(R (R Z6760 u4 4) u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3418,(R Z7402 u35 35),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z288,Z3764,Z7548,Z288⟩,⟨Z1317,Z5389,Z1317,Z1317⟩,⟨(R u112 Z2074 112),(R Z6166 u7 7),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u54 Z2841 54),(R Z6898 u7 7),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R u11 (R u3 Z520 3) 11),Z4536,Z7706,(R u11 (R u3 Z520 3) 11)⟩,⟨Z1498,Z5622,Z1498,Z1498⟩,⟨Z2236,(R (R Z6416 u19 19) u35 35),Z2236,Z2236⟩,⟨Z3038,(R (R Z7096 u7 7) u19 19),Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5050,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5784,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),Z6642,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3223,(R Z7202 u19 19),Z3223,Z3223⟩⟩,⟨⟨Z1133,Z5188,Z1133,Z1133⟩,⟨(R (R Z1922 u69 69) u117 117),Z5887,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u113 Z2558 113),(R (R Z6796 u4 4) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,(R Z7421 u19 19),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3823,(R Z7582 u19 19),(R (R Z349 u67 67) u69 69)⟩,⟨Z1353,Z5451,Z1353,Z1353⟩,⟨Z2131,Z6222,Z2131,Z2131⟩,⟨(R u113 Z2930 113),(R Z6970 u19 19),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z634,Z4779,(R Z7772 u35 35),Z634⟩,⟨(R u32 Z1522 32),Z5658,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6496,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3081,(R Z7125 u7 7),Z3081,Z3081⟩⟩,⟨⟨Z922,Z5069,Z922,Z922⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5805,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z6710,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3262,(R Z7226 u19 19),Z3262,Z3262⟩⟩,⟨⟨Z1191,Z5249,Z1191,Z1191⟩,⟨Z1957,(R (R (R Z5978 u4 4) u19 19) u68 68),Z1957,Z1957⟩,⟨Z2672,(R (R Z6829 u4 4) u68 68),Z2672,Z2672⟩,⟨Z3560,(R Z7459 u35 35),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3859,(R (R Z7602 u19 19) u35 35),(R u65 Z450 65)⟩,⟨Z1404,Z5498,Z1404,Z1404⟩,⟨Z2162,Z6324,Z2162,Z2162⟩,⟨Z2976,(R Z7043 u7 7),Z2976,Z2976⟩⟩,⟨⟨(R Z669 u69 69),Z4903,(R Z7796 u35 35),(R Z669 u69 69)⟩,⟨(R u96 Z1561 96),Z5698,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z6548,Z2313,Z2313⟩,⟨Z3120,(R (R Z7143 u7 7) u35 35),Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5122,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1763,Z5835,Z1763,Z1763⟩,⟨(R u112 Z2436 112),(R (R (R (R Z6739 u4 4) u7 7) u35 35) u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,(R Z7264 u35 35),Z3333,Z3333⟩⟩,⟨⟨(R u96 Z1238 96),Z5278,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2010,Z6062,Z2010,Z2010⟩,⟨(R u54 Z2738 54),(R (R (R Z6850 u4 4) u35 35) u68 68),(R u54 Z2738 54),(R u54 Z2738 54)⟩,⟨Z3637,Z7483,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3704,(R Z7532 u35 35),(R u65 Z70 65)⟩,⟨(R Z1301 u81 81),Z5360,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2047 48),(R Z6142 u7 7),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2810 u51 51),(R (R Z6880 u4 4) u68 68),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z503,Z3881,(R Z7632 u19 19),Z503⟩,⟨(R u96 Z1452 96),Z5592,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3009,(R Z7081 u7 7),Z3009,Z3009⟩⟩,⟨⟨Z720,Z4996,Z720,Z720⟩,⟨(R u32 Z1629 32),Z5746,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2342,Z6602,Z2342,Z2342⟩,⟨(R u54 Z3175 54),(R Z7170 u7 7),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5163,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1866 u68 68),Z5862,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2485 112),(R (R Z6779 u4 4) u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3433,Z7407,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z292,Z3771,Z7553,Z292⟩,⟨Z1333,Z5409,Z1333,Z1333⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6178,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2847,(R Z6908 u35 35),Z2847,Z2847⟩⟩,⟨⟨(R u11 Z531 11),Z4716,Z7711,(R u11 Z531 11)⟩,⟨(R u85 Z1503 85),Z5628,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R Z2240 u75 75),(R Z6425 u19 19),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3047 u115 115),(R (R Z7100 u7 7) u19 19),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5056,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5788,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),Z6660,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3229,Z7208,Z3229,Z3229⟩⟩,⟨⟨(R (R Z1172 u7 7) u21 21),Z5203,(R (R Z1172 u7 7) u21 21),(R (R Z1172 u7 7) u21 21)⟩,⟨(R u54 Z1930 54),Z5930,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2646,(R (R Z6803 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3491,Z7437,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z377 u7 7),Z3831,(R (R Z7588 u19 19) u35 35),(R Z377 u7 7)⟩,⟨Z1357,Z5464,Z1357,Z1357⟩,⟨Z2136,Z6232,Z2136,Z2136⟩,⟨(R u113 Z2937 113),Z6989,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z647,Z4831,(R Z7776 u35 35),Z647⟩,⟨(R u32 Z1533 32),Z5671,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),Z6506,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3092,(R Z7129 u7 7),Z3092,Z3092⟩⟩,⟨⟨Z926,Z5083,Z926,Z926⟩,⟨Z1751,Z5810,Z1751,Z1751⟩,⟨(R u48 Z2407 48),(R (R (R Z6718 u4 4) u19 19) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7241,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u32 Z1203 32),Z5257,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1973 u118 118),(R (R Z6002 u4 4) u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2676 u115 115),(R (R Z6835 u4 4) u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3593,Z7464,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z471,Z3863,(R Z7606 u19 19),Z471⟩,⟨(R Z1410 u75 75),Z5504,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2168,Z6336,Z2168,Z2168⟩,⟨Z2983,(R Z7047 u7 7),Z2983,Z2983⟩⟩,⟨⟨Z677,Z4916,Z7801,Z677⟩,⟨(R u32 Z1576 32),Z5705,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,Z6568,Z2319,Z2319⟩,⟨(R Z3131 u57 57),(R Z7148 u7 7),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z1015 u4 4),Z5132,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5843,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R (R (R Z6744 u4 4) u7 7) u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3341,Z7269,Z3341,Z3341⟩⟩,⟨⟨(R u96 Z1245 96),Z5287,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2017,Z6076,Z2017,Z2017⟩,⟨(R u54 Z2748 54),(R (R (R Z6855 u4 4) u35 35) u68 68),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3656,(R Z7491 u19 19),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3733,(R Z7537 u35 35),Z261⟩,⟨(R Z1306 u81 81),Z5369,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2058 112),(R Z6148 u7 7),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2822,(R (R Z6888 u7 7) u19 19),Z2822,Z2822⟩⟩,⟨⟨Z507,Z3885,Z7696,Z507⟩,⟨Z1466,Z5603,Z1466,Z1466⟩,⟨(R u11 Z2202 11),Z6390,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7086 u7 7) u35 35),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z737 11),Z5025,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1643 96),Z5757,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2346,Z6620,Z2346,Z2346⟩,⟨Z3191,(R Z7189 u19 19),Z3191,Z3191⟩⟩,⟨⟨(R u54 Z1108 54),Z5174,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1873,Z5866,Z1873,Z1873⟩,⟨(R u113 Z2509 113),(R (R (R Z6784 u4 4) u35 35) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7412 u19 19),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3794,Z7563,(R Z296 u69 69)⟩,⟨Z1338,Z5416,Z1338,Z1338⟩,⟨Z2113,Z6196,Z2113,Z2113⟩,⟨(R Z2888 u118 118),Z6943,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z4750,Z7720,(R (R Z613 u68 68) u75 75)⟩,⟨(R u85 Z1507 85),Z5637,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2249 48),(R Z6434 u19 19),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3052,(R (R Z7105 u7 7) u19 19),Z3052,Z3052⟩⟩,⟨⟨Z883,Z5060,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5794,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),Z6672,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,(R Z7217 u19 19),Z3234,Z3234⟩⟩,⟨⟨Z1180,Z5224,Z1180,Z1180⟩,⟨(R u54 Z1936 54),Z5951,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R (R Z6809 u4 4) u19 19) u35 35) u68 68),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3510,Z7443,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z383,Z3847,(R Z7593 u19 19),Z383⟩,⟨(R u11 Z1363 11),Z5475,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨Z2142,Z6308,Z2142,Z2142⟩,⟨Z2958,(R Z7007 u35 35),Z2958,Z2958⟩⟩,⟨⟨Z654,Z4869,(R Z7784 u35 35),Z654⟩,⟨(R u96 Z1547 96),Z5678,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,Z6520,Z2295,Z2295⟩,⟨Z3100,(R Z7134 u7 7),Z3100,Z3100⟩⟩,⟨⟨(R Z931 u81 81),Z5097,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1755,Z5814,Z1755,Z1755⟩,⟨(R u112 Z2428 112),(R (R Z6724 u4 4) u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7247,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u32 Z1215 32),Z5261,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,(R (R Z6020 u4 4) u68 68),Z1977,Z1977⟩,⟨(R u54 (R u49 Z2682 49) 54),(R (R Z6841 u4 4) u68 68),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,⟨Z3616,Z7468,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3869,(R Z7611 u19 19),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5508,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,Z6344,Z2172,Z2172⟩,⟨Z2989,(R Z7052 u7 7),Z2989,Z2989⟩⟩,⟨⟨Z695,Z4932,Z7806,Z695⟩,⟨(R u32 Z1581 32),Z5720,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,(R Z6576 u35 35),Z2329,Z2329⟩,⟨Z3144,(R Z7152 u7 7),Z3144,Z3144⟩⟩,⟨⟨Z1022,Z5143,Z1022,Z1022⟩,⟨Z1832,Z5848,Z1832,Z1832⟩,⟨(R u112 Z2473 112),(R (R Z6749 u4 4) u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3380,Z7276,Z3380,Z3380⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5303,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2021,Z6096,Z2021,Z2021⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z6860 u4 4) u68 68),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,⟨Z3666,(R Z7495 u19 19),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7512,(R u65 Z23 65)⟩,⟨Z1283,Z5308,Z1283,Z1283⟩,⟨Z2028,(R (R Z6118 u7 7) u19 19),Z2028,Z2028⟩,⟨Z2789,(R (R Z6866 u4 4) u68 68),Z2789,Z2789⟩⟩,⟨⟨Z491,Z3874,(R Z7619 u19 19),Z491⟩,⟨(R u32 Z1432 32),Z5556,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2182,Z6364,Z2182,Z2182⟩,⟨Z2995,(R (R Z7073 u7 7) u35 35),Z2995,Z2995⟩⟩,⟨⟨Z706,Z4965,Z7816,Z706⟩,⟨(R u96 Z1602 96),Z5738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2334,(R Z6592 u35 35),Z2334,Z2334⟩,⟨(R Z3156 u117 117),(R Z7159 u7 7),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z1038 u68 68),Z5148,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1846,Z5855,Z1846,Z1846⟩,⟨(R u112 Z2478 112),(R (R Z6756 u4 4) u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3399,Z7291,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z285,Z3761,Z7543,Z285⟩,⟨Z1314,Z5386,Z1314,Z1314⟩,⟨(R u112 Z2070 112),(R Z6160 u7 7),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6894 u7 7),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u11 (R u3 Z517 3) 11),Z4236,(R Z7703 u35 35),(R u11 (R u3 Z517 3) 11)⟩,⟨(R Z1488 u21 21),Z5618,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2227,Z6400,Z2227,Z2227⟩,⟨Z3032,(R Z7092 u7 7),Z3032,Z3032⟩⟩,⟨⟨Z774,Z5046,Z774,Z774⟩,⟨(R u96 Z1648 96),Z5772,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),Z6632,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3210 u118 118),Z7198,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u85 Z1126 85),Z5184,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1899,Z5872,Z1899,Z1899⟩,⟨(R u113 Z2552 113),(R (R Z6791 u4 4) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3451,(R Z7417 u19 19),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z346,Z3818,(R (R Z7579 u19 19) u35 35),Z346⟩,⟨Z1347,Z5440,Z1347,Z1347⟩,⟨Z2125,Z6212,Z2125,Z2125⟩,⟨(R u113 Z2924 113),(R Z6967 u19 19),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z621,Z4763,(R Z7740 u35 35),Z621⟩,⟨Z1515,Z5649,Z1515,Z1515⟩,⟨(R u48 Z2261 48),(R Z6440 u19 19),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3077,(R Z7121 u7 7),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5066,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z5800,Z1723,Z1723⟩,⟨(R u112 Z2389 112),Z6700,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3259,(R Z7223 u19 19),Z3259,Z3259⟩⟩,⟨⟨(R u85 Z1188 85),Z5242,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1951,(R (R Z5962 u4 4) u68 68),Z1951,Z1951⟩,⟨Z2668,(R (R (R Z6815 u4 4) u19 19) u68 68),Z2668,Z2668⟩,⟨Z3553,(R Z7455 u35 35),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z3855,(R (R Z7598 u19 19) u35 35),(R u65 Z440 65)⟩,⟨Z1395,Z5491,Z1395,Z1395⟩,⟨Z2154,Z6318,Z2154,Z2154⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7039 u7 7),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4898,(R Z7793 u35 35),(R Z665 u69 69)⟩,⟨(R u96 Z1558 96),Z5694,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2308,(R Z6536 u35 35),Z2308,Z2308⟩,⟨Z3108,(R (R Z7139 u7 7) u35 35),Z3108,Z3108⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5110,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1760,Z5832,Z1760,Z1760⟩,⟨(R u112 Z2433 112),(R (R (R (R Z6735 u4 4) u7 7) u19 19) u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3326,(R Z7261 u35 35),Z3326,Z3326⟩⟩,⟨⟨(R u96 Z1232 96),Z5266,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2006,Z6044,Z2006,Z2006⟩,⟨(R u49 Z2698 49),(R (R Z6847 u4 4) u68 68),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3632,Z7476,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3699,Z7518,(R u65 Z67 65)⟩,⟨Z1293,Z5323,Z1293,Z1293⟩,⟨(R u48 Z2041 48),(R (R Z6134 u7 7) u35 35),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2807,(R (R Z6872 u4 4) u68 68),Z2807,Z2807⟩⟩,⟨⟨Z500,Z3878,(R Z7629 u19 19),Z500⟩,⟨(R u96 Z1446 96),Z5583,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2186,Z6372,Z2186,Z2186⟩,⟨Z2999,(R Z7078 u7 7),Z2999,Z2999⟩⟩,⟨⟨Z716,Z4987,Z7828,Z716⟩,⟨(R u96 Z1606 96),Z5743,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2339,(R Z6598 u35 35),Z2339,Z2339⟩,⟨Z3165,(R Z7167 u7 7),Z3165,Z3165⟩⟩,⟨⟨(R u85 Z1070 85),Z5159,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1856,Z5859,Z1856,Z1856⟩,⟨(R u112 Z2482 112),(R (R Z6761 u4 4) u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3420,Z7403,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z289,Z3765,Z7549,Z289⟩,⟨Z1325,Z5399,Z1325,Z1325⟩,⟨Z2083,(R Z6168 u7 7),Z2083,Z2083⟩,⟨(R u54 Z2843 54),(R Z6899 u7 7),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u11 (R u3 Z521 3) 11),Z4620,Z7708,(R u11 (R u3 Z521 3) 11)⟩,⟨Z1499,Z5623,Z1499,Z1499⟩,⟨(R Z2237 u75 75),(R Z6420 u19 19),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3041,(R (R Z7097 u7 7) u19 19),Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5052,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5785,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),Z6644,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3225,Z7204,Z3225,Z3225⟩⟩,⟨⟨Z1138,Z5189,Z1138,Z1138⟩,⟨(R (R Z1923 u69 69) u117 117),Z5914,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z2574 u118 118),(R (R (R Z6797 u4 4) u35 35) u68 68),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3456,(R Z7422 u19 19),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3824,(R Z7584 u19 19),(R Z351 u67 67)⟩,⟨Z1354,Z5453,Z1354,Z1354⟩,⟨Z2133,Z6224,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6985,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4783,(R Z7773 u35 35),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5661,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),(R Z6498 u35 35),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3082,(R Z7126 u7 7),Z3082,Z3082⟩⟩,⟨⟨Z923,Z5070,Z923,Z923⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5806,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6712,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3264,Z7238,Z3264,Z3264⟩⟩,⟨⟨Z1192,Z5252,Z1192,Z1192⟩,⟨Z1959,(R (R Z5992 u4 4) u68 68),Z1959,Z1959⟩,⟨Z2673,(R (R (R Z6830 u4 4) u35 35) u68 68),Z2673,Z2673⟩,⟨Z3561,(R Z7460 u35 35),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z452 65),Z3860,(R (R Z7603 u19 19) u35 35),(R u65 Z452 65)⟩,⟨(R Z1407 u75 75),Z5499,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2164,Z6326,Z2164,Z2164⟩,⟨Z2978,(R (R Z7044 u7 7) u35 35),Z2978,Z2978⟩⟩,⟨⟨(R Z670 u69 69),Z4904,Z7797,(R Z670 u69 69)⟩,⟨(R u32 Z1573 32),Z5700,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,Z6556,Z2314,Z2314⟩,⟨Z3121,(R (R Z7144 u7 7) u35 35),Z3121,Z3121⟩⟩,⟨⟨Z989,Z5123,Z989,Z989⟩,⟨Z1796,Z5837,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R (R (R Z6740 u4 4) u7 7) u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,Z7265,Z3335,Z3335⟩⟩,⟨⟨(R u96 Z1241 96),Z5280,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,Z6064,Z2014,Z2014⟩,⟨(R u54 Z2742 54),(R (R (R Z6852 u4 4) u35 35) u68 68),(R u54 Z2742 54),(R u54 Z2742 54)⟩,⟨Z3639,Z7485,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3706,(R Z7533 u35 35),(R u65 Z71 65)⟩,⟨(R Z1302 u81 81),Z5362,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2048 48),(R Z6144 u7 7),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2811,(R (R Z6882 u4 4) u68 68),Z2811,Z2811⟩⟩,⟨⟨Z504,Z3882,Z7690,Z504⟩,⟨(R u96 Z1456 96),Z5594,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u11 Z2193 11),Z6380,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3018,(R (R Z7082 u7 7) u19 19),Z3018,Z3018⟩⟩,⟨⟨Z721,Z5001,Z721,Z721⟩,⟨(R u32 Z1631 32),Z5748,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2343,Z6604,Z2343,Z2343⟩,⟨(R u54 Z3176 54),(R Z7171 u7 7),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5164,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1869 u68 68),Z5863,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2487 112),(R (R (R Z6780 u4 4) u19 19) u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3434,Z7408,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z293,Z3773,Z7554,Z293⟩,⟨Z1335,Z5413,Z1335,Z1335⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6180,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u54 Z2853 54),Z6913,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R u11 (R u3 Z532 3) 11),Z4720,Z7712,(R u11 (R u3 Z532 3) 11)⟩,⟨Z1504,Z5630,Z1504,Z1504⟩,⟨(R Z2241 u75 75),(R Z6426 u19 19),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3049 u115 115),(R (R Z7101 u7 7) u19 19),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5057,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5789,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),Z6664,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3231,Z7211,Z3231,Z3231⟩⟩,⟨⟨(R u85 Z1175 85),Z5211,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1931,Z5942,Z1931,Z1931⟩,⟨Z2647,(R (R Z6805 u4 4) u68 68),Z2647,Z2647⟩,⟨Z3493,Z7438,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z3832,(R Z7589 u19 19),(R (R Z378 u4 4) u7 7)⟩,⟨Z1358,Z5472,Z1358,Z1358⟩,⟨Z2138,Z6294,Z2138,Z2138⟩,⟨(R u113 Z2939 113),(R Z7001 u35 35),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z648,Z4834,(R Z7778 u35 35),Z648⟩,⟨(R u32 Z1534 32),Z5673,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z6508,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3093,(R Z7130 u7 7),Z3093,Z3093⟩⟩,⟨⟨Z927,Z5089,Z927,Z927⟩,⟨Z1752,Z5811,Z1752,Z1752⟩,⟨(R u48 Z2409 48),(R (R Z6721 u4 4) u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7242,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u32 Z1209 32),Z5258,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1974 u118 118),(R (R Z6004 u4 4) u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2677 u115 115),(R (R Z6836 u4 4) u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3613,Z7465,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z472,Z3864,(R Z7608 u19 19),Z472⟩,⟨(R Z1411 u75 75),Z5505,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2169,Z6338,Z2169,Z2169⟩,⟨Z2984,(R Z7049 u7 7),Z2984,Z2984⟩⟩,⟨⟨Z680,Z4920,Z7802,Z680⟩,⟨(R u32 Z1577 32),Z5706,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,(R Z6570 u35 35),Z2326,Z2326⟩,⟨Z3132,(R Z7149 u7 7),Z3132,Z3132⟩⟩,⟨⟨Z1016,Z5133,Z1016,Z1016⟩,⟨(R (R Z1817 u67 67) u115 115),Z5845,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),(R (R (R Z6745 u4 4) u7 7) u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3372,Z7271,Z3372,Z3372⟩⟩,⟨⟨Z1250,Z5293,Z1250,Z1250⟩,⟨Z2018,Z6080,Z2018,Z2018⟩,⟨(R u54 Z2749 54),(R (R Z6856 u4 4) u68 68),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3660,(R (R Z7492 u19 19) u35 35),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z3756,(R Z7538 u35 35),Z262⟩,⟨Z1307,Z5370,Z1307,Z1307⟩,⟨(R u112 Z2061 112),(R Z6154 u7 7),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,(R Z6890 u7 7),Z2823,Z2823⟩⟩,⟨⟨Z508,Z3886,(R Z7697 u35 35),Z508⟩,⟨Z1476,Z5606,Z1476,Z1476⟩,⟨(R u11 Z2205 11),Z6392,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7087 u7 7),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z743 11),Z5027,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1644 96),Z5759,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2347,Z6624,Z2347,Z2347⟩,⟨Z3194,Z7191,Z3194,Z3194⟩⟩,⟨⟨(R u54 Z1113 54),Z5177,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1892 u33 33),Z5868,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2518 113),(R (R Z6786 u4 4) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3445,(R Z7413 u19 19),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3810,Z7564,(R Z297 u69 69)⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨Z2115,Z6202,Z2115,Z2115⟩,⟨(R Z2890 u118 118),(R Z6946 u19 19),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z614 u75 75),Z4751,Z7727,(R Z614 u75 75)⟩,⟨(R u85 Z1509 85),Z5640,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2254 48),(R Z6436 u19 19),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,(R (R Z7106 u7 7) u19 19),Z3054,Z3054⟩⟩,⟨⟨Z894,Z5061,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5796,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),Z6690,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3235,(R (R Z7218 u19 19) u35 35),Z3235,Z3235⟩⟩,⟨⟨Z1181,Z5230,Z1181,Z1181⟩,⟨Z1937,(R (R Z5956 u4 4) u68 68),Z1937,Z1937⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6810 u4 4) u19 19) u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3512,(R Z7444 u35 35),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z403,Z3848,(R Z7594 u19 19),Z403⟩,⟨(R u11 Z1372 11),Z5478,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨Z2144,Z6312,Z2144,Z2144⟩,⟨Z2959,Z7012,Z2959,Z2959⟩⟩,⟨⟨Z656,Z4874,(R Z7785 u35 35),Z656⟩,⟨(R u96 Z1548 96),Z5679,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2303,Z6522,Z2303,Z2303⟩,⟨Z3101,(R Z7135 u7 7),Z3101,Z3101⟩⟩,⟨⟨(R Z932 u81 81),Z5098,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1756,Z5815,Z1756,Z1756⟩,⟨(R u112 Z2429 112),(R (R Z6729 u4 4) u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7248 u35 35),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u32 Z1218 32),Z5262,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1980,(R (R Z6024 u4 4) u68 68),Z1980,Z1980⟩,⟨(R u54 (R u49 Z2686 49) 54),(R (R Z6842 u4 4) u68 68),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,⟨Z3617,Z7470,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3870,(R Z7612 u19 19),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5537,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,Z6348,Z2176,Z2176⟩,⟨Z2990,(R Z7068 u7 7),Z2990,Z2990⟩⟩,⟨⟨Z697,Z4943,Z7807,Z697⟩,⟨(R u32 Z1582 32),Z5724,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2330,(R Z6578 u35 35),Z2330,Z2330⟩,⟨Z3150,(R Z7154 u7 7),Z3150,Z3150⟩⟩,⟨⟨Z1024,Z5144,Z1024,Z1024⟩,⟨(R Z1839 u35 35),Z5849,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2474 112),(R (R Z6750 u4 4) u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3393,Z7280,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5304,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2022,Z6100,Z2022,Z2022⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z6861 u4 4) u68 68),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,⟨Z3668,(R Z7497 u19 19),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R Z7513 u35 35),(R u65 Z32 65)⟩,⟨Z1286,Z5309,Z1286,Z1286⟩,⟨(R u48 Z2032 48),(R (R Z6120 u7 7) u19 19),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2795,(R (R Z6867 u4 4) u68 68),Z2795,Z2795⟩⟩,⟨⟨Z492,Z3875,(R Z7621 u19 19),Z492⟩,⟨(R u96 Z1440 96),Z5557,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,(R Z6366 u35 35),Z2183,Z2183⟩,⟨Z2996,(R Z7074 u7 7),Z2996,Z2996⟩⟩,⟨⟨Z707,Z4979,Z7817,Z707⟩,⟨(R u96 Z1603 96),Z5739,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,(R Z6594 u35 35),Z2335,Z2335⟩,⟨(R Z3157 u117 117),(R Z7160 u7 7),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z1039 u68 68),Z5152,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1847,Z5856,Z1847,Z1847⟩,⟨(R u112 Z2479 112),(R (R Z6757 u4 4) u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3412,(R Z7398 u19 19),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z286,Z3762,Z7544,Z286⟩,⟨Z1315,Z5387,Z1315,Z1315⟩,⟨(R u112 Z2071 112),(R Z6162 u7 7),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6895 u7 7),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u11 Z518 11),Z4492,(R Z7704 u35 35),(R u11 Z518 11)⟩,⟨(R Z1490 u21 21),Z5620,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2229,(R Z6406 u19 19),Z2229,Z2229⟩,⟨Z3035,(R Z7093 u7 7),Z3035,Z3035⟩⟩,⟨⟨(R Z775 u75 75),Z5047,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1649 96),Z5779,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),Z6638,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,Z7199,Z3211,Z3211⟩⟩,⟨⟨(R u85 Z1127 85),Z5185,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1919 u69 69),(R (R Z5874 u4 4) u68 68),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2556 113),(R (R (R Z6793 u4 4) u19 19) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,(R Z7419 u19 19),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3820,(R Z7580 u19 19),(R (R Z347 u67 67) u69 69)⟩,⟨Z1348,Z5441,Z1348,Z1348⟩,⟨Z2128,Z6218,Z2128,Z2128⟩,⟨(R u113 Z2927 113),(R Z6968 u19 19),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z622,Z4767,Z7756,Z622⟩,⟨(R u32 Z1520 32),Z5651,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R Z6444 u19 19),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3078,(R Z7122 u7 7),Z3078,Z3078⟩⟩,⟨⟨Z920,Z5067,Z920,Z920⟩,⟨(R (R Z1733 u33 33) u50 50),Z5801,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z6704,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3260,(R Z7224 u19 19),Z3260,Z3260⟩⟩,⟨⟨(R u85 Z1189 85),Z5243,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1954,(R (R Z5964 u4 4) u68 68),Z1954,Z1954⟩,⟨Z2670,(R (R (R Z6816 u4 4) u19 19) u68 68),Z2670,Z2670⟩,⟨Z3555,(R Z7457 u35 35),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3856,(R (R Z7599 u19 19) u35 35),(R u65 Z441 65)⟩,⟨Z1397,Z5492,Z1397,Z1397⟩,⟨Z2156,Z6320,Z2156,Z2156⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7040 u7 7) u19 19),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4900,(R Z7794 u35 35),(R Z666 u69 69)⟩,⟨(R u96 Z1559 96),Z5695,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z6540,Z2311,Z2311⟩,⟨Z3109,(R (R Z7141 u7 7) u35 35),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5118,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1761,Z5833,Z1761,Z1761⟩,⟨(R u112 Z2434 112),(R (R (R Z6737 u4 4) u7 7) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,(R Z7262 u35 35),Z3328,Z3328⟩⟩,⟨⟨(R u96 Z1235 96),Z5267,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z6048,Z2007,Z2007⟩,⟨(R u54 Z2736 54),(R (R (R Z6848 u4 4) u35 35) u68 68),(R u54 Z2736 54),(R u54 Z2736 54)⟩,⟨Z3633,Z7477,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3701,(R Z7522 u35 35),(R u65 Z68 65)⟩,⟨Z1296,Z5353,Z1296,Z1296⟩,⟨(R u48 Z2044 48),(R (R Z6136 u7 7) u35 35),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2808 u51 51),(R (R Z6873 u4 4) u68 68),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z501,Z3879,(R Z7630 u19 19),Z501⟩,⟨(R u96 Z1450 96),Z5584,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2187,Z6374,Z2187,Z2187⟩,⟨Z3005,(R Z7079 u7 7),Z3005,Z3005⟩⟩,⟨⟨Z718,Z4989,Z7829,Z718⟩,⟨(R u96 Z1607 96),Z5744,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2340,(R Z6599 u35 35),Z2340,Z2340⟩,⟨(R u54 Z3166 54),(R Z7168 u7 7),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5160,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1858,Z5860,Z1858,Z1858⟩,⟨(R u112 Z2483 112),(R (R Z6762 u4 4) u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3424,Z7404,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z290,Z3767,Z7550,Z290⟩,⟨Z1327,Z5407,Z1327,Z1327⟩,⟨Z2084,Z6174,Z2084,Z2084⟩,⟨(R u54 Z2844 54),(R Z6900 u7 7),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u11 Z522 11),Z4696,Z7709,(R u11 Z522 11)⟩,⟨(R u85 Z1500 85),Z5624,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2238 u75 75),(R Z6422 u19 19),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3044,(R (R (R Z7098 u7 7) u19 19) u35 35),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5053,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5786,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),Z6648,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3226,(R Z7206 u35 35),Z3226,Z3226⟩⟩,⟨⟨(R Z1147 u118 118),Z5192,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1924,Z5922,Z1924,Z1924⟩,⟨Z2628,(R (R Z6799 u4 4) u68 68),Z2628,Z2628⟩,⟨Z3460,(R Z7435 u35 35),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3829,(R Z7585 u19 19),(R (R Z352 u67 67) u69 69)⟩,⟨Z1355,Z5459,Z1355,Z1355⟩,⟨Z2134,Z6228,Z2134,Z2134⟩,⟨(R u113 Z2934 113),Z6986,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4812,(R Z7774 u35 35),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5668,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),(R Z6500 u35 35),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3086,(R Z7127 u7 7),Z3086,Z3086⟩⟩,⟨⟨Z924,Z5071,Z924,Z924⟩,⟨Z1749,Z5807,Z1749,Z1749⟩,⟨(R u48 Z2404 48),(R (R (R Z6713 u4 4) u7 7) u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7239 u35 35),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1193,Z5253,Z1193,Z1193⟩,⟨Z1968,(R (R (R Z5996 u4 4) u35 35) u68 68),Z1968,Z1968⟩,⟨Z2674,(R (R Z6831 u4 4) u68 68),Z2674,Z2674⟩,⟨Z3564,Z7461,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z455 u75 75),Z3861,(R (R Z7604 u19 19) u35 35),(R Z455 u75 75)⟩,⟨Z1408,Z5502,Z1408,Z1408⟩,⟨Z2165,Z6328,Z2165,Z2165⟩,⟨Z2979,(R Z7045 u7 7),Z2979,Z2979⟩⟩,⟨⟨Z671,Z4906,Z7799,Z671⟩,⟨(R u32 Z1574 32),Z5702,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,Z6560,Z2315,Z2315⟩,⟨(R Z3128 u57 57),(R Z7145 u7 7),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z1004,Z5125,Z1004,Z1004⟩,⟨(R Z1812 u115 115),Z5839,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2458 48),(R (R (R Z6741 u4 4) u7 7) u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,Z7266,Z3337,Z3337⟩⟩,⟨⟨(R u96 Z1242 96),Z5283,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2015,Z6072,Z2015,Z2015⟩,⟨(R u54 Z2743 54),(R (R (R Z6853 u4 4) u35 35) u68 68),(R u54 Z2743 54),(R u54 Z2743 54)⟩,⟨Z3641,Z7486,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3708,(R Z7535 u35 35),(R Z87 u68 68)⟩,⟨(R Z1304 u81 81),Z5363,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2050 48),(R Z6145 u7 7),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2813 u51 51),(R Z6884 u7 7),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z505,Z3883,Z7693,Z505⟩,⟨(R u96 Z1457 96),Z5597,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u11 Z2199 11),Z6386,(R u11 Z2199 11),(R u11 Z2199 11)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7084 u7 7),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z723,Z5007,Z723,Z723⟩,⟨(R u32 Z1636 32),Z5749,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2344,Z6608,Z2344,Z2344⟩,⟨Z3181,(R Z7172 u7 7),Z3181,Z3181⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5167,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1870 u68 68),Z5864,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6782 u4 4) u68 68),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3436,Z7409,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3774,Z7555,(R Z294 u69 69)⟩,⟨Z1336,Z5414,Z1336,Z1336⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6190,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2865,(R Z6933 u19 19),Z2865,Z2865⟩⟩,⟨⟨(R u11 (R Z535 u9 9) 11),Z4724,Z7714,(R u11 (R Z535 u9 9) 11)⟩,⟨Z1505,Z5634,Z1505,Z1505⟩,⟨(R u48 Z2243 48),(R Z6427 u19 19),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3050 u115 115),(R (R Z7103 u7 7) u19 19),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5792,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),Z6668,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3232,Z7213,Z3232,Z3232⟩⟩,⟨⟨(R u85 Z1177 85),Z5217,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u54 Z1932 54),Z5946,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2648,(R (R (R Z6807 u4 4) u19 19) u68 68),Z2648,Z2648⟩,⟨Z3495,Z7440,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z3842,(R Z7590 u19 19),(R Z379 u4 4)⟩,⟨Z1359,Z5473,Z1359,Z1359⟩,⟨Z2139,(R Z6300 u19 19),Z2139,Z2139⟩,⟨Z2942,(R Z7002 u35 35),Z2942,Z2942⟩⟩,⟨⟨Z650,Z4848,(R Z7779 u35 35),Z650⟩,⟨(R u32 Z1535 32),Z5674,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z6510,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3094,(R Z7131 u7 7),Z3094,Z3094⟩⟩,⟨⟨Z928,Z5093,Z928,Z928⟩,⟨Z1753,Z5812,Z1753,Z1753⟩,⟨(R u48 Z2410 48),(R (R (R Z6722 u4 4) u35 35) u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7244,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u32 Z1210 32),Z5259,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1975 u118 118),(R (R Z6008 u4 4) u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2678 u115 115),(R (R (R Z6839 u4 4) u35 35) u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3614,Z7466,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z475,Z3866,(R Z7609 u19 19),Z475⟩,⟨(R Z1412 u75 75),Z5506,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2170,Z6340,Z2170,Z2170⟩,⟨Z2985,(R Z7050 u7 7),Z2985,Z2985⟩⟩,⟨⟨Z692,Z4924,Z7804,Z692⟩,⟨(R u32 Z1578 32),Z5707,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,(R Z6571 u35 35),Z2327,Z2327⟩,⟨Z3141,(R Z7150 u7 7),Z3141,Z3141⟩⟩,⟨⟨Z1017,Z5137,Z1017,Z1017⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R (R (R Z6746 u4 4) u7 7) u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3375,Z7272,Z3375,Z3375⟩⟩,⟨⟨Z1254,Z5298,Z1254,Z1254⟩,⟨Z2019,Z6088,Z2019,Z2019⟩,⟨(R u54 Z2750 54),(R (R Z6857 u4 4) u68 68),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3661,(R Z7493 u19 19),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z3758,Z7539,Z263⟩,⟨Z1309,Z5375,Z1309,Z1309⟩,⟨(R u112 Z2064 112),(R Z6155 u7 7),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2833,(R Z6891 u7 7),Z2833,Z2833⟩⟩,⟨⟨Z509,Z4124,(R Z7699 u35 35),Z509⟩,⟨Z1478,Z5610,Z1478,Z1478⟩,⟨Z2217,Z6393,Z2217,Z2217⟩,⟨Z3028,(R Z7088 u7 7),Z3028,Z3028⟩⟩,⟨⟨(R Z748 u7 7),Z5028,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1645 96),Z5760,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2348,Z6626,Z2348,Z2348⟩,⟨(R Z3205 u118 118),(R Z7193 u35 35),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u54 Z1114 54),Z5178,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5869,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z6787 u4 4) u68 68),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,⟨Z3446,(R (R Z7414 u19 19) u35 35),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3813,Z7565,(R Z298 u69 69)⟩,⟨Z1341,Z5434,Z1341,Z1341⟩,⟨Z2119,Z6204,Z2119,Z2119⟩,⟨Z2891,(R Z6961 u19 19),Z2891,Z2891⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4755,Z7729,(R (R Z616 u68 68) u75 75)⟩,⟨(R u85 Z1510 85),Z5643,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2255 48),(R Z6437 u19 19),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3073,(R Z7118 u7 7),Z3073,Z3073⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5062,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5797,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),Z6692,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3236,(R Z7219 u19 19),Z3236,Z3236⟩⟩,⟨⟨(R u85 Z1185 85),Z5235,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u54 Z1941 54),(R (R (R Z5957 u4 4) u7 7) u68 68),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6811 u4 4) u19 19) u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3514,Z7447,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z3849,(R Z7595 u19 19),(R Z404 u68 68)⟩,⟨(R u11 Z1376 11),Z5479,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2145,(R Z6313 u35 35),Z2145,Z2145⟩,⟨Z2962,Z7015,Z2962,Z2962⟩⟩,⟨⟨Z657,Z4875,(R Z7786 u35 35),Z657⟩,⟨(R u96 Z1549 96),Z5687,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,Z6524,Z2305,Z2305⟩,⟨Z3103,(R Z7136 u7 7),Z3103,Z3103⟩⟩,⟨⟨(R Z933 u81 81),Z5100,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1757,Z5816,Z1757,Z1757⟩,⟨(R u112 Z2430 112),(R (R (R Z6731 u4 4) u7 7) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3318,(R Z7257 u35 35),Z3318,Z3318⟩⟩,⟨⟨(R u32 Z1219 32),Z5263,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1991,(R (R Z6026 u4 4) u68 68),Z1991,Z1991⟩,⟨(R u54 (R u49 Z2687 49) 54),(R (R Z6844 u4 4) u68 68),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,⟨Z3618,Z7471,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3871,(R Z7614 u19 19),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5540,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,(R Z6350 u19 19),Z2177,Z2177⟩,⟨Z2991,(R (R Z7069 u7 7) u19 19),Z2991,Z2991⟩⟩,⟨⟨Z702,Z4953,Z7812,Z702⟩,⟨(R u96 Z1599 96),Z5727,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2331,(R Z6580 u35 35),Z2331,Z2331⟩,⟨(R Z3152 u117 117),(R Z7155 u7 7),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1030,Z5145,Z1030,Z1030⟩,⟨(R (R Z1843 u4 4) u35 35),Z5850,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u112 Z2475 112),(R (R (R Z6751 u4 4) u19 19) u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3394,Z7287,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5305,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2024,(R Z6102 u7 7),Z2024,Z2024⟩,⟨(R u54 (R Z2757 u50 50) 54),(R (R Z6862 u4 4) u68 68),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,⟨Z3670,(R Z7498 u19 19),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3694,Z7514,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1290,Z5310,Z1290,Z1290⟩,⟨(R u48 Z2038 48),(R Z6126 u7 7),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2796,(R (R Z6868 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨Z495,Z3876,(R Z7622 u19 19),Z495⟩,⟨(R u96 Z1444 96),Z5558,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2184,(R Z6368 u35 35),Z2184,Z2184⟩,⟨Z2997,(R Z7075 u7 7),Z2997,Z2997⟩⟩,⟨⟨Z714,Z4982,Z7819,Z714⟩,⟨(R u96 Z1604 96),Z5741,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2336,(R Z6596 u35 35),Z2336,Z2336⟩,⟨Z3158,(R Z7161 u7 7),Z3158,Z3158⟩⟩,⟨⟨(R Z1040 u68 68),Z5156,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1850,Z5857,Z1850,Z1850⟩,⟨(R u112 Z2480 112),(R (R Z6758 u4 4) u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3417,Z7400,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z287,Z3763,Z7545,Z287⟩,⟨Z1316,Z5388,Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R Z6164 u7 7),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,(R Z6897 u7 7),Z2840,Z2840⟩⟩,⟨⟨(R u11 Z519 11),Z4512,Z7705,(R u11 Z519 11)⟩,⟨(R u85 Z1497 85),Z5621,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2232,(R Z6408 u19 19),Z2232,Z2232⟩,⟨Z3037,(R Z7094 u7 7),Z3037,Z3037⟩⟩,⟨⟨Z777,Z5049,Z777,Z777⟩,⟨(R u96 Z1650 96),Z5780,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),Z6640,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3222,Z7200,Z3222,Z3222⟩⟩,⟨⟨(R u85 Z1129 85),Z5186,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5883 u7 7),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2557 113),(R (R Z6795 u4 4) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R Z7420 u19 19),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3821,(R Z7581 u19 19),(R (R Z348 u67 67) u69 69)⟩,⟨Z1350,Z5442,Z1350,Z1350⟩,⟨Z2130,Z6220,Z2130,Z2130⟩,⟨(R u113 Z2928 113),(R Z6969 u19 19),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z628,Z4773,Z7765,Z628⟩,⟨(R u32 Z1521 32),Z5652,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6448 u19 19),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3080,(R Z7124 u7 7),Z3080,Z3080⟩⟩,⟨⟨Z921,Z5068,Z921,Z921⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5803,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2399,Z6708,Z2399,Z2399⟩,⟨Z3261,(R Z7225 u19 19),Z3261,Z3261⟩⟩,⟨⟨(R u85 Z1190 85),Z5247,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1955,(R (R Z5970 u4 4) u68 68),Z1955,Z1955⟩,⟨Z2671,(R (R (R Z6817 u4 4) u19 19) u68 68),Z2671,Z2671⟩,⟨Z3559,(R Z7458 u35 35),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z449 65),Z3858,(R (R Z7601 u19 19) u35 35),(R u65 Z449 65)⟩,⟨Z1401,Z5493,Z1401,Z1401⟩,⟨Z2159,Z6322,Z2159,Z2159⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7042 u7 7),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4901,(R Z7795 u35 35),(R Z668 u69 69)⟩,⟨(R u96 Z1560 96),Z5696,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z6544,Z2312,Z2312⟩,⟨Z3115,(R (R Z7142 u7 7) u35 35),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5120,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1762,Z5834,Z1762,Z1762⟩,⟨(R u112 Z2435 112),(R (R (R Z6738 u4 4) u7 7) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3331,(R Z7263 u35 35),Z3331,Z3331⟩⟩,⟨⟨(R u96 Z1236 96),Z5272,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2009,Z6060,Z2009,Z2009⟩,⟨(R u54 Z2737 54),(R (R (R Z6849 u4 4) u35 35) u68 68),(R u54 Z2737 54),(R u54 Z2737 54)⟩,⟨Z3635,Z7478,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3703,(R Z7531 u35 35),(R u65 Z69 65)⟩,⟨Z1299,Z5359,Z1299,Z1299⟩,⟨(R u48 Z2045 48),(R Z6138 u7 7),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2809 u51 51),(R (R Z6878 u4 4) u68 68),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z502,Z3880,(R Z7631 u19 19),Z502⟩,⟨(R u96 Z1451 96),Z5586,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,Z6376,Z2188,Z2188⟩,⟨Z3006,(R Z7080 u7 7),Z3006,Z3006⟩⟩,⟨⟨Z719,Z4993,Z719,Z719⟩,⟨(R u32 Z1628 32),Z5745,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,(R Z6600 u35 35),Z2341,Z2341⟩,⟨(R u54 Z3167 54),(R Z7169 u7 7),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5161,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1865,Z5861,Z1865,Z1865⟩,⟨(R u112 Z2484 112),(R (R Z6763 u4 4) u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3427,Z7405,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z291,Z3769,Z7551,Z291⟩,⟨Z1330,Z5408,Z1330,Z1330⟩,⟨(R (R Z2105 u9 9) u33 33),Z6176,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2846,(R Z6904 u19 19),Z2846,Z2846⟩⟩,⟨⟨(R u11 (R u3 Z529 3) 11),Z4712,Z7710,(R u11 (R u3 Z529 3) 11)⟩,⟨(R u85 Z1501 85),Z5625,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2239 u75 75),(R Z6424 u19 19),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3046 u115 115),(R (R Z7099 u7 7) u19 19),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5055,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5787,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),Z6652,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3228,Z7207,Z3228,Z3228⟩⟩,⟨⟨Z1148,Z5197,Z1148,Z1148⟩,⟨(R u54 Z1927 54),Z5926,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2645,(R (R Z6800 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3488,Z7436,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z3830,(R Z7586 u19 19),(R (R Z375 u4 4) u7 7)⟩,⟨Z1356,Z5463,Z1356,Z1356⟩,⟨Z2135,Z6230,Z2135,Z2135⟩,⟨(R u113 Z2936 113),Z6988,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z645,Z4829,(R Z7775 u35 35),Z645⟩,⟨(R u32 Z1532 32),Z5669,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),Z6504,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3087,(R (R Z7128 u7 7) u35 35),Z3087,Z3087⟩⟩,⟨⟨Z925,Z5072,Z925,Z925⟩,⟨Z1750,Z5808,Z1750,Z1750⟩,⟨(R u48 Z2405 48),(R (R Z6714 u4 4) u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7240,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1199,Z5255,Z1199,Z1199⟩,⟨(R Z1971 u118 118),(R (R Z6000 u4 4) u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2675 u115 115),(R (R Z6832 u4 4) u68 68),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3589,Z7462,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z459,Z3862,(R Z7605 u19 19),Z459⟩,⟨(R Z1409 u75 75),Z5503,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2167,Z6334,Z2167,Z2167⟩,⟨Z2982,(R Z7046 u7 7),Z2982,Z2982⟩⟩,⟨⟨Z676,Z4910,Z7800,Z676⟩,⟨(R u32 Z1575 32),Z5704,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,Z6564,Z2318,Z2318⟩,⟨(R Z3130 u57 57),(R Z7146 u7 7),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5127,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5841,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),(R (R (R Z6742 u4 4) u7 7) u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,Z7268,Z3339,Z3339⟩⟩,⟨⟨(R u96 Z1244 96),Z5284,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z6074,Z2016,Z2016⟩,⟨(R u54 Z2744 54),(R (R (R Z6854 u4 4) u35 35) u68 68),(R u54 Z2744 54),(R u54 Z2744 54)⟩,⟨Z3654,Z7487,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z3710,(R Z7536 u35 35),Z247⟩,⟨(R Z1305 u81 81),Z5368,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2053,(R Z6146 u7 7),Z2053,Z2053⟩,⟨Z2821,(R Z6887 u7 7),Z2821,Z2821⟩⟩,⟨⟨Z506,Z3884,Z7695,Z506⟩,⟨(R u96 Z1458 96),Z5601,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,Z6388,Z2201,Z2201⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7085 u7 7),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z736 11),Z5022,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u32 Z1642 32),Z5752,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2345,Z6616,Z2345,Z2345⟩,⟨Z3190,Z7188,Z3190,Z3190⟩⟩,⟨⟨Z1095,Z5173,Z1095,Z1095⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u113 Z2508 113),(R (R Z6783 u4 4) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,Z7410,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3793,Z7561,(R Z295 u69 69)⟩,⟨Z1337,Z5415,Z1337,Z1337⟩,⟨Z2110,Z6192,Z2110,Z2110⟩,⟨(R Z2887 u118 118),Z6942,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z591 u4 4),Z4732,Z7715,(R Z591 u4 4)⟩,⟨(R u85 Z1506 85),Z5636,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2248 48),(R Z6428 u19 19),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3051 u115 115),(R (R Z7104 u7 7) u19 19),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5059,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5793,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),Z6670,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3233,(R Z7216 u19 19),Z3233,Z3233⟩⟩,⟨⟨(R u85 Z1178 85),Z5221,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u54 Z1934 54),Z5950,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6808 u4 4) u19 19) u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3496,Z7441,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z382,Z3845,(R Z7591 u19 19),Z382⟩,⟨Z1360,Z5474,Z1360,Z1360⟩,⟨Z2141,Z6306,Z2141,Z2141⟩,⟨Z2946,(R Z7005 u35 35),Z2946,Z2946⟩⟩,⟨⟨Z651,Z4854,(R Z7783 u35 35),Z651⟩,⟨(R u96 Z1546 96),Z5677,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z6512,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3099,(R Z7133 u7 7),Z3099,Z3099⟩⟩,⟨⟨(R Z930 u81 81),Z5095,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1754,Z5813,Z1754,Z1754⟩,⟨(R u48 Z2411 48),(R (R Z6723 u4 4) u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7245,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u32 Z1212 32),Z5260,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1976 u118 118),(R (R Z6016 u4 4) u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2679 u115 115),(R (R Z6840 u4 4) u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3615,Z7467,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z478,Z3868,(R Z7610 u19 19),Z478⟩,⟨(R u32 Z1419 32),Z5507,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,Z6342,Z2171,Z2171⟩,⟨Z2988,(R Z7051 u7 7),Z2988,Z2988⟩⟩,⟨⟨Z694,Z4926,Z7805,Z694⟩,⟨(R u32 Z1580 32),Z5712,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2328,(R Z6572 u35 35),Z2328,Z2328⟩,⟨Z3143,(R Z7151 u7 7),Z3143,Z3143⟩⟩,⟨⟨Z1019,Z5140,Z1019,Z1019⟩,⟨Z1830,Z5847,Z1830,Z1830⟩,⟨(R u112 Z2472 112),(R (R (R Z6747 u4 4) u7 7) u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3378,Z7275,Z3378,Z3378⟩⟩,⟨⟨Z1255,Z5300,Z1255,Z1255⟩,⟨Z2020,Z6092,Z2020,Z2020⟩,⟨(R u54 Z2754 54),(R (R Z6859 u4 4) u68 68),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3665,(R Z7494 u19 19),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z3759,Z7540,Z267⟩,⟨Z1311,Z5377,Z1311,Z1311⟩,⟨(R u112 Z2065 112),(R Z6156 u7 7),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6892 u7 7) u35 35),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z510,Z4172,(R Z7701 u35 35),Z510⟩,⟨Z1482,Z5615,Z1482,Z1482⟩,⟨Z2223,Z6395,Z2223,Z2223⟩,⟨Z3029,(R Z7089 u7 7),Z3029,Z3029⟩⟩,⟨⟨(R Z771 u75 75),Z5040,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1646 96),Z5770,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),Z6628,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3206 u118 118),Z7194,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u85 Z1122 85),Z5179,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5870,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2550 113),(R (R Z6789 u4 4) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3447,(R Z7415 u19 19),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z335,Z3814,Z7566,Z335⟩,⟨Z1342,Z5436,Z1342,Z1342⟩,⟨Z2121,Z6208,Z2121,Z2121⟩,⟨(R Z2892 u118 118),(R (R Z6962 u19 19) u35 35),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z617 u68 68),Z4757,(R Z7738 u35 35),(R Z617 u68 68)⟩,⟨Z1511,Z5645,Z1511,Z1511⟩,⟨(R u48 Z2259 48),(R Z6438 u19 19),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3074,(R (R Z7119 u7 7) u35 35),Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5063,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5798,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),Z6696,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3248,(R Z7220 u19 19),Z3248,Z3248⟩⟩,⟨⟨(R u85 Z1186 85),Z5236,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u54 Z1943 54),(R (R (R Z5958 u4 4) u7 7) u68 68),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2666,(R (R (R Z6812 u4 4) u19 19) u68 68),Z2666,Z2666⟩,⟨Z3515,(R Z7453 u35 35),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z3852,(R Z7596 u19 19),(R Z405 u68 68)⟩,⟨Z1388,Z5480,Z1388,Z1388⟩,⟨Z2146,(R Z6314 u35 35),Z2146,Z2146⟩,⟨Z2965,Z7018,Z2965,Z2965⟩⟩,⟨⟨Z660,Z4888,(R Z7791 u35 35),Z660⟩,⟨(R u96 Z1556 96),Z5688,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,Z6528,Z2306,Z2306⟩,⟨Z3104,(R (R Z7137 u7 7) u35 35),Z3104,Z3104⟩⟩,⟨⟨(R Z934 u81 81),Z5101,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1758,Z5819,Z1758,Z1758⟩,⟨(R u112 Z2431 112),(R (R (R Z6733 u4 4) u7 7) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3322,(R Z7258 u35 35),Z3322,Z3322⟩⟩,⟨⟨(R u32 Z1221 32),Z5264,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2002 u7 7) u35 35),(R (R Z6028 u4 4) u68 68),(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨(R u49 Z2692 49),(R (R Z6845 u4 4) u68 68),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3619,Z7472,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z488,Z3872,(R Z7615 u19 19),Z488⟩,⟨(R u32 Z1430 32),Z5541,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,Z6360,Z2179,Z2179⟩,⟨Z2993,(R Z7071 u7 7),Z2993,Z2993⟩⟩,⟨⟨Z704,Z4957,Z7814,Z704⟩,⟨(R u96 Z1600 96),Z5733,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,(R Z6588 u35 35),Z2332,Z2332⟩,⟨(R Z3153 u117 117),(R Z7156 u7 7),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z1036 u68 68),Z5146,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1844 u4 4),Z5852,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2476 112),(R (R Z6753 u4 4) u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3395,Z7288,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5306,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2025,(R Z6110 u7 7),Z2025,Z2025⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z6863 u4 4) u68 68),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,⟨Z3672,(R Z7499 u19 19),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40255 ok40255)
