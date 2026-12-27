import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s35672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 8191345250811324891172) (lf 57349)) (node (lf 1318945) (lf 7379454319987958022172) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 98416223518740) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520101) (lf 76973062422540) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 110512261111941) (lf 3506553) (lf 999907977518104646) (lf 110512261111941)) (node (lf 6912548903) (lf 9371954888128416448552) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 12013535320) (lf 1679555) (lf 1679555)) (node (lf 2007267) (lf 78072573886478) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957885309060) (lf 1026927928699289640) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1417385) (lf 7896161336625625464904) (lf 1417385) (lf 1417385)) (node (lf 52232775720983) (lf 720650713075810312) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114816731) (lf 81371108933652) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129505521685) (lf 1135023667417153620) (lf 51129505521685) (lf 51129505521685)) (node (lf 9150449853405299277976) (lf 98415418048520) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105181121531399715726983244) (lf 5903624713299868942348) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3211535) (lf 738678305724858400) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335431) (lf 3195219) (lf 103362683502652) (lf 1335431)) (node (lf 6510092321) (lf 9298059818845317169180) (lf 6510092321) (lf 6510092321)) (node (lf 869299194305118368) (lf 135800424169504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135255434215622) (lf 6936642382528994508814) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 918828892453707908) (lf 878288798956634136) (lf 120953661915228) (lf 918828892453707908)) (node (lf 10920724715757726105608) (lf 7084387488397454164012) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7315496973) (lf 5460866824533992112136) (lf 7315496973) (lf 7315496973)) (node (lf 8121131109) (lf 999877189850349582) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143619751945) (lf 1008913530592428078) (lf 18143619751945) (lf 18143619751945)) (node (lf 93091568025198314593337364) (lf 9150611991234194735176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 7305757404690416893960) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792886373586534460) (lf 720660608680460314) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186389) (lf 1144037463741677664) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 639588116323221516) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 693631314334793740) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3424537) (lf 999887084515262496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3244383) (lf 103361475870780) (lf 4630814725)) (node (lf 2617548835) (lf 8412616104405159706654) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 98417297440804) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361843396968488) (lf 693632416530776078) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 1204243) (lf 878300893853155356) (lf 1204243) (lf 1204243)) (node (lf 128655344124066) (lf 9371972904725949218860) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695945) (lf 6051171642093026263048) (lf 1695945) (lf 1695945)) (node (lf 16443547861) (lf 8117288049742616723476) (lf 16443547861) (lf 16443547861))) (node (node (lf 720660063086346376) (lf 900827140340645946) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515699) (lf 9371972926716181774420) (lf 1515699) (lf 1515699)) (node (lf 103972048137830297584173080) (lf 8191246156226359771144) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 70927023841401) (lf 846761398247063578) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8117414157133615939732) (lf 7084252369413516525592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 95509714830349899516968988) (lf 135799081992204) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194654) (lf 6936714439023520940044) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3440943) (lf 999887085454999584) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208302727) (lf 3211631) (lf 120953661784132) (lf 11208302727)) (node (lf 99517145063587) (lf 9297969753449839362088) (lf 99517145063587) (lf 99517145063587)) (node (lf 48933166964745) (lf 12013371460) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788191944845590572) (lf 8191093037137563779086) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371454885892) (lf 878307491057238046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915460010125) (lf 7896107289032050409536) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327672078421) (lf 8117233999950018412552) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 846758101188575252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952629915) (lf 954873085252239432) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639449) (lf 9150621013826612281444) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 74774173548552) (lf 14967070931) (lf 14967070931)) (node (lf 3318163) (lf 891797395997245466) (lf 3318163) (lf 3318163))) (node (node (lf 122606352326807) (lf 8412616101106624823320) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 806234502782550030) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321437) (lf 846753704350023692) (lf 15101321437) (lf 15101321437)) (node (lf 3506491) (lf 990882084149559332) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 999889284478255140) (lf 155655)) (node (lf 2214846489) (lf 9150341751067296202780) (lf 2214846489) (lf 2214846489)) (node (lf 70922862567457) (lf 135800021352474) (lf 70922862567457) (lf 70922862567457)) (node (lf 6778560549) (lf 990868891083964428) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812293645844612) (lf 3375485) (lf 120953527566424) (lf 900812293645844612)) (node (lf 11342766215) (lf 9371972902526925963304) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 120953661784115) (lf 1794255) (lf 1794255)) (node (lf 2023651) (lf 891790798793261070) (lf 2023651) (lf 2023651))) (node (node (lf 5838725143) (lf 878300894926897196) (lf 5838725143) (lf 5838725143)) (node (lf 1466419) (lf 9298113886230101524552) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 720650714552205320) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 990873289264693268) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1035945575126450262) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341499) (lf 98415418212360) (lf 12819341499) (lf 12819341499)) (node (lf 105181121517887267174711324) (lf 7305577262904345001996) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3375377) (lf 738678308409212960) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597603) (lf 3490135) (lf 891816088902877244) (lf 1597603)) (node (lf 123705863954589) (lf 9150539909450900865052) (lf 123705863954589) (lf 123705863954589)) (node (lf 680003) (lf 98417029005344) (lf 680003) (lf 680003)) (node (lf 1108012517094375590) (lf 8117234003248553295886) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95668115988614) (lf 900827138058944536) (lf 122054381502558) (lf 95668115988614)) (node (lf 12416524453) (lf 8412616112101741101100) (lf 12416524453) (lf 12416524453)) (node (lf 6375989319) (lf 6936606350433440595976) (lf 6375989319) (lf 6375989319)) (node (lf 8389566549) (lf 78073916391438) (lf 8389566549) (lf 8389566549))) (node (node (lf 48930482233353) (lf 1144021519413788718) (lf 48930482233353) (lf 48930482233353)) (node (lf 134702591025317) (lf 9371981927318366765128) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882073) (lf 846751503984590856) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105000128700) (lf 720660611364814874) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 121508719730843) (lf 1135032463510175844) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 1112473779751305228) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451415) (lf 693631315811188748) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 891800693055733792) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 990900775847247940) (lf 10000375941)) (node (lf 15235063971) (lf 9371954882630858309662) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 103361475477555) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7305631307199385174030) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 954848888547205148) (lf 10403111059) (lf 10403111059)) (node (lf 59926403915789) (lf 9150422825756193669166) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843405) (lf 639585919782993928) (lf 1843405) (lf 1843405)) (node (lf 991351) (lf 6936714443421567451156) (lf 991351) (lf 991351))) (node (node (lf 828750302635262088) (lf 1116999922454822970) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023609) (lf 9371972927815693402198) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 990866690986934280) (lf 1794139) (lf 1794139)) (node (lf 70927023808577) (lf 846761399723458586) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1302559) (lf 8264852997332330070040) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 999897532962947084) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 8117306059743079727116) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 87969521041440) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3309935) (lf 122054381387844) (lf 13355835527)) (node (lf 99517145063557) (lf 8265006128515753967656) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899512329) (lf 16576790596) (lf 4899512329) (lf 4899512329)) (node (lf 13429788191944442740780) (lf 846754799835119630) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 117110136283283) (lf 1008913529518686238) (lf 117110136283283) (lf 117110136283283)) (node (lf 1360121175480778766) (lf 9371846814931498893376) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 102762974726248130400632900) (lf 6051225685288554807304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437688) (lf 990873288056537108) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236565) (lf 1035937878545055816) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 16576790579) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 5682236762817187397644) (lf 16846119067) (lf 16846119067)) (node (lf 3383707) (lf 84669643816986) (lf 3383707) (lf 3383707))) (node (node (lf 87421577519247) (lf 7896161310237346398232) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 78073312083982) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095008) (lf 999876089398984716) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326269) (lf 90168543969316) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 90168544296996) (lf 548883)) (node (lf 53330676293663) (lf 8412580074508629049372) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664705601568) (lf 84669777731610) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15369781412) (lf 999876090472939532) (lf 15369781412) (lf 15369781412))) (node (node (lf 122891) (lf 3383707) (lf 122053173428312) (lf 122891)) (node (lf 11745419399) (lf 9298275998224501112872) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 7382859827) (lf 1925339) (lf 1925339)) (node (lf 2056403) (lf 999877188910776334) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 1116999921515298860) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 8486466154184659615816) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 7305649318299359805448) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889492573) (lf 999880489727410196) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85835946946058649289785356) (lf 1026943873429831776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 98415418376200) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 666609717912698892) (lf 123709890928797) (lf 123709890928797)) (node (lf 3490065) (lf 8117414157129253093408) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 103362683666492) (lf 1409359877)) (node (lf 106113677893785) (lf 9298167905236374257692) (lf 106113677893785) (lf 106113677893785)) (node (lf 1859779) (lf 135800692441124) (lf 1859779) (lf 1859779)) (node (lf 8121016393) (lf 5903651735997144842254) (lf 8121016393) (lf 8121016393))) (node (node (lf 927837191354310790) (lf 1008913529116033048) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 828755251310133384) (lf 8412670155297269645356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6375989263) (lf 8117197971152999383048) (lf 6375989263) (lf 6375989263)) (node (lf 7852433461) (lf 693635712381304852) (lf 7852433461) (lf 7852433461))) (node (node (lf 84628054252200188107194376) (lf 954870335466537012) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 6936804533563976614036) (lf 8265105231896812109908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972287513) (lf 74772696825864) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089087) (lf 738675007189975066) (lf 2089087) (lf 2089087))) (node (node (lf 103914654638221) (lf 1144040762276560998) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 846775145632071692) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 720652910756888588) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490077) (lf 990879885126467616) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3309929) (lf 108860241657924) (lf 1105927)) (node (lf 29140078370853) (lf 8486276985408123666472) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 103366106546236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255299691) (lf 720654012952870926) (lf 8255299691) (lf 8255299691))) (node (node (lf 29139004497941) (lf 1026927927893983260) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548461) (lf 8412616116499787612212) (lf 1548461) (lf 1548461)) (node (lf 6107619411) (lf 639585921259388936) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 738671709997269012) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 954870336271843392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 9298185957018279116896) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 74775381344264) (lf 6241869851) (lf 6241869851)) (node (lf 70926889394241) (lf 990876586591420442) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 17044242358287) (lf 8264898033328603856920) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971885) (lf 76973196337164) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329689) (lf 738667313292935180) (lf 70925010329689) (lf 70925010329689)) (node (lf 3359031) (lf 846766895805202468) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751668233) (lf 3424627) (lf 990900775847395398) (lf 2751668233)) (node (lf 6641602578041397330052) (lf 8412616109902717845544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 647245) (lf 135802974470214) (lf 647245) (lf 647245)) (node (lf 13503584176538449985582) (lf 8191201123528620867598) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117110136316053) (lf 1144021518340046878) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745419407) (lf 8412724209487914467392) (lf 11745419407) (lf 11745419407)) (node (lf 120960574963860) (lf 8117261021547782684680) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389615707) (lf 81372450947092) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 1144024269602144328) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1112466082901360648) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057755) (lf 7305550241306580729868) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326217) (lf 990876587799576602) (lf 3326217) (lf 3326217))) (node (node (lf 122606218043535) (lf 9298113859841822457880) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 98415821029390) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 891789697939456012) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 891802893421166628) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 990895278289092668) (lf 1204357)) (node (lf 53330676293661) (lf 8265042150715703230492) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559225) (lf 87968916733984) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 76974404780044) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3211649) (lf 8590835800) (lf 81000834017453136196747268)) (node (lf 1384489) (lf 7084360466799689891884) (lf 1384489) (lf 1384489)) (node (lf 7315497029) (lf 16576938092) (lf 7315497029) (lf 7315497029)) (node (lf 1728691) (lf 8191345238716696985614) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 878307492130979886) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 9150593976835685220424) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 738665112927502344) (lf 48934106603593) (lf 48934106603593)) (node (lf 68726792364093) (lf 6051252716781923729434) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223397525) (lf 1135030259721961539) (lf 88521223397525) (lf 88521223397525)) (node (lf 1548349) (lf 98415418392584) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 6051225687487578062860) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277077) (lf 846764699466301472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 990895280705208380) (lf 2483134469)) (node (lf 1008894837821505688) (lf 9150620974244193681436) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926681079912863791333380) (lf 1112510065246175268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8120999977) (lf 693632413846421518) (lf 8120999977) (lf 8120999977))) (node (node (lf 2214699017) (lf 1135014318682636312) (lf 2214699017) (lf 2214699017)) (node (lf 102266259734690) (lf 9150593961442522431532) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695887) (lf 630578723212591112) (lf 1695887) (lf 1695887)) (node (lf 16712114357) (lf 6936696429023057936404) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954912905) (lf 1116999922052169780) (lf 88520954912905) (lf 88520954912905)) (node (lf 516153) (lf 9298167936022699835476) (lf 516153) (lf 516153)) (node (lf 66526963769369) (lf 74774173220872) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204511772894) (lf 738675008666370074) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 121506572181645) (lf 1144050657881211000) (lf 121506572181645) (lf 121506572181645)) (node (lf 33538661785629) (lf 135799081828364) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862815) (lf 8191075021639542636556) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309861) (lf 87969520877600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 7382696004) (lf 4764917767)) (node (lf 88255274414894044227608610) (lf 8412499016312405999656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964805) (lf 135802974158916) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930565189677) (lf 738668408778031118) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 83417800140907063963435012) (lf 1144021518205829148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992653) (lf 8486511179185817124916) (lf 12684992653) (lf 12684992653)) (node (lf 8043744303020015894674) (lf 6936642379230459625480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 846758099712180244) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1035935129564659776) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 9371981940512506298464) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 990866693402886152) (lf 14967087323) (lf 14967087323)) (node (lf 14167680482238152835136) (lf 84670985830426) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 88521357615247) (lf 8412526029114077249560) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 98415686975500) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555800609) (lf 8117414146134136815628) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522871) (lf 846766897281597476) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92919001325703) (lf 3375481) (lf 108860241805382) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 8412670153098246389800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876611) (lf 135802974634054) (lf 876611) (lf 876611)) (node (lf 958515) (lf 891790796243107854) (lf 958515) (lf 958515))) (node (node (lf 7822122132367603810436) (lf 900827139132686376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433773) (lf 9371954901322555981888) (lf 1433773) (lf 1433773)) (node (lf 134155184283796) (lf 6051252706886319079432) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980599019) (lf 891794097462362132) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 1026937269984591939) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 1112477078017802248) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 639588120148426764) (lf 68725987057749) (lf 68725987057749)) (node (lf 3260685) (lf 84670986174490) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627843104918) (lf 9150593950447406153752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 78073915924494) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 891789699415851020) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 999889283538681892) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 990882085223497764) (lf 155653)) (node (lf 18144022470681) (lf 7822176177757792567324) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 990890334245060628) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 76973196640268) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261243017) (lf 3539321) (lf 108860241969222) (lf 110512261243017)) (node (lf 6912598055) (lf 8486529186987256873000) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 16576938072) (lf 1794253) (lf 1794253)) (node (lf 2007251) (lf 78072708104206) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1116999921246863400) (lf 1237015) (lf 1237015)) (node (lf 1581229) (lf 8265096218100487585864) (lf 1581229) (lf 1581229)) (node (lf 103367511432038939215151126) (lf 8117288043145546956808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114816699) (lf 81371243151380) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537319477261) (lf 1144030866671910996) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 135798813392904) (lf 1531963) (lf 1531963)) (node (lf 105180088500219139439820828) (lf 6051198665889813790732) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244303) (lf 8117306070738196004896) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3375445) (lf 891816086218522684) (lf 1597575)) (node (lf 87046201075363972919820312) (lf 9371846795140289593372) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1597507) (lf 98417028988960) (lf 1597507) (lf 1597507)) (node (lf 135255434215590) (lf 666610814739972110) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1171471) (lf 878297595049787416) (lf 120954869874780) (lf 1171471)) (node (lf 11342766245) (lf 9297996777246626889772) (lf 11342766245) (lf 11342766245)) (node (lf 1810637) (lf 5682227753418909384712) (lf 1810637) (lf 1810637)) (node (lf 8121131093) (lf 999877189984567310) (lf 8121131093) (lf 8121131093))) (node (node (lf 48930482233365) (lf 1026927929101942830) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916265447589) (lf 9371972920119112007752) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 846751502642413576) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067049149) (lf 8117288053041151606810) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230805) (lf 1035953271707844708) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504365) (lf 639588120886624268) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 8117261023746805940236) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 87968178536480) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 103362683830332) (lf 9463472261)) (node (lf 6644080675) (lf 8486403080700132130846) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768226848834) (lf 98417297588260) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1621351947657871400) (lf 6051252710184853962766) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1812111379) (lf 878304192388087836) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 1843407) (lf 6936615357632695353352) (lf 1843407) (lf 1843407)) (node (lf 16443547829) (lf 720657311487754260) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278484) (lf 954870335869190202) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564857) (lf 8486511197877514797142) (lf 1564857) (lf 1564857)) (node (lf 103972048106303450790821912) (lf 891787500258377736) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 70927023841377) (lf 8117414153830718210074) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8117414157133615939724) (lf 7379400274593406222360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399665325) (lf 990868890009886732) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161129118) (lf 738667309266403340) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506479) (lf 999887085589217312) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 120954869743684) (lf 13355786375)) (node (lf 125906229436579) (lf 7084387486198430908456) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528713) (lf 16576774212) (lf 4899528713) (lf 4899528713)) (node (lf 13429720636300764741676) (lf 738668411462385678) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83418980840616371656237060) (lf 900827138461597726) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1433647) (lf 8265042170506912530496) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 666607518889443336) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712122612) (lf 846758102396534804) (lf 16712122612) (lf 16712122612))) (node (node (lf 981886983818403986) (lf 963880284506996808) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639541) (lf 9298276031209849946212) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 74775381508104) (lf 16846151899) (lf 16846151899)) (node (lf 3326211) (lf 891797397205205018) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282383) (lf 8486403077401597247512) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 1112479277443743758) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 891789696731480076) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522875) (lf 999889283538518052) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286727) (lf 3227975) (lf 999889284612472868) (lf 286727)) (node (lf 35736342749209) (lf 9371702679952213475356) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238779568160) (lf 84669643513882) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 59930162274341) (lf 990868891218182156) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 900812294652502150) (lf 3391869) (lf 120953661784152) (lf 900812294652502150)) (node (lf 15503532199) (lf 9150620980841263448104) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 135804450881628) (lf 1925327) (lf 1925327)) (node (lf 2023635) (lf 891790798927478798) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 878307491996762156) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 9371900862525073948744) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 720650715760164872) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926889607277) (lf 990873290472652820) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 51129237020685) (lf 1117010368419266646) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559963) (lf 990890333439754248) (lf 105016045559963) (lf 105016045559963)) (node (lf 105181121531399715324264476) (lf 666609716570521612) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 3408145) (lf 846764695439769632) (lf 3408145) (lf 3408145)))) (node (node (node (lf 873787397950718084) (lf 3211609) (lf 990895278289256508) (lf 873787397950718084)) (node (lf 106113677910169) (lf 9298113862040845713436) (lf 106113677910169) (lf 106113677910169)) (node (lf 811075) (lf 135800424349728) (lf 811075) (lf 811075)) (node (lf 8121016421) (lf 666610817424326670) (lf 8121016421) (lf 8121016421))) (node (node (lf 113260302033030) (lf 954846689523949592) (lf 122054381518942) (lf 113260302033030)) (node (lf 11342749833) (lf 8486403088396713525292) (lf 11342749833) (lf 11342749833)) (node (lf 7449731143) (lf 630578719186059272) (lf 7449731143) (lf 7449731143)) (node (lf 8389566517) (lf 78073916407822) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054144109948558278664) (lf 878304193998700596) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103915996881045) (lf 9298276015816687157320) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332425) (lf 846751504118808584) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104999932092) (lf 6936714446720102334490) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 88521223348365) (lf 1144039662764933220) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 806232303625043980) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 693631317019148300) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3277083) (lf 891800694397911072) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 999907975236206660) (lf 11074117765)) (node (lf 1859747) (lf 9150620975343705309214) (lf 1859747) (lf 1859747)) (node (lf 127008023060679) (lf 103366106398780) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 720654011610693646) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 59927477723149) (lf 9371846805035894243374) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843401) (lf 8117206978352254140424) (lf 1843401) (lf 1843401)) (node (lf 1040503) (lf 738671707312914452) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 9372081014206750490710) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 999873890375893000) (lf 6376104027) (lf 6376104027)) (node (lf 70927023611969) (lf 846761400931418138) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 18144022454287) (lf 8412426949922274918424) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 1112511163147206668) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051161) (lf 8191093036038052151308) (lf 53332690051161) (lf 53332690051161)) (node (lf 3473717) (lf 87969521057824) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 7382859844) (lf 13355901063)) (node (lf 125906229469349) (lf 8412580081105698816040) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286921) (lf 12013535300) (lf 5973286921) (lf 5973286921)) (node (lf 69826438291503) (lf 7305757407988951777294) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339658901) (lf 1026927928028200990) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433767) (lf 8412670166292385923136) (lf 1433767) (lf 1433767)) (node (lf 121510330785941) (lf 6936669400828223897608) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712122552) (lf 999880487445495828) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143888236557) (lf 1117002671837872200) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639513) (lf 630578718045208584) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 5903597691702104670220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 84669778034714) (lf 3211529) (lf 3211529))) (node (node (lf 105014032031887) (lf 8265096191712208519192) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 135799216046094) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 76973062258700) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 891802892078989348) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 90168544313380) (lf 548899)) (node (lf 35736342732825) (lf 9150449837458353291292) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806492703664705568800) (lf 806234503990509600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134155788370084) (lf 999876091680899084) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 221195) (lf 3441023) (lf 122054381387864) (lf 221195)) (node (lf 15503581351) (lf 9372080988917983051816) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220994) (lf 12013387884) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2056371) (lf 78072574050318) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 1135014320024813612) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 9150548940839411433544) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 738665111585325064) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889492541) (lf 81371243315220) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85837127663781805736280084) (lf 1035951066443415563) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325083) (lf 74774777528328) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218653) (lf 666609718046916620) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178773) (lf 8191201133424225517600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3195229) (lf 8191345264005464424508) (lf 2483101701)) (node (lf 123705863938201) (lf 8486529180390187106332) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042054213) (lf 891811143516471332) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121016361) (lf 6051225688587089690638) (lf 8121016361) (lf 8121016361))) (node (node (lf 1006739465) (lf 1026927927625547800) (lf 1006739465) (lf 1006739465)) (node (lf 12550791341) (lf 8412679162496524402732) (lf 12550791341) (lf 12550791341)) (node (lf 7449731087) (lf 8190984947447971807240) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 693635713723482132) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954929301) (lf 963877534721294388) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759972) (lf 9150548947436481200212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865689) (lf 990866690986770440) (lf 66526426865689) (lf 66526426865689)) (node (lf 70927023726687) (lf 8117306067439661121562) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506840682637) (lf 1135043453861691459) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 76970377764876) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025195679) (lf 7305631306099873546252) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 999887084515426336) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 120952453791812) (lf 1006706695)) (node (lf 55528357437477) (lf 9150359772062875484200) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 103362683920444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925347) (lf 720654013087088654) (lf 1925347) (lf 1925347))) (node (node (lf 46731190542357) (lf 1035935127148740636) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417357) (lf 9371846808334429126708) (lf 1417357) (lf 1417357)) (node (lf 102157552558725185994768402) (lf 639585922467348488) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2089207) (lf 738671710131486740) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897477251082) (lf 963877535526600768) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 9371972933313251541088) (lf 1564823) (lf 1564823)) (node (lf 8255168603) (lf 8191345235418162102280) (lf 8255168603) (lf 8255168603)) (node (lf 70926620958785) (lf 999883785980379162) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 34636696870927) (lf 8412471985918548705304) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971869) (lf 98415686828044) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690018337) (lf 846753700323491852) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 8117414159328276348964) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899151881) (lf 3506547) (lf 999907975236354118) (lf 4899151881)) (node (lf 8412526040113757855906) (lf 8486403086197690269736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745549) (lf 108859033698355) (lf 745549) (lf 745549)) (node (lf 13503584176538181550126) (lf 846754802519474190) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136348821) (lf 878296496611885096) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226767) (lf 8486511185782886891584) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653364884) (lf 693629116653715464) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 891794095985967124) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 963886881576763476) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 806222407751811080) (lf 16711622837) (lf 16711622837)) (node (lf 53332555816989) (lf 639588118806249484) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178765) (lf 999883786920116250) (lf 3178765) (lf 3178765))) (node (node (lf 122608365592719) (lf 8265105198911463276568) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 135799216373774) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 8117459182130410602508) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 891802893555384356) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 999902477678051388) (lf 1335429)) (node (lf 4362346521) (lf 8412616103305648078876) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 891811143248035872) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927779) (lf 5682263785514463297550) (lf 7449927779) (lf 7449927779))) (node (node (lf 112160656171140) (lf 3277185) (lf 999920070803832924) (lf 112160656171140)) (node (lf 3825541157) (lf 8264952087519248678956) (lf 3825541157) (lf 3825541157)) (node (lf 5167947789) (lf 12013535342) (lf 5167947789) (lf 5167947789)) (node (lf 9224480056518695862450) (lf 990869990595592206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642887) (lf 900827139535339566) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 9298167929425630068808) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 738665113061720072) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658419772) (lf 6936696432321592819738) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521223397517) (lf 1135030264486920288) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 74774777544712) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 6936669403027247153164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3326229) (lf 891800691847757856) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 999902478617788476) (lf 4630618117)) (node (lf 1008911880453079196) (lf 9372062967922403770396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115941660810297348) (lf 98417297424420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778593321) (lf 8117261024846317568014) (lf 6778593321) (lf 6778593321))) (node (node (lf 149535728975884) (lf 1144021517937393688) (lf 149535728975884) (lf 149535728975884)) (node (lf 128654538801314) (lf 8486529189186280128556) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972615) (lf 5460875831733246869512) (lf 14966972615) (lf 14966972615)) (node (lf 16980549861) (lf 720657308803399700) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349909) (lf 1135014320561684532) (lf 101715631349909) (lf 101715631349909)) (node (lf 466967) (lf 8486529211176512684116) (lf 466967) (lf 466967)) (node (lf 66526426767385) (lf 74775381180424) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204511772862) (lf 738675009874329626) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 121508719730837) (lf 1144052856904466556) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 891811141905858572) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 720652913441243148) (lf 140202699579551) (lf 140202699579551)) (node (lf 3424553) (lf 990879886200242208) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 8590655556) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 6862999535715749363752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 12013207620) (lf 4899528773) (lf 4899528773)) (node (lf 68726792478765) (lf 7305649321597894688782) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980732527781374738436) (lf 878294296917508126) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 9150611980239078457396) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 666607516205088776) (lf 1744981) (lf 1744981)) (node (lf 8121131097) (lf 8117414150532183326740) (lf 8121131097) (lf 8121131097))) (node (node (lf 120409073901723) (lf 1116999922857476160) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 9298276029010826690656) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 999873891315466248) (lf 14832853203) (lf 14832853203)) (node (lf 3162371) (lf 891797394520850458) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282395) (lf 7822320290746845429784) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 135799082319884) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 8191201122429109239820) (lf 70925010313249) (lf 70925010313249)) (node (lf 3359035) (lf 846766898489557028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370119) (lf 3408249) (lf 990900776921169990) (lf 110511187370119)) (node (lf 8412526040113757855876) (lf 8412724196293774934056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 120958292295768) (lf 876635) (lf 876635)) (node (lf 111830139851395718072385586) (lf 78071231709198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309074) (lf 954870334661230632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1433769) (lf 9298185939426093072448) (lf 1433769) (lf 1433769)) (node (lf 1761367) (lf 6936696422425988169736) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 891794098670321684) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 1026937276360065108) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 806234502379896840) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 639588120282644492) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293453) (lf 6936714450018637217824) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104910) (lf 9371954879332323426328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 78073916481550) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 891789700623810572) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 90167201955876) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 990882085357715492) (lf 286725)) (node (lf 2214846493) (lf 8412471988117571960860) (lf 2214846493) (lf 2214846493)) (node (lf 17114325151) (lf 81371242848276) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 76974404599820) (lf 7315693637) (lf 7315693637))) (node (node (lf 756688309476966532) (lf 3187075) (lf 108860241985606) (lf 756688309476966532)) (node (lf 11342766243) (lf 9150611973642008690728) (lf 11342766243) (lf 11342766243)) (node (lf 1925325) (lf 120958292426844) (lf 1925325) (lf 1925325)) (node (lf 2007219) (lf 78073916063758) (lf 2007219) (lf 2007219))) (node (node (lf 2080579607) (lf 1135014319756378152) (lf 2080579607) (lf 2080579607)) (node (lf 1581225) (lf 8412670170690432434248) (lf 1581225) (lf 1581225)) (node (lf 103367511432038939215052822) (lf 8191075019440519381000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 81372451110932) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521677) (lf 1008923977362178134) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751533025091634) (lf 891787497708085256) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105181121531399715726983196) (lf 6936642381429482881036) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3260687) (lf 738678307067035680) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3539285) (lf 8117459208518689669180) (lf 1335443)) (node (lf 88521357631641) (lf 8412670146501176623132) (lf 88521357631641) (lf 88521357631641)) (node (lf 565315) (lf 135800424333344) (lf 565315) (lf 565315)) (node (lf 1108012517094375590) (lf 7305577264003856629774) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3154370575) (lf 878300893584719896) (lf 120954869891164) (lf 3154370575)) (node (lf 92919941079177) (lf 8412580083304722071596) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679501) (lf 5903588682303826657288) (lf 1679501) (lf 1679501)) (node (lf 8121131061) (lf 999877191192526862) (lf 8121131061) (lf 8121131061))) (node (node (lf 31337759285257) (lf 1116999921649516590) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916265447573) (lf 9150620998433449492552) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 8117414143935113560072) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664395965) (lf 720660610022637594) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 1117018059967332419) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504349) (lf 1112467182681440268) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701915) (lf 8191048000041778364428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 87968312754208) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 103362683846716) (lf 10000343173)) (node (lf 11208532131) (lf 9371846796239801221150) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 103366106382396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843396739112) (lf 6936696425724523053070) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 10134659219) (lf 878307490923020316) (lf 10134659219) (lf 10134659219)) (node (lf 33538124849165) (lf 9371981911925203976236) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101173961) (lf 639585918440816648) (lf 15101173961) (lf 15101173961)) (node (lf 16443416757) (lf 720657311621971988) (lf 16443416757) (lf 16443416757))) (node (node (lf 828746454143238280) (lf 1008913531397734458) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515687) (lf 9150593984532266614870) (lf 1515687) (lf 1515687)) (node (lf 103972048137830297584074776) (lf 891787500392595464) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 70927023841345) (lf 8191201130125690634266) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8117414155484147122316) (lf 7822122132363240767512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399665309) (lf 990868891822161932) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918370892693662) (lf 7305649320498383061004) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3375413) (lf 999887086797176864) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3260783) (lf 122053039210564) (lf 10134610055)) (node (lf 99517413531813) (lf 8412553059507934543912) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286981) (lf 7382532147) (lf 5973286981) (lf 5973286981)) (node (lf 13429788191944845393964) (lf 738668411596603406) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 117108257235091) (lf 117108257235091)) (node (lf 61026049777679) (lf 8486403099391829803072) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 666607519023661064) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 891794094777991188) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 981886983952621714) (lf 1008916280780783688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543145) (lf 9372063007504822370404) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 74775381524488) (lf 14967070875) (lf 14967070875)) (node (lf 3514795) (lf 990876586591584282) (lf 3514795) (lf 3514795))) (node (node (lf 122606352326799) (lf 9150485864056349065240) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592303) (lf 78069889392654) (lf 4362592303) (lf 4362592303)) (node (lf 15101321377) (lf 76971720081420) (lf 15101321377) (lf 15101321377)) (node (lf 3178813) (lf 90167201792036) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 999889285820432420) (lf 548871)) (node (lf 53328528793625) (lf 9371720694350722990108) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806492703664705601592) (lf 84670382178330) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16376439010) (lf 990868892426141708) (lf 16376439010) (lf 16376439010))) (node (node (lf 900812294652502148) (lf 3416479) (lf 120954869743704) (lf 900812294652502148)) (node (lf 11745419427) (lf 9298194933431208296488) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 135804585082974) (lf 1794243) (lf 1794243)) (node (lf 2023603) (lf 891790800135438350) (lf 2023603) (lf 2023603))) (node (node (lf 10671562903) (lf 1008913530458210348) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 8265105225299742343240) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 6936714436824497684488) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732019293) (lf 999880488385232916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107355) (lf 1112510063367127048) (lf 12685107355) (lf 12685107355)) (node (lf 139103053766869) (lf 8117234002149041668108) (lf 139103053766869) (lf 139103053766869)) (node (lf 3440913) (lf 7305757417884556427296) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3227993) (lf 103361341489212) (lf 1089541)) (node (lf 123705863954585) (lf 8412724189696705167388) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 846775147242684452) (lf 1630403) (lf 1630403)) (node (lf 6913040457) (lf 666610817558544398) (lf 6913040457) (lf 6913040457))) (node (node (lf 113261375774854) (lf 954870333587488792) (lf 113261375774854) (lf 113261375774854)) (node (lf 101716168319113) (lf 9298059827641410191404) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 7305541231908302716936) (lf 5302181903) (lf 5302181903)) (node (lf 7852564565) (lf 693635711039127572) (lf 7852564565) (lf 7852564565))) (node (node (lf 84628054252200188107210772) (lf 878307492533633076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 134702859460773) (lf 9372062992111659581512) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769429) (lf 846751505326768136) (lf 66526963769429) (lf 66526963769429)) (node (lf 1139548161054572732) (lf 738675005847797786) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914654638229) (lf 1117019164512288870) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977645) (lf 806234502648332300) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 6051252709085342334988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326235) (lf 891800694532128800) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 108858899480644) (lf 11074183301)) (node (lf 1351717) (lf 8264916056523206393896) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 135802303397948) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742819) (lf 8117288046444081840142) (lf 7315742819) (lf 7315742819))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1351112876580175884) (lf 9150593962542034059310) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 123159128408264) (lf 8190993954647226564616) (lf 123159128408264) (lf 123159128408264)) (node (lf 974951) (lf 738671708655091732) (lf 974951) (lf 974951))) (node (node (lf 32437673631771) (lf 1144021520219095098) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466535) (lf 8486529217773582450784) (lf 1466535) (lf 1466535)) (node (lf 6241869907) (lf 74774039166984) (lf 6241869907) (lf 6241869907)) (node (lf 70926889590881) (lf 891797393312874522) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 52229017165851) (lf 9297870665461944008728) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 98415686811660) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329693) (lf 738667311950757900) (lf 70925010329693) (lf 70925010329693)) (node (lf 3506485) (lf 846766894463025188) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13356032135) (lf 3359091) (lf 8590819396) (lf 13356032135)) (node (lf 125906229502117) (lf 9150449844055423057960) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 16576938052) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538450182222) (lf 846754801177296910) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108525703317) (lf 1116999920575774750) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564847) (lf 8265105220901695832128) (lf 1564847) (lf 1564847)) (node (lf 134705007206549) (lf 693629113969360904) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 81371108769812) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477275) (lf 1135017065582231619) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 806221308240166920) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 6051171644292049518604) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 84670985994266) (lf 3260681) (lf 3260681))) (node (node (lf 122606218076303) (lf 8412670144302153367576) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 990890333842407438) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 76973196476428) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 8117459195324550135844) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 891816085010546748) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 7822320292945868685340) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664571351072) (lf 1112479278651703328) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 134155788370084) (lf 76973196804108) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1155085) (lf 3539327) (lf 7382859864) (lf 1155085)) (node (lf 15503515783) (lf 8412499018511429255212) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 16576790636) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 78072708268046) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 878300895061114926) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 9371909869724328706120) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 8117306057544056471560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889361469) (lf 81372451274772) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 85837127663781805736280076) (lf 1035951072684589152) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16845856923) (lf 135798813720584) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717661) (lf 666609719254876172) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195157) (lf 846764698124124192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 990895279363031100) (lf 4630585349)) (node (lf 123708011454621) (lf 9150611967044938924060) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115943860034904130) (lf 98417297260580) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912811049) (lf 6936669404126758780942) (lf 6912811049) (lf 6912811049))) (node (node (lf 2214715405) (lf 1035935126880305176) (lf 2214715405) (lf 2214715405)) (node (lf 15772115117) (lf 8412724198492798189612) (lf 15772115117) (lf 15772115117)) (node (lf 1695943) (lf 630578721870413832) (lf 1695943) (lf 1695943)) (node (lf 16712114405) (lf 693635715065659412) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122774184073) (lf 1008913530995081268) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 8412724220483030745172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769417) (lf 999873890375729160) (lf 66526963769417) (lf 66526963769417)) (node (lf 115457138711704186634747966) (lf 8191093043734633545754) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121508719763613) (lf 1135043458626453624) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 98415686483980) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862871) (lf 720652912099065868) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195173) (lf 87968178700320) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 122052099637316) (lf 4764803079)) (node (lf 55528894308389) (lf 9297933724652820332584) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 135802303545404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 720654014295048206) (lf 2056427) (lf 2056427))) (node (node (lf 46732801155093) (lf 1116999920441557020) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 8412670159695316156468) (lf 12684992677) (lf 12684992677)) (node (lf 14430150867) (lf 5903624711100845686792) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 738671711339446292) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957988797898440714) (lf 1008913531800387648) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 9150621011627589025888) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 990866692060708872) (lf 6376087579) (lf 6376087579)) (node (lf 14167680482238421467232) (lf 84669643653146) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 52228882915343) (lf 7822194189957278826520) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 76973800800268) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329633) (lf 7305757406889440149516) (lf 70925010329633) (lf 70925010329633)) (node (lf 3424567) (lf 8191201135623248773156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899282953) (lf 3539315) (lf 108858899628102) (lf 4899282953)) (node (lf 8412490009117514285188) (lf 9150485872852442087464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876621) (lf 108863664537670) (lf 876621) (lf 876621)) (node (lf 110621361574202983892762670) (lf 846754802653691918) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136283269) (lf 878300894658461736) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745419407) (lf 9150593972437638709312) (lf 11745419407) (lf 11745419407)) (node (lf 134154714497172) (lf 693629116787933192) (lf 134154714497172) (lf 134154714497172)) (node (lf 8523833403) (lf 8117459186528457113620) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069845) (lf 1008922871206674499) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 1112467182413004808) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 8117206980551277395980) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195149) (lf 84669778198554) (lf 3195149) (lf 3195149))) (node (node (lf 7010483411371519295630) (lf 9150548914451132366872) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 98415821045774) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 8191246158425383026700) (lf 15772475619) (lf 15772475619)) (node (lf 3506497) (lf 891802894763343908) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 103361341325372) (lf 1597573)) (node (lf 6509830169) (lf 8486403079600620503068) (lf 6509830169) (lf 6509830169)) (node (lf 12953559201) (lf 1112497970349654048) (lf 12953559201) (lf 12953559201)) (node (lf 7449927751) (lf 5903624714399380570126) (lf 7449927751) (lf 7449927751))) (node (node (lf 112161729912964) (lf 3309953) (lf 999920070938050652) (lf 112161729912964)) (node (lf 2751766537) (lf 9150395803058917769260) (lf 2751766537) (lf 2751766537)) (node (lf 7315628109) (lf 16576938094) (lf 7315628109) (lf 7315628109)) (node (lf 2007157) (lf 990869990729809934) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 954870335063883822) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 9371954905720602493000) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106603545) (lf 738665114269679624) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658288700) (lf 720660607338283034) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638235) (lf 1144037459110920203) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 135798813736968) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811278492) (lf 693631312992616460) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3375385) (lf 87966836359200) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3162463) (lf 999902478752006204) (lf 2483200005)) (node (lf 1008911880453079192) (lf 8412490003615593103390) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115943859833552900) (lf 135800692768804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8120770601) (lf 693632415188598798) (lf 8120770601) (lf 8120770601))) (node (node (lf 149535728975880) (lf 878288799225069596) (lf 149535728975880) (lf 149535728975880)) (node (lf 128655344124076) (lf 9150611975841031946284) (lf 128655344124076) (lf 128655344124076)) (node (lf 13893165199) (lf 5682236760618164142088) (lf 13893165199) (lf 13893165199)) (node (lf 16980549845) (lf 7305631310497920057364) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094446217) (lf 1144021519816441908) (lf 101715094446217) (lf 101715094446217)) (node (lf 516119) (lf 9150611997831264501844) (lf 516119) (lf 516119)) (node (lf 103972048137830297584173128) (lf 891787498916200456) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1148555360443547838) (lf 846761396904886298) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 121508719730829) (lf 5829873772398985314328) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 1112497969007476748) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194702) (lf 720652913575460876) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3457325) (lf 990879886334459936) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 999920069864292420) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 7084360464600666636328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 16576610372) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429613) (lf 738668410120208398) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371656237074) (lf 878297595452440606) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11611185293) (lf 9371972909123995729972) (lf 11611185293) (lf 11611185293)) (node (lf 51133264076883) (lf 7305577260705321746440) (lf 51133264076883) (lf 51133264076883)) (node (lf 8658034777) (lf 8191201126827155750932) (lf 8658034777) (lf 8658034777))) (node (node (lf 837756402579759250) (lf 1135014321366990912) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 9372063005305799114848) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 999873891449683976) (lf 16846135515) (lf 16846135515)) (node (lf 3227907) (lf 8191246166121964421146) (lf 3227907) (lf 3227907))) (node (node (lf 122606352326811) (lf 7896107267041817853976) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401632412) (lf 806232303759261710) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010280481) (lf 846753703007846412) (lf 70925010280481) (lf 70925010280481)) (node (lf 3391803) (lf 891802890871013412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325701) (lf 3424633) (lf 990900778263347270) (lf 92919001325701)) (node (lf 1368103) (lf 9150593959243499175976) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855844362) (lf 16576774232) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 2023669) (lf 990869989521653774) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 963877533915988008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581231) (lf 9371972915721065496640) (lf 1581231) (lf 1581231)) (node (lf 52232775721043) (lf 720650711733633032) (lf 52232775721043) (lf 52232775721043)) (node (lf 16980598971) (lf 990873288056700948) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 1035944475614822484) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 846751500763291656) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 639588121490604044) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326221) (lf 738678304382681120) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843072142) (lf 9150611964845915668504) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 98416223354900) (lf 12819325087) (lf 12819325087)) (node (lf 7315693667) (lf 990868890010189836) (lf 7315693667) (lf 7315693667)) (node (lf 3195205) (lf 90167336173604) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 990882086565675044) (lf 90119)) (node (lf 35736342749213) (lf 8486258964412544385052) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 98416626008090) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8191345237617185357836) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803497552822404) (lf 3219847) (lf 999920069864292440) (lf 900803497552822404)) (node (lf 11745435815) (lf 9298185926231953539112) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 135804450865244) (lf 1695939) (lf 1695939)) (node (lf 2056439) (lf 891790797451083790) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 1144021519011135528) (lf 5838675991) (lf 5838675991)) (node (lf 105564794618024) (lf 9150539933640156676168) (lf 105564794618024) (lf 105564794618024)) (node (lf 122609976631495) (lf 720650714417987592) (lf 122609976631495) (lf 122609976631495)) (node (lf 16846119099) (lf 990873289130475540) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384602653) (lf 1026938375871692886) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 891811141637423112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726917660) (lf 666609715228344332) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3326223) (lf 738678307201253408) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3424599) (lf 891816087560699964) (lf 1597587)) (node (lf 106113677910173) (lf 8486457122796149047324) (lf 106113677910173) (lf 106113677910173)) (node (lf 581699) (lf 87968312614944) (lf 581699) (lf 581699)) (node (lf 135255433986214) (lf 666610816082149390) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 81605370723245044522893318) (lf 878307490654584856) (lf 122053173543006) (lf 81605370723245044522893318)) (node (lf 11342766217) (lf 9298023798844391161900) (lf 11342766217) (lf 11342766217)) (node (lf 14832738445) (lf 6051162634893771505672) (lf 14832738445) (lf 14832738445)) (node (lf 8389566565) (lf 78072708431886) (lf 8389566565) (lf 8389566565))) (node (node (lf 48929945329673) (lf 1135014320159031342) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716973625493) (lf 9298194951023394340936) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 8191201120230085984264) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105000128732) (lf 720660610156855322) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 121506572230797) (lf 1117018065000661092) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 806229005090111500) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 693631315676971020) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 87969520713760) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 108857557303364) (lf 11074084997)) (node (lf 1351843) (lf 9150593953745941037086) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 135802303381564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843262521384) (lf 720654010268516366) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 10403094675) (lf 900827138327379996) (lf 10403094675) (lf 10403094675)) (node (lf 59927477723173) (lf 9298276000423524368428) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679561) (lf 7305550239107557474312) (lf 1679561) (lf 1679561)) (node (lf 9298276040562678857908) (lf 720657312829931540) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 828750302635278472) (lf 1026927929907249210) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515671) (lf 9371954913417183887446) (lf 1515671) (lf 1515671)) (node (lf 103972048137830297449857048) (lf 891787501600555016) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70927023808609) (lf 846761399589240858) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8117414157133615890572) (lf 8412417942723020161048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021045) (lf 1112510063635562508) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 738667310608580620) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391797) (lf 87968313081888) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 122053173428292) (lf 11208351879)) (node (lf 125905692598437) (lf 9297996775047603634216) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 12013387844) (lf 48933166948361) (lf 48933166948361)) (node (lf 110016824868412175078228012) (lf 738668412804562958) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 99516339626131) (lf 963877533244899358) (lf 99516339626131) (lf 99516339626131)) (node (lf 61027123585039) (lf 9150485886046581620800) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132995510293) (lf 5903651732698609958920) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905708437688) (lf 81369766592532) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 1026930679290298440) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 9372081021903331885156) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 5460875833932270125068) (lf 14698569883) (lf 14698569883)) (node (lf 3547567) (lf 999883785980543002) (lf 3547567) (lf 3547567))) (node (node (lf 122608365609119) (lf 9371846792941266337816) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592287) (lf 98415820701710) (lf 4362592287) (lf 4362592287)) (node (lf 15101304993) (lf 990868890010025996) (lf 15101304993) (lf 15101304993)) (node (lf 3309885) (lf 90167336009764) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 90167336337444) (lf 286739)) (node (lf 4362346527) (lf 7896071240443822080028) (lf 4362346527) (lf 4362346527)) (node (lf 96718788228421268288241696) (lf 135800021680154) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134155788370084) (lf 999876090338721804) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 106507) (lf 3539325) (lf 122053039210584) (lf 106507)) (node (lf 15503515811) (lf 9371981909726180720680) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 135804585246814) (lf 1925315) (lf 1925315)) (node (lf 2056419) (lf 990869989521817614) (lf 2056419) (lf 2056419))) (node (node (lf 10268893319) (lf 1026927928967725100) (lf 10268893319) (lf 10268893319)) (node (lf 417827) (lf 8412679177889687191624) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 738665110243147784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 999880488519450644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569869) (lf 1144031961552699403) (lf 51131384569869) (lf 51131384569869)) (node (lf 16845873339) (lf 74774038863880) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218709) (lf 8191020978444014092300) (lf 139103322218709) (lf 139103322218709)) (node (lf 3457297) (lf 846764696781946912) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3277145) (lf 103361475706940) (lf 872488965)) (node (lf 123708011454623) (lf 9150593952646429409308) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 98417297096740) (lf 1728707) (lf 1728707)) (node (lf 6913040425) (lf 666610818766503950) (lf 6913040425) (lf 6913040425))) (node (node (lf 113261375897743) (lf 963877532842246168) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416524425) (lf 9371846803936382615596) (lf 12416524425) (lf 12416524425)) (node (lf 7449862223) (lf 630578720528236552) (lf 7449862223) (lf 7449862223)) (node (lf 7852564533) (lf 7305604288900155785236) (lf 7852564533) (lf 7852564533))) (node (node (lf 84628054252200188107210760) (lf 900827139937992756) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 134702859460757) (lf 9372081006510169096264) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287332377) (lf 891787497708224520) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104597278908) (lf 7305649328194964455450) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 121506840682645) (lf 1135033563021803622) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977629) (lf 1112479277309526028) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 6936696424625011425292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391773) (lf 891800695740088352) (lf 3391773) (lf 3391773)))) (node (node (node (lf 738671712145571973) (lf 3228009) (lf 108859033698372) (lf 738671712145571973)) (node (lf 55528088969251) (lf 8412490009113151242280) (lf 55528088969251) (lf 55528088969251)) (node (lf 127008023044231) (lf 103362683437107) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 8191075022739054264334) (lf 8255283307) (lf 8255283307))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 1417381) (lf 8486367063997741006900) (lf 1417381) (lf 1417381)) (node (lf 5839167571) (lf 639585921125171208) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 8117306064141126238228) (lf 974935) (lf 974935))) (node (node (lf 85231410240267290920763402) (lf 900827140743299136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466519) (lf 9150612004428334268512) (lf 1466519) (lf 1466519)) (node (lf 8255152219) (lf 74774173384712) (lf 8255152219) (lf 8255152219)) (node (lf 70926889590849) (lf 84668301475866) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52229017165839) (lf 7379454317788934766616) (lf 52229017165839) (lf 52229017165839)) (node (lf 103915996946589) (lf 135799082156044) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051105) (lf 738667312084975628) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522869) (lf 7305757420083579682852) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3391859) (lf 8590835780) (lf 1122313)) (node (lf 125906229436549) (lf 9371810772940340330536) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490503816) (lf 108863664521286) (lf 13490503816) (lf 13490503816)) (node (lf 13503516619794991923246) (lf 8117414147233648443406) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108257235077) (lf 1135014319085289502) (lf 117108257235077) (lf 117108257235077)) (node (lf 1433743) (lf 9150548936441364922432) (lf 1433743) (lf 1433743)) (node (lf 134155184283858) (lf 693629115311538184) (lf 134155184283858) (lf 134155184283858)) (node (lf 8523849851) (lf 81371242987540) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521691) (lf 1135017070347386952) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 630578722608611336) (lf 12416622761) (lf 12416622761)) (node (lf 53332555817045) (lf 639588117464072204) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293449) (lf 990876587665358874) (lf 3293449) (lf 3293449))) (node (node (lf 122608365592731) (lf 9150539907251877609496) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 1112510063769780238) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 76974404435980) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 8191246171619522560036) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 103359999148092) (lf 1106053)) (node (lf 6509830173) (lf 7896107269240841109532) (lf 6509830173) (lf 6509830173)) (node (lf 12953575585) (lf 87965494042656) (lf 12953575585) (lf 12953575585)) (node (lf 16376438948) (lf 76974404763660) (lf 16376438948) (lf 16376438948))) (node (node (lf 3020136461) (lf 3178881) (lf 8590819416) (lf 3020136461)) (node (lf 8486285992611741450374) (lf 6862999537914772619308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241755205) (lf 12013535340) (lf 6241755205) (lf 6241755205)) (node (lf 1859763) (lf 78073916227598) (lf 1859763) (lf 1859763))) (node (node (lf 10671546503) (lf 878304193596047406) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 8486511190180933402696) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 8191093033839028895752) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329366109) (lf 81372451291156) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 1117015865977405536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 74774173081608) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344076) (lf 5903651734897633214476) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3227925) (lf 846764698258341920) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 990895279497248828) (lf 1409392645)) (node (lf 864779649745649816) (lf 9371972895929856196636) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926090784102505085681668) (lf 990890335318802468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121000009) (lf 693632412504244238) (lf 8121000009) (lf 8121000009))) (node (node (lf 2214715401) (lf 1116999920173121560) (lf 2214715401) (lf 2214715401)) (node (lf 15772115107) (lf 8486511174787770613804) (lf 15772115107) (lf 15772115107)) (node (lf 1827023) (lf 630578722004631560) (lf 1827023) (lf 1827023)) (node (lf 16712114389) (lf 6051252713483388846100) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 1026927929504596020) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 9150593983432754987092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287234073) (lf 74774039003144) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457138711704186634616894) (lf 738675008532152346) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103914386137229) (lf 1144050653250650179) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 76973800456204) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025162911) (lf 8117288045344570212364) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227941) (lf 87968312918048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 7248478276) (lf 4764852231)) (node (lf 55528894341157) (lf 9371720700947792756776) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 108863664209988) (lf 1646665) (lf 1646665)) (node (lf 68726792478821) (lf 6936714440123032567822) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611185293) (lf 8412724202890844700724) (lf 11611185293) (lf 11611185293)) (node (lf 14430134419) (lf 6051198663690790535176) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 846758098370002964) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897410068490) (lf 1026927930309902400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023591) (lf 9298194964217533874272) (lf 2023591) (lf 2023591)) (node (lf 6107586587) (lf 990866692194926600) (lf 6107586587) (lf 6107586587)) (node (lf 14167680482238421467200) (lf 84669777870874) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 88521357615255) (lf 8412490000317058220056) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 135799082172428) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313305) (lf 846753701665669132) (lf 70925010313305) (lf 70925010313305)) (node (lf 3506487) (lf 846766897147379748) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 108859033845830) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 9371846801737359360040) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 108863664685126) (lf 876623) (lf 876623)) (node (lf 1007733) (lf 846754803861651470) (lf 1007733) (lf 1007733))) (node (node (lf 6641530511650192507012) (lf 878307491728326696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226767) (lf 9298167925027583557696) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653364884) (lf 693629117995892744) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114833147) (lf 891794097328144404) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537051025421) (lf 1008922877850550356) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 806232303356608520) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 8190993956846249820172) (lf 51133398294557) (lf 51133398294557)) (node (lf 3244301) (lf 84670986158106) (lf 3244301) (lf 3244301))) (node (node (lf 8191075032088930599054) (lf 9371909843336049639448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 135799216390158) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 891789699281633292) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 990882084149723172) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 103361475543100) (lf 1204359)) (node (lf 53330676293657) (lf 9150485866255372320796) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526433) (lf 98417028825120) (lf 12953526433) (lf 12953526433)) (node (lf 7449927719) (lf 6051198666989325418510) (lf 7449927719) (lf 7449927719))) (node (node (lf 112161730035853) (lf 878287699444989976) (lf 999920072146010204) (lf 112161730035853)) (node (lf 3825541129) (lf 9297969755648862617644) (lf 3825541129) (lf 3825541129)) (node (lf 6241755149) (lf 5239505895649074839560) (lf 6241755149) (lf 6241755149)) (node (lf 8389599349) (lf 990869991937769486) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 963877534318641198) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 8486529204579442917448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 846751501300236296) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 7305631313796454940698) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506840682651) (lf 1144037459110920259) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 98415418540040) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 7305604284502109274124) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408153) (lf 990879885126303776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3211615) (lf 999902479959965756) (lf 4630683653)) (node (lf 1008911880453062808) (lf 9297933719155262193694) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630279) (lf 90167335870500) (lf 1630279) (lf 1630279)) (node (lf 1621361843396968520) (lf 693632415322816526) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 149535728959496) (lf 878297595318222876) (lf 149535728959496) (lf 149535728959496)) (node (lf 128655344107682) (lf 9298185928430976794668) (lf 128655344107682) (lf 128655344107682)) (node (lf 14966972559) (lf 5903597689503081414664) (lf 14966972559) (lf 14966972559)) (node (lf 16980549813) (lf 720657310145576980) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349897) (lf 878307492936286266) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123072213014) (lf 9298185950421209350228) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 103971162662587912732344344) (lf 8117459179931387346952) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204243140798) (lf 7305757414586021543962) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8117288054694580748428) (lf 6198808653873847435288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714816837451367415836) (lf 98415686647820) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8265145767599913156766) (lf 720652914783420428) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359023) (lf 990879887542419488) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 120953527566404) (lf 10134560903)) (node (lf 88255274414894044227608580) (lf 8412526037910170271784) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286983) (lf 135804584968260) (lf 5973286983) (lf 5973286983)) (node (lf 13429788191944845590604) (lf 8117306060842591354894) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 83418980840614172431630340) (lf 878300893987373086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12684992653) (lf 9371846811632964010042) (lf 12684992653) (lf 12684992653)) (node (lf 51133264076869) (lf 666607517547266056) (lf 51133264076869) (lf 51133264076869)) (node (lf 8120901689) (lf 846758101054357524) (lf 8120901689) (lf 8120901689))) (node (node (lf 981871590655615122) (lf 1144021520621748288) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 9372081019704308629600) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 999873892657643528) (lf 14832853147) (lf 14832853147)) (node (lf 3252619) (lf 891797395863027738) (lf 3252619) (lf 3252619))) (node (node (lf 88521357582479) (lf 8265042148516679974936) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 1112477078420455438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12987084341976450662432) (lf 846753703142064140) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3440955) (lf 90165859614756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110511187370117) (lf 3449251) (lf 999907976310145094) (lf 110511187370117)) (node (lf 3154452519) (lf 9298167911833444024360) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 12013387864) (lf 1695949) (lf 1695949)) (node (lf 2056437) (lf 999877188910612494) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957683957892) (lf 1008913530189774888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953428137) (lf 9150620994035402981440) (lf 12953428137) (lf 12953428137)) (node (lf 52232775721031) (lf 7305631303900850290696) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114816747) (lf 999880487445659668) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537319477269) (lf 1117009268907638868) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 846751504722788360) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 5682263784414951669772) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162383) (lf 7305649331493499338784) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140077751713934) (lf 7379409283991684235292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 135799618699284) (lf 17114325179) (lf 17114325179)) (node (lf 6778806341) (lf 999876089399148556) (lf 6778806341) (lf 6778806341)) (node (lf 3227973) (lf 90168544133156) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p35672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc04281e703c2107c900c06106b547fe3258670a3fb187431f51fb803e02128dcc4a703663d0e169809e90df010c04d47718fd61dc2046c6dd1631022e045801701191f4e38c858684f70cfc33d886f0fa509ce13d801b04e5156e2ad869a8fb30cfc3fc87d88f4f221c3d34f1b8ca646e26cdcf1b1b5e366c0b78dd89e373c6c0b581851e853c6e7c881791e351dd64438774a3f340643889020a3ef47dc0bd818d1c3547de71481731c7542ee18a90baa3eb25544af874712b520de41b8867100147ce2ac8598a3e316248f7c4df1d2547b62eb8e92a3d71c643324a9380864652548ca9114fe1d1c54942f785ee0d6a8f4c05d008a02128e9c59d0b321bf435e91d2a3cf1b746ff4397862a0ff41cb4f239e46060c0b681871b453c8e791818f02f6365a791cdb702ee3c8a881c6d1220547962ed8586a3c70c541cb51e18e261c6474f51df848e0afa288c6d70a21477600b91d8a3b7008413a51d9804209c28ebc16523ab007c0554a0f8a52283a3f2d0cd0fc9474e27591d1a38e1a6a8e7c5d90b054736086917ea33307b48cc51cb8ed61e564438794a39316f436b81190a211e5e43b8796a34b00dc01f8de28f4b1e9444287fa904f21fc41345c78b8e16fc05584d52349471e218865309254716329869aa2e715648b951658dae45928cbc1dd232d470e2eb8b38a383175c2c051bf8946179c26651bd804e124a8ddc56502c146e612582c0a36f011c09f82ad011946d602582d7014146ce218869aa363091c13851ab894a026a533c19b2356026a530ca67073629828d7c5cd0b0d46b602e90c4a357120c0af51a98272021a8d3c2d722411df63f5877c9067221c41951a580ca14428d1d0ed0b0d46862ac85c2a33f1af4394519d818e1cba8cdc05d0155466606391978aca057a8cac4a70366026a2e3c6d70da6171a8c9c48308fe464636b86d30b79463e1a686970c45463601a8609053a21464288438a31706d411f47ab90ce1eaa8c4c6071fbd461e16d8306a30b171441c518386320c5c0155181a19619928bfc089010e0dec0a1517d83be078c1ad485b894200dc04c90cb0cc51716422885a8b83171424485c0a2f7122c24885bea2f3045428751438da60ffc8a1473d8da61cf28bbc31301d60dc419a5175868e0d0c0ff51738bc6167240ec81d08f9444636891108dd71b443754855910e2152373c37f0dcd0e1e186814d070d45c61868386a2df0d1c1a181f48dd31b44374516d8aaa07540a847fd910e1ff28b5c80710a545a60a89167a19a1dca8b2c4d50a21223e3be87eb10091fde3fb87f9111d1f2643f87c8a2c7035419047db91221f6a8b0c1791d5918961458624a2bf1fbc205515d9d76361c0b58eac8dcb1b44372515b8da21b9a8acc6bb0e4d455e368837d0dcd455635d87288f9f1afc19b47678ece1f3a190c30b0641454e36986f70e7145463f8887d90fe21f28a7c6f70e5107ee189836d066907de0fb835303f5453635d860d0d1e1c9a8a5c7670fed1e8643f87a0a29301c4097486d8da21ae41b986e48ed31da4436867aa28f035412a8cd6a28b1fbc3e3c88d0f8d450e381873c8fa31da43e8833e8f7721fc3dd51418526189a3d1c7a110fe1fc23b2c7650f4544fe37e8726a27b0c5436987030d350cce1898332866f0c4c19b513b836a1ca21f5c3eb22731bcc1c2c30d070944de37b873aa26b06bc11f5133848e0aea898d12f01b50a5e1228296a25f20043ccc8670f3144b626a84f48e5f157c0af433186260cc2395c72f0cfe1caa895c6d70222135428751298da21ad437451018d1e183a86ac3e508260cfc86a87ec94df1b4488046178daa0a3c2fb86228c23184434086168293137c2728e28828305241a3814094db29bc534874714d9449e1a1835105614496063815e95672acc2908ab4a2471b0430651218096432288fc147028a44760d5911b8092026a88ccd710172392288bd0f50c0a214640186430ec31d84428511590ae1ffe43b87fe8a0b1b3c2825113894e01240dc809aa2230de437549d194fa1b444e8510f8a8e44363fe8887105527464e8910314f9114e2168452a2171b441be86ea89f3191c42a8887109913c6278868309f1442633f869109dd441e16e809ca17b0dec18c810b217943fe14586268dd30df437449efa1fe27bc4fa851713f1441607884f4a2070dfc375510186fe1ba287fc9e913e6146c4f549e98a4214b44f450fd852617bc31150fb8d6a1b8a87cc4390ebf1ffc3af90f790ae198a87ac4250932181401a8438a1e712643028662a1e3161c877c77921db219c41b50eb884a12643058041087143a60598e04a1cf04e407b50e58082109421c825d21c7200c3dcc8450f7143861c581db02b9437e00d90dc8dcf1acc37350dd85a6432286dc2ef015943660ec80aa90df22344374807910a201a86bc0210036022286ac8910fa1434e22e9078a1a30aac04450bf880a1bdc85f477f910a1dfa867c13706b5433644287a48f031e9c4438780a197216c422877aa193129404e50c78eee1ede43b87b6a18b12e405650c3890a122c26650c187c60c341ce83848a07133c28150bf8da616e439e50bd8daa0a2c1ad50bb87fe1c0c1cb50b986ee08c40a150b7852618a285ac28b0c4542ce1af830b04ae0eb418f50b18222143a564c3e307ca2b22857c06b08a942b61af839b0819) (ReplayFast.packedGroup 6 0x4bd62e287d6a5e70104305843ca5e3202c40a52ef84da0cca976c043034e026a975c7110bb6162a87cc60521f14ba602192d0a553030c01f92a925861e4c23990cd02a14b9e24c8436a5cb12fc971c1ed24714b862ce85990d7a1be434d4015802a201421c52df81864ad296ec70325b70ffc39d52d987fa058a93bc03f24ed466e25f81ed23354b5e3cd881ca5ab43b423e51cda39a021a295c52b0a2e1112969c80b0f514b46169809ca39f137c8e751e980ba483c15391e8a59f1df404c51e9827a47a2966c1190a254b2e02e90daa21b10dc886853ea5931aec30752c7895e1f52907c0ab241e02b2962c37106694b0e27292a9225e10da960d29501310bde3cd883a85eb0bd417b52bf83e207cc1ad520f8802483a95ec4d70a2149b62e7926ca577068c06381628a1315642cb44d98a12136295cc26300551f8e3f1867aa56f0d0c0fc52b5839a4ace2aa8150a15b12ac85652b1827a4802957c02104ed4aa627292a8a55b01b41ad52ab8186036a954c12301b54a9e3258662a54b091c8c645f9849617e2951c5cd0b014a863cb87a890e70754439529f89fe4a5a588c61d16214a7606380f704c200aa94dc0f70d8a03e294cc1e5097e466a94bc4ab0c3a110a94ac88f08714a4e07b80f90d8a0cca948c0c302e2219a947c025018209c418d80dea51b202c41a528b8ec2191a944c4ff08894a1e409883ea50b188c34a850ea4cb12ac93243958ad20e540b14101804a09d207dc101003203ea941c1d92479493e0b8924ea4ef125c93b5281897a02b293fc4e5086d49f622d9278a4f70a9c04252798c1210e293bc4e7086d49d6055806506b549ce26a850ea4e31eac23e432986520e02937c555103a1eb40a8526d8a96160a867c13f219d49162a59244a4d749a421b52658c12116c9325269900e1fea933c60908d210e2932c4390c3a1fec4038446a4c7175c36e8b36a4c30fec8f1525f8b5a4976421880ca4b71914129863ea4b3136c06d524ba496495291fc03f247d495e0318086a4ab030c0ba81508e0f1c1c1cb525386b6494608981170055493e0618150a49b06cc253809e8caf195c2c4465989ce00fc24e865b0cb2162441b921ea4971e9490f52498ff6491e2a887d4a48b172c2c147818f02029a921c82d106949069008084a47f198c88a921e8e6f1cdc3f58892a47b0664892523b8fba1fba91cc2ef015d48de2a5881ca46b137c21b5233848a00aa918c0a70c9248be171922082a715440a948958fc62252916c18b006e0262442c199110948a600d82baa43f139c21e5205826e0a9a8e9c04d243d46361678274a2db21a43375117a19a154488b8150a2d343342a88155222f00443ea51058aa2030c0aa50ad8c3a111a4f4c66f113b21a4407489b808e0aac0424891882e4812446c55510e5222e175835a826704cc09d835a910f122c15d4885818e03e2153c2a7055e0d6a43fc4bd00d202aa43bc31523a5171e25f85c690a31094428487588d2463242dc08f10b521ce01b916890e311a488b486b859e48a2433c09322d9212e3629104903314e44f44437884a10da21dc425087510f6212843c886b109421a4439884a10e2281c6cf0a051b8636486e08e6f1b2c39b47358d961cd2224c4270891055e0498156829f024c0a74155812605520a9c09302a5110e2138442888f109c22341518126054218fc30b063d029e04880a6888b109c22247f987c642b204cc08f01311f8e3fc87e28fd721fc40c476390fe1d8a00ac7eb00291fa63f587e88f5b1fac3d6479b8fd61e6a3c3c7eb0f0d134e44384d29027221c40947b5910e1ed2414c84b10511ec642587b08f23212c3c847bd90d61ef23c7c86b0f1d217e446888a8fbb22343ee47af911a1eba3dfc8910f7d2116422889c8fcf21143f3484f90ce226a417c867105d1d7643b875c907b21dc427482d90ee20b2405c8771015205e44288168fab22143ea475b910a1d6a410c88510bd207e442883c8cf721d433d481b90e619ea40cc8710cf5134e41084d2902f207c269447d903211f240ac81708f9204e40a847c8faf206c23e47d5902611f219fc7d7067d1d8e3ea833e802b1d8c00a475d8eba00523adc75b0029463e21284690c0a00d487cc49921f11b9e36886e68c4b1b54312517989ae45e289bc6d3226d450636a9140a1f71b4487d50fd8daa43f287fc6d521fd43d623490f488ab10b422a50af885a42ba39cc6d30e711cee369873a89b310bc26c46e38da21b8a39fc6d30e7d033618c80cc866b0c4c19a50b78daa42da314c6d50c51188636a8620a1671abc85950b58daa42d2311c6d50c45189e36a862688a310b422845f9886217e2858c6d72161143636b850c8a2b1b5c28a450f8dae143a289c6d70a251a36346918ea45712e48cd522985de0764057848b2265489e26d8598a44b01a425e90daa44719c42d7886590ca210e4338842a2d3023c0b880c322d20262910c2cf2265487e1ad813b064e03da90ec7fd0ed5486e13886c303f5156e2ae855aa433091c0155217855e0a9c0ed81d706b5485609f82af0109484e27f847d088a20544438808a42311fc244859881530764397823b003e032420b841f0152483e178835a90d32114434520d859e0bbc12382b92266122c32a8397015d482e3998670a4130bb49005207894e3d0a902c41f2403017c90052038472)) (q (ReplayFast.packedGroup 6 0x12cc82f906d060231846318551018602040a887ab0f4e1e1441f920320ca4fbc9c353ff9dda417c836823d20ae13c488584cb27fd020682f8eed20da0204a00d05709e2442c9ffc4e30dba2c1a9feca9b1d024fcc7d183010532014c0598deb21921294890809f005a01247f281670362066c776901d1eaa030c18e91cb024e415a8e5c0772396036254dc2af20be41ac83693f31f460bec25c90c5250202bc0f28051209a072483290ad09564fbc2a58733101a210c2d742afa7e63e8c182830105f649346f593fd055e34dc54d846f25022a6254dd1bf09722a660598e80855f179c83682af0106440c82b91bf0dba12dc58c85d120c90abe1558fe5055e49346f585e720da08fc8c581af203a0cc477682c5063a2a6454d910b0ea62a729fec457237e12d49fdd04d08be415a9fcc2b9004a058a9fbc11f0b9208f29fac11f046d4fce18082fb110f4fcc69b80b701723a044438deaa7e74fc46f580b5235a3a029f8c04321914fbe2e6906ca31710748c553ed83b608da976c4a725d94fae06481d702bd4fa61b78330a7cf0cac13853e585aa44ca9f1c6d910da191431f82990bf609ca911c0ab015a07241719222a7c312d423753df8e32192c8c053dd86e203c40a253db848a474a97cc38d057946f62b48391237948d62339234a4530bbc443d229013a005c00d8887015948a6177847f090a48a497c444588c2015427f925f08894f662a8816f02a14f5e02182d921914f560e4930ca7a7126c01d8436a7a3091c1c682be88ef0154223447188ee11c41648662a44f059c91353cf8bc213329e6c24705714f2e21b93c9906e16029e3c8030b8a197a9e2c4a526d545fe236808708a204448bf53c3823e08fa9e0c48309994efe0f2887ea64f20d419dc7ff086904c61b09326825704c419d812aa77b0d8c37052ad894a21ba035c06b25594eee36e8465160d4ee62ac84bb0b794ede1238278a76b17742e88fc08bd717ac13d53b380d212f422853b1822214429d7c3530686051a9c9c4ad272546f68de8162a75b02e47e453ab804a09da957d2af01094ea62f38598a74f13ec9bdc4ad26f54e9606188668217042c06653a38e4a18329d0c1bb01f54e7e29986a30dc14e762c791678d7a1c9a871c5b9154f101439f4aa3954639643028e62954718243038e8081df1b241b581050ec5039607780e500552a86061803702aa459c04c450f8a1e115254fc1b507b92a5e54b8aa7153e0e6c5514a97952e2a841d38a98952f0e841d88a96968b415c83a845d1a9919a608681fe8a7703c429d410f821e042c01546618cc211d43344b1fa40200aa589c31d1c452c3e4478098961b10e4871825e93eb014c02b8cac93e735a40618d6693cb045401549df963e0fd411e49dd89fe181c5874875884a21d229dc6c5066d14de29b853b13ba277c29089e493bb14a42918b188a7714dc58689dd0a722c4a29bd39d0a6e27cc29a89f48a6f14ec29b8b44a73b147c292852713f14e6e19087670cf5435613f90d4a733015c25680a6a72f006c15f5395809a03da4f7c6050c0e30ba40cc9ef10324e54291851d166d4e56599852f1689206629988190a522cc29c9c4a91d414e460bc855102a1168602b84468b37166c24185a0a71f045c0868086a71b1bf458f538ba1da162a9c4c4b909994e1e39985aea70b06f49aa5383894e4ba29c0c01901354606250918101314dfe0f381e1054d4df627f937b80ae1112901c1c903ce078405382a705c6480c1138306a6f315940ee85bea6ef0bec15d537585f243129b9d10501c20e9c2c452558aa249529b8c4e324894dbe02190dca6db20dc2c4536b88da13329b4c04921b94d9e252911c90771eb441d5365897248e29b1c13b083e08fa9b0c437106e160a9afd35b027208fa9aec1db03ae4d3c900927aa6b704e40228417083a107c9499201018a49ea9acc4a526a94d5e25c90d8a6ab0b6404f535383b248aa9a8c2d1060d4d3e09e934d864a03da9a5c48509060e340b19349804a0afa32bc65708794d1e01a846724fd4d1625c92caa687031c9a0c38d02c54cfe4368270a67b1cfc39c83430cfe1b9299dc2930c450a360159183051a0d6a37dc6f90df6124a99cc017004209e299bc1e3015d4cd625381b30b314cce37b872687eb0fd48f1528180d24a02998c6ef0e694cbe7cf87111f454cb620191368a07146c281532b8cfa1a2c27a517787a645da994c52d0dc14c9e06a812c963f05641cb4a75963e29d4539862b14e12c7e99386390c662c7a993cb250c5e2c82992c3e70e9e0da43709151081d4c8e00b8452a35f152c8d75309884e4c22906c6430ec2203a435c86b24194c8637e82bea63f0b3c12384910abe15748999261057d4c762cc85a10a921c243ea88530cc9441e0259106a2f7122c8bd85bd2637101439d52d9a5b24492054c19f01514c660cf855f0b314c5e2af8162a62b11f48768580a62706640ee91248a571114295852301b54c4625f81e501554c3e922854b25a94c3617180aea61707242e15309a15a192c97853078aa2204a937c0c324dd4c1694d869aa1f3109487c53038aca07f2977c6c325dd45b6062835a8faf45b43eb53018dfa478a97fd0e304b54bf601a849709be119c8e78837086d4be616992f8a5f749a421c41f183e202aa97cc2ef013a02b4242802105754bde2b186550925) (ReplayFast.packedGroup 6 0x5026201873ea28b102c8a2831ea80f21b413c5151a2a24ef2a02c0b51f6d500e9bf8084a803431c12e53ff86de1b0c135833688430fdc21053fd86e60cd29fdc3730d720cca9f9d3f31e4205e47d853f382d606147b253efa7de05ac0b88ebea7df3ac40be8f20a7c7128404c538f8ffe20529a5c42d085e4ec28e6c11b089a4592533c1d90336299c04d801f08fe02aa143c401010e02249c791cd027a0a1c1ad53438d6e29ba914d1032216022a901d10b220602128f1c04706460ab413851db8abe4d028c6c7250d353c6e2ac84b71e35318e2af81a918c50bd61ad82f507120ae289dc1a1268544762ce859909261c9439184eb23653c6e2f085c298c70e340b04b17834a4d2c04f4af380962bca57fc04b05c20272579c2e101412b962f284cc95b30dc41984aad80c6022254dc393057129ce271905693d3015c85649d189c614fa4e7c73320d9221e1628098888f0b4c91442af85860c1a041c0c7247a159c3978081a53613bc07c407b810201ec69b8083055e111c17c84c31d020bcc55688870bca3e8c4e780b91bd5273e82b8d371f4604a48d390c91fca012414e8141139d221e83690570dba41ac832873f0e6629dc59680712206279a261c07b1a6e2ab422382f9055e1324041807b1a6e020405980b71bd63e8c8d3809f223a3f941198eed20ae0a7409389ce888f0abc26484c3010601ec69b8081155a111c18189d11d02221c0598fa31bd608d404f49d1815e08bc4f44447860e111c826928113a1111e183906b20da10fc30e844713a33a0405982d31bd5111e86280af00ce438c3138a7315ca2ca403887450e92278c59386e716490abe041807b1a6e41ac8368081055e2a6c82684630956187402a84771012203c408877510d21d843b88ad9060e111c4e886450cda0a7439887331fca419416e84b71bd61334059848301723a042e181e51f452b6617191410ce62b943a58b169537020c03d8d37096a2a6c26684a51bd602cc1778e80953712d4041807b153634da567c74b15cd0abe041807b1a6e020417e8303055d2a6600b91da855f430c8358acf209a118c30e8477055e203c36c87610c8a4f8c54c4acf896a2a6e9408a9a953b008430b8452855f118c91082bb0c22185c53a4083a0da020c15749e9910e3e8a223d06b209a187423b88110ee2203c43488090eea0154255830713a219b43a38749088d2746161847505a60b3c6f58fe5005e026414e80b900ee059c9e18fa2888f29a457986390c4217bc57842af899601ec69b906b20da02044f4861d209a415c15782f913a237ac05c80b31f463a049df82f320ca1cfc22387330ba227ec0388a8093a3469c4e88a99853a3f92157d06b13d21874826807b1a6e4a0474082af099601ec69b8081153127a6265807b1a6e02044f48deb1533469c7f2829d05a6274686489d100923bb223bc4ab08ed27468369057024e27442ee85d71f46493482f49e980f634dc54c845700f634dc835808105de431494080170042014482690ad101e1d84322863f053a17ec8c68fe48f0b12ac4f48476888f34dc835906d20ae11bc88180b91f464efc832873f0e6617445ae40838dba415a03dc07b05f24fc46f582fd20d602046308c6305de0bb41758e810106022c86793ee810712cc171808320da115c265846d20ae41348a086dd00ae42b4407881110d21e1c3399399149602d40e49103047a3e8a03dd06b010641b404091ad1d0212cc9b78deb00f6022c22b84cb08da415c82686dd00ae42b4404880f0eea21a43b0863f0bf6111c336873320ca1e147f28a47808e4a923c2c4570c7e191426084c70996496c12a878506060b445238a4b10da2b643a58ace94972bfc3a58b54948f1884313868f1e36471c1a8856523c51e16183911115861e1431044478102022c22b863f0c8a318463184750c9248847f2803924b6095404c80b502ce3e8c11f841d083e0c0c888935b06622a72041c6190c3a413403fc4b508da018c229407ba40646b474093ef20da415c36e9103023e41ac8d68e81096604e409b808320be128c2f393f3098211b403d807f209a187402b8447101e2034434882f1496265c5668b550a8a0294310861709fe291c34a802b20ca07740664a4ba0da415c36e91030ba241942ac8a4b039216fc8b293b10b2e166434186912275292e826906b0c3a12cc8e38621135a292c249822b0c922bfc3a5866ca7e7179c58c91bf0ba212dc832520388ae4fcc82f90572406117c7d1904d096a46fa9f9d1ad1d02020c9f7c0b51f45485e2f78620a407415c22f904d250202d474040838ada41b409c813f1dda415c37584f10316175c36e84e3166e08cc51440818102020c69b8aad88d6415a54dce81099a1294157c0b31bd5020e17d808108ae0c049fd84b500c62ab2040c2af27e63e8c18082fb15363a049fe8d37010602040288057209a12d42368aad88a642d43c2c6170bea0aea041d05f20da04e404194011dd90206835906d27e63e8c1828081047e08dc26585e521c6419482b910b0e661b745964081855e417c18093fd1a6e4fc46f5849f05563f9401c906b20da4fcc7d18167010206b480e872b0e2a0b1404c8aad0ee611b440390ad209902069fe8d37055e4fcc7d1830518c2318c9ff8081242e3d52040d3f31f460c1415793fd1a6e4ffc11481c91dda059c8358a9b1d02))) (q (q (ReplayFast.packedGroup 6 0x9ca94ec0c702c949f63618332a4eb45f493a52658dae04641ad520b895e482a927c32b04e5492e02092fea47f12ac93e40838332020a91ac2cb27bd43561b290d4a45b00fc925521f809a4a72902c03f258547a624e923ea2d3024c8b451178126445a2e3c87f0b8d473e8a9941c881f1d3c207444589521112439c55510e52a860b88aa0a33b1a7c992517f808249928bcc1692551196623d865898a712646295177892e509a882c4ad26f943de01a9234a1c301149a746a38d464ca2269c42909a5205e2148816a08700fc90f503f86c6504a2d0c4ad0b4140e625a93c4a0630b549e85021894e4e127edc4a5013d3e6624c92f29e97127c9164d2d82ea44123afc4990ebe10e22fcc6530bf114ee1b8853a99231afc8bb4c8982224592639c6d722f131962168492987f116c8564c27821a07f2602c55f0b392f462af819f0b390af62a585ac851b018c8d441d7818e34b420e819922760e34168849124660afc1eb82bd03ae008400d8325051922162e693868ebb01343ae47e789be11649e943118d861832184c045235204e40cc805f11224fb2024c0450272221200acc65061201245e880b3172e02d46138c911912127c048803b002a014402b8c73096a11b454e91a9180a062c3f387991002487c2fd8609187e0c3e023940c802b00ec2128311061e1d6c3c9801518e611b403191a9180a062c3f34c9180922f4405a8c2701662e5c0488e7718e6015c7a54015802a32427a5ce7718e6324463280158942109c188830f0076181422d80149cef12d423691be98931564608c5e30b312da602693e68ebb0cac036813327290126184809127e212945cb90c9013e014c016804918ca3014212875c8fcf0c4418584e701c11d76188830f0eb61d743c987a9061a059c3f38c270366066c73b47e786220c2c09080d8877f068c8ce430986120b4c5e84309861202cc5cb430986120b3c61f430999220b4c5e8803905860c3c18583090ef61ee4303825c86130b4c5e884a1007209341688c49077e32241618b690612026405a81670312309c60285e726bd0efe1698bd116d20c241678c3f077e059c0c78185031605e46248c27180a304420e8139008a031c9ae8236877f0b4c5e8849f058600e404c877b19221f9c16183bf05a23122771c16725591ede3db90f6877f0c34185818f0e320efa73bcc11220a32226f0c55f0352167a696c19d21c1017e02f8087240a022202fc06100be433c153808a848307741204c5585a20e2417682b8848315940ce815e824b40841208de110923e640928c548a9b128c25b85e110ed0496092854c98ab02d473b4c518ba613fc25485ac909309046f081251a5a315462888491cee017425c922b26224d4c0e481df03c640fc7a585551fb6115c818902923d23b8a814d24f09ca1ea43ff93d29fb7049469688491cee0174988903f26a63d2c2aa922b039212e41208de1093600ec8d491bf1dc640e48bf924a909321240928d2d2052018c23691a91dc612d48df90390482378424d803b239e3f6c3048439100a1df491682c9208546a602291a8a39f04946969029208b11b403190d0a05340a422d8057239e1fec40390ad20894dd609c889aa1a3011c86851cf88b609046f0849b007610e48bfc6052085314e27292f2989f187442847078aa2177e24b91ce848712d42284241824a4dbc69641d38086018c25a917e824b4e6c7cc82431bc204947a581d183364b1a0d5c15f091202aa092d021024a12648214125848637849cd8f99204204949b38ee309ca40c2092d021006a049421b8467206104961218de1024a39dc25281ab02ce027c04d801726e906ae1218de127363e649b38ee3018620043cc9021006a1c1c06d41258126090c6f0939b1f32408401a8425189e314c02992c702ce06cc0d591a720723b8c7ed849709ce154406194290ff62004866875b0f3243b492a88670482036c2c181d103a6049409385dea8534e6c7cc82431bc24b1c81081b32072125c8d38fdb24cf00d493342438486410aa13c4df24894d960ec9364a7374e6c05c8de08e3b1da4444871ca36710bc8d9539b816e4e6aa12c1a70abe129425c91ab013e006400e8163056b0ad424952df82d24b7a955c1692555508e35b86e2848702cc1218e76a843109c2a584a90fa9507e2319308a737111c73b53138aca4c4a383c1272061056e0ad8706a5ff4bfc21c52c7894a3d0a93ec09100ae117c9844641845a021a121c2431fb64d1469680b910d63e622a7c54b258d090e8228243053a15369a28d2c8487181c16480390942192c33188570f6e096c12180130016097c42e877d107a1ffc4298807011e313c629941f1a5a4d1473b80b509663e643ea927d2052018c23684b508a646fc30c90390c8248b42a7854d06c61a949cd527da4fa4082a0fc0b31cee0bbc940902915cb118c8564895896e2b92424c4652061177e3e888490bbd1cd61f786f5070a225439a5233818e0572036c42d00da48ca944c4a92511507639f914307f20f72a0dc6f30e39506635783209e4705c40ba8e089b373c8c6cd54178d8a03c4962539f86d64e7aa0ac69f0dc14546083812c8fef1a948a8471b8d560c82207c3690d3e0e84379840f0fee1c6aa09c6a5063d504635f833286f30de48ad540f8a724ef635293bca81b0aac13a540b8d661b8a8b8c6f322e1) (ReplayFast.packedGroup 6 0x1c4c6268d2b18964d6a84ec6610e261c44695903708e3179c89a43098076126ca798605087220143be80990ff6201c40185c5016606b420e84712946326c64e8d65027208fc2f385e5213242948558179220a3de4842846d061111c601d849b08721fec40f88030b8a06b420e8611287e53dc331866108e211ec38894f9047e08dc2e485e70bca072484e82d10b5e1d1455254f98272440c6a782d10dba2af2a7bcd1b0272198411f87110bce4012a79c03b0936023c21282c9059653cc42486050872200c3fd85c51fb2192c259865f0faa1c2438885491fa653d62f384a3035e1672a79c2c90c2210740d686050166025c50d84cb142228b411f81391a3a53b688194eb8ea628d2a74d13b091a075a550c6110076126c5518439100620142e2877d29da53aca74809902ce1074331866108f60b445508aa929e3132c55a54e9a9da53ac20e803b09362a8c21c88030b8a184416494e91cce387c0b381b51cbe1c44a77c6590cbd53b601d849b154610e440185c529ce198c330864b1d561c4c73a54eb8076126c551843910061714308841d035a53a401d849b0872200c2e282d1083a2a9433186610c961c249e8886d157a1d3c75554e98592399c04b8a1b1422132c5168e650ea247ee325865e95431c241688aa507ba1d441c1838d1c5e2a8472042ff8272011411f841f05fe47ec94954e785920b2c72b539586564e52a72c3c702c5538e012801b01fd5386189831507ad537e168941ca72b4e545b4535f8076126c9af54dd859e0afaa6dc64b29ad53664368276a8af182ca2b90eaa9af1c4c0c49180a9ab3a5c26f8e9ea9a7062404c524f85c60c1a036c55f27d601b291ec2db249d01b60d7804d0abe48f4063806ca9a31a2430654cfa3c652eaa66c2d1156146ee0ee819d071a46eaa64d4c9047d532e18d83d8a993043411d54c78c92192c73a90311c7d5316325918ea9870b6c9ef54c1a88639d2a5fc4ff057952f601d849b0fce2c3e0c78b0ea26b04e489a54bba19e490291ac18f246952e693492e691172fb45f7888a8caf00ec0c584e723d2195c7a554b780d21142a5ac18523c934fe6a484591a7d35666a884df1ab1195e23d877921da1ddc3ff84990cad479638891e4a96700ec2cb859d09b6059c63d54b18abe06a42ce54af88ca41daa56c4651a9d52ae22d9084a3073c0c821908a850f4e14034842d008a460c1435429865650a2143c05d235a0a1c9155431834650c2284c4a30bc2142294ac0990bf64a528d0c5e3234152a61c692baa94f18247fd54a582ee05ac7ca54a38c9643ca627c605093600ec22d8c4ea84f067ca13459b835e166aa50c18b0e224602328c4a926a5154e32885530fa91c762ab871ca93f06d42cd549d8caa0aea1b6c36d06b5526e30e8f74a45b15449164a67a92a1fea0d5c1ab14cd526626f936d28d9525e41b9176a92b12bc9a9527f807e49faa49c12702ea036aa48d031071a067424881609077522441d9254a30b4614330548fa4ee20dca44548d839221fa0d5c017003207640cd81aaa90f43ac30582c7290d522e055801f01ee0db411b54898aa2139c0ba8582a90f1c64a2b548589fe25caa41c3e105660f6aa40c48908fe505c6488596a8ff505c19a86bf0b3551d62aa9308a1cb00d4090831d02fe51d4872547d893210e4a3dd1150ccd0316062802aa8f3015494454778c96153a95ac7a7256951d600780d8a8e70e0c0aa5395804a4e52a38c64b09561f52a37c64b0956204aa36c49721ed51ae27292aaa8d306044e2546789fe51729c5d27709ce06049c58800a8cb07342aa85aea8c73ec438c8f8ea8c315242e1545f8c961992a23c1ed10fd04f609e9446a8bb048c886545b818605a49025459879e09da9ecc003219a4f62a2bc8030b8a1982937c09324dd5156132836f079e0cc2886c03f09ca443293cc04124f1514e18983170d0a1a5c3068276a8a3011409a80c501f1513e0629394854b0ab4152835aa89b06840b1544b89fe16b2a24c10d06b5511e1939394a887091ca215445900e42b208ec135018a0472a21c2d516d151060dd8598a87f192c3af543d89b610d2a16c047055a50b2a1dc2d523a54e1625e9384a3af12fc0f691d6a87331cc015543782b60b02a19c55128651fa63f4885ca86b003c070543382de160aa17c247285d50c62af859ea85f0e3416a82b8a85b0c9c138542b8b8a199a2d6c1cd0aaa16b258bc0930aaa49c496f42d985b22c5a936c18124d950a606381a1272949b6273926ca84f157c0b0535381264d4a94ec565253950761c683dca8274b8424952bb8abe4aeaa06c05d00d211ba95cc26f2571040600c81008387071c94e81c2a7db43bc04c41f180ca07c29f3c55102f2161a9efc32b27a306b49e2c41d07c1483e033920ea76f0bcc057539b80d221fc0ef920ea70b1b5436b806908a93e467c8818f03163ae27c8cf9103123b029becf97031e3ef29afc18909ca31ee04c888f086d1e9693b87a524a9300e8588699219d300660184e709be3002601cc0309ca31ea9aed277111e3d2a9a9c5550fa94ce6139933905f602b29a7c055187d4aa615492a8a6530c4c18a83dea64b0c6418a8162a3ab044c08693948e5f067c0ec91d50e5d498615f92610575474e026832b276d01b60ed806d23a54bfe36e8546a5e712fc0f280aea58718743c252a98646)) (q (ReplayFast.packedGroup 6 0x2fb477046f9848e4c7c2f384a317ee166435e87290df21bf4a6e44d98076126c302843910021e6440185c50ff6107405e82c304620c241238c550cb23a645f78167036a06740598cf7048e315420e86591d32181424d808f084a192c25991fb0faa1c242a48c4d048e315420e86591d32433401d849b084a2e2c5c68ce119e2030ca4a8d53096e17947ec83d929ba0ae418d832d0646194c32a80e109b20d6a5f7c3090586091c62a8231017a107432c8e990076126c30284390ff6200c2e280b317de30e274cc04705560c3c1388313065a53443c74c398c0a0b0c24d808f084a30e467bcd571aca2fb46724c39883a19641238c550c9612cc8fd87d50e124ca49e283dd06460e3461c8c4d8e22154467b4c39971a33c41ad9495299217946a94bef8612107432c824718aa08c42f3888b299208ec38481c917de011c155830f23c609c49d183130d120d6a5f7c49b0c0a00ec21c88030b8a47ec672865f1a9e11ec3249029206233d23e5c70911151e3e02382ab299d196e9249276817b0b2c1188309049a080401d849b0cb638840928605087239d440188010c9617143cc865f17da1c243878e6f263e179c2518bf70b2e059c0cf84db1c6a030c06d80e106c20c7c3e5878f017a049c736465b858608c401d849b083a181421c88030ff620042e290cd0f32196c7178eab23f61c245f78167036a067474f8e4109ce030c69680e10706532a5f7c41d07ba222c1c1838d1d3e34b47204bed89361c440c594ee911710742f3823b09460f74a5883fd1899196e01d849b0c0a10e440087990ff6433440185c5083a0b2c1618231061210941238c5518721c2432d87111ee2059c0da819d17da38a45f78e9d1c76030ca4a8e99096e17947ec83d929ba0ae418d832d0646124432986551116038426cc60d0d36136c17d810109b13fb6035850b08a93f661c1838f029e055439d81c928c13dc6384824718aa10749e283dd26520c8c1c68c4d0cb22fbc74e8e3b06b65254a6485e51d3131362f384a3299208ec8b981fe9873091c32f91fb08f61924a638e2d29ba05c406194729543047c0714659854611c6175830684630c2401d849b1542196430284390166200c40285c50efa528c04c8231187204940c78d6508e2326c64e8c4c98730b6c1958f331ac908c601d849b0c0a10e4402877d0132059c40185c50cc21c243898c39059e08c261cc2db06564f1232ccaa10076126c32c86050872200c2e294a31cea3b54755465995420c2401d8399083a0b6c0d6832b278a0f5c384860528fa192c32c4aa186120b0c1658aa1187208c2626c1391897224444d42318076126c30284390ff6201c40185c5109201347b88417083e3f6411881af01663de46258c4d1fda34aa7ecc41f082e00ec24d86050872200c2e287fb009a023c21280b31fb2312c6268d2b02723fb615592409fb347ec3848fd89ee300ec24d860508721fec40388030b8a21242128f71035e02cc7bc8c4b189a34ac09c82ab060e0aac0268247285a0bb49204f79a3f61c447bc4f71811e02cc7b88fd91a5604e4155823f0996022a7ecc8070c9612cc8fd87d50e2215245fb8f799a4a41144f490249ee31c2439591fb0bce44d46954c3995420c2424d860505860cac0d693c50e1200ec21c88030b8a47ec3b080b31e66359438491fb18713cce02681390556476444d4c39a8860a64155864701661b746a74aa185960c2401d849b0c0a10e440185c51542212473a91fb0e121c44737931f29e92fde2f384a30b392a8601d849b06120b2c302843910061714161841d035a0cac9e283d70e1247ec32cc315065606b4a608bf705520a8c1c48133289e0d6a184c03b09362a8418486590c0a10e440188050b8a1df404c94a3187210746024ed58e26198261cc6590c0a02cc61c4d1d8e122a949e2874f10da2af261cc03b093610e440185c5294620143be809918723016602812503123c5a602c1670cc21c2438987111dc240dc0b885e7094630147a44c398076126c21c88030b8a528c402877d0132059c3088c391aca3c5c9ae817105a242947bc85e71a3a0e3411f872507ae04fc19b4c3982ce19843848711187205c468e94df1ee134762f3823f293e14ec16883e098733c2416885e7154a1d4455a465985920b2c3028659083a30e232cc60505960b2432c8c3990923f6401d849b08721fec40388030b8a192c32f87111fa602cc6868e7713d23f3a32cc2c90c0a00ec24d8439100617143fd808f084a196476a90130c9612cc32f87d5187206d40ce90071e7615c4a474c39884a023c16486592026192c01d849b0c0a10e43fd84b30faa152440185c50586197c38480b31a3a184404b88010f3243343bf8a1b07ba132c263838d145a16742b88c388cb3126c30882c30592181401d84391006171404b80b310021e643fd90cd0efe42740da819d29ee30e4388865f0c9619647694c3980763b3c61b8c391e66030c94890010bca53e411e81c903c2079c153808b060e11b417193991fd953e608f80db09ca3fdaa7bcd1b1a2a53ce32594ed8e22197a84eca1b1422132c11f94ed14590c26550803b093653cc1848605087220143be809902ce200c2e280b3213a04940c784712946326c64e935b1ac911c640185c52946359423890a4a13b00ec24d8439100a1df404c816710061714a1f909d0cc2) (q (ReplayFast.packedGroup 6 0x322c14c8605189e10e47b18a6721012bf68068ff51e7612bca3a42f180c212e4965806115fa354c0308afd08ae295417884b9277e21fc03494b708a6077c9424d53a502295257ec06100763cbc57e86051aa52bf61618f2f00c212e401d849b0c0a10e440185c50ec20bbc86292f3015e0084033806503c61cfc9108afd0c92197a57ec86b244208c415c841d0ca60a6415483150c8e0bd43a0874f0cfa183457e4ff385de0182797cf2f00c212e401d849b1fde181421c875f1006201432485c50efa198404c87090e261c440b382ef218a02bc01082bb05820b440ad8bf7206d3fbe01d8fd98c0a50fa797c061244a0b241618061097200ec24d84250c0a10e43fd8f2f1fe60bbc86292f3015e008480581d9057612a479c864926a53cbe40384b9084a192c17790c525e602bc02881d9215a3cbca4a8fee9ef30a641834f718e26517a766c2db25513a66305947c9a7f34fc233845d20e1354e3af8d1d8c9233de1779220991710748c34c01883a107c11592928aef0bbc979428d86a218a2118c86b083a0bbc18340bd99ee115c232845b1e0a0a3483c4061817a08c464580610aee300267bc46508d23542645c465213115de302856d0076126c04784250c96198c429885d19ee1df4a6a8099096615dc3ea4c018462018405e84570936322c68e84a3237e39dc24494ab0c9618142f38c010cc53476232908c9917115c52a84b5237e11a46a94ac7958e354422c8d46958f119c869488f89363d2c44790428caf182c33143898f8e457a118c0bd00c208c45638c8b08d2115c1c482ab208a022c09c84650c0a116c32b8ef287131c4401d94ad0712192ca50918102f2119466f931319dd322e2348d53208a3016232845b20e12b1e03080bd08ae126c2f384a3237e122425a8a55008e0aac86891b7011604e456385fb08ca3004331864b08b641da600c03b0936215c42e87ff0efa10f49138098958f008413b8a9905b65204a3f4a5588d2119422d8d3c8463322c03080bd08ae3474600871114aa08c42f283891ee21c4401d849b011e10948c0866510a633dc26f8577180a1f5425984b121210e26a56838908ca352a52ac611083a444418283030e562b1c52a8639157d08c668e84571d323b347b887110076126c0478425230219940b3885310ae33dc11f87ff0866137c2bb8139180a08c48c14ecd88ae3b347b8c64b08b652bc03191a90c0a195c2328f029d9b1c4401d849b29424604332816702f233dc11f823b09be04e40ee8eb09d331c4401d849b295a192c1c4945f230233dc0b3817909be08ec6a581dd19dd300605e80611a3a322c30884571aa648a474c860b18021794766872b1ef21c4c5b18abf060218f45434ecd8076126c030860b017a3b34325866310ba1df404c816708ae48a420e8f70980302f40308d1d1d32182c22b8c8b1aa648a43088c010e563de43898abf06062bea7bcc46520552bee5a88b630ea62bea600c03b0936018405e8d1d1d32182c766864b0cc621743be809902ce115c6458d532452184420e8c011ee30b448e78ac1154a1d2455e4ecd88ca422a600c0bd08ae22548c9841d1d32182c030803b0936198c42e8cf70efa02640b3823f0476532409c81e71802433c15384709d3311947fb447185a211c26a9c4651a91347622b91bf096a34740b38d530c96116ca574d538076126c04c877b0b8a43ca68ec4890bce2fdc908870909b633dc302866099ef00ec24d88570ffe181421e4c8b88d202f2626d3c91f3130e625887d4980b3a547488e8f071312bc1c44bef8e22517a5c6c8010f32038a118c4b30fa901865c682c3017a115c1238231008e0aac86884d9236e09c404580610d8604e419a8c551d3108c65c680bd08b611a4232860505960b0c22b849b1a46354469e8231096a337c8df8d49208644545f64b8d817a116c23484650592115c24d8b8d1a252e2e0108b8a971b18147fe8fff1fd639dc0318ff723521c4476691fb222a410a3aec1ad0eba0aa4151916c9717006c0434b7f8d864b125bec47d148f43b42c447cb85c6482a3c7c08f0aaa49c4948455785c650ba1c4c7110c96126c04784250b9a152c2a7931510a610cc8fd43098d221c9a118d3df035a107419583d70dfa0c54a21943b0cb20e2415486bb0c1a1c9c34485e729920d6a05ec03b093608c405e83090c0a10e440188050b8a1df4a518c05013113661558a46861300ec24d80bd0c0a10e4402877d0132059c40185c529460c2416d823109b21984384888b0aae3c5c9ae90a48aaf107416d82ab060e1c241ee83fb278a4ca43888d1d1916098c32c878e89b302f426c80b30076126c3028439100a1df404c816710061714a51830905b608c4672935d1aae1f2c33044d98076126c05e8605087220143be809910061714a51839904620c247168171298e1d7a05ec231061202f426c82cb0076126c30284390ff6201c40185c5024a0b0c5c680b31716059c123931f0bce128c0cf8557008e0aac18782710d864b14306808b0982471a2abc03b0936181421c84a3016620043cc88030b8a1fec126808f084a34ac66c8b7d16fe33ac32584b323f6030ca4a87d50e121bc43878d270aae165c25b84db238e036c070912306360d8418f82730f8a0a643b4861b10a12e36165803b0936181421c87fb100e200c2e281250df202cc5c5cf79206e) (ReplayFast.packedGroup 6 0xad616d849b0076354c91e81672529042e08582db018a019a085c2b5016a0b4415a86110216126c01d8aa308722aa4402877d0132085ca7842b580ce042c030849b0076181421c87fb100a201c3be80990c2218141688aa908da400415a8aa9121e132c26084c70ebe515c55a86490c9615f42498fbd1f6e3eb42ac8557a20a3f0a17ac313062e09c2085c067268a019c161810b018b0aaca2180c4821700ec24d860508721fec40388030ec221a42e282c900ce018408580b500ce0b2473282f50c32187403f8e5a85eb00ec24d86050872200c3b082c90c7e399c36e8e5c8217390c085807f0c323e1c32591fb096619b431f87411f110ad6236810b82163dfa0dfc46d1559042e02b90ad1f0d0316155804709b2091c62a91e304e20c4c196860d0d121a5421885f12482480401590310215019e24d803b056a1f2c3028439100a1df403380c51fb202640c18d2a818b019c01d849b0c0a10e43fd8807056a0b2c69580c5244a0bbc6908bdf2189031616580670f960ad460e40678076126c3028439100a1df43e58bdd056a019c7ec809902fa03142ab8ce4818b1f2c01d8067016a3f6415a8cd080cf2f7430287cb056a018404a80c516ea1c1461482db244a0bbc12390c5057650bc15c806700ca194c0df831516f2183433e832d0d760bd420c83e096f311bc50d4705818a2f7401d849b0c0a10e440185c500c212e425182db05de091c05790c5057650bc15c8c5500ca192424887050cbe1cec0fc87090bc214249c491cd0b792dd60628bdd0aaf0b6c17782472886474c86282bb05720aa415180650ca60c5417a867d0c19031601d849b0c0a10e440185c50f960ad406280b5199633448fd871119a503160628bdd05b600ec24d8605087220043cc880310d217143fd87cb056a109404b80b51976334432591fb16f21c2414c8b75183633342ab8cd2983712dc60d4557a92a482c2ab8cbc9837128c2ac8509238e448a5f6c31104e11f2e15a8061093600ec30284390ff6201c3e5922505de33fc8628d0917bf014485647cb8c0a0ad403087cb1fe634225bcc03b0936181421c88030ec20ad43238cc90dba334a5bac27302020c6c5ba8cbd16ef06a48ed4b75a92a030c66680e116e7136c28440c58f960b2c15a8c1d0f962f74a218299016a2f7415a8b7516e603146688c4f198d1f2e165803b0936181421c88030b8a1ffc3fd8bdd056a01840478425197e33ec684864b23f612cc38488150a92344466a8bdf0f962ddc21284a3238e448c6f0850919ce525468247cb856a01841658cfb1a2233542a4849b0c0a00ec21c88030b8a0b0c3e58b779a062fb468547cb97ba3b3415a80611a22335424d8605007610e440185c51a1247ec384864b048e31545bb8b7910021e6443487fb084a128c8e387cb183634b414c82a3216a313c1ad8cff215e3fb408c8d0518c652546734d2d84e6040418d80e10186339c0d493408f97128c0b381710b3a339c2f0942f1a161f2c6824d1180c20ad45ee8d0916ee2de4a2180c50532313c67f4c29830a05f46704c1d816a330a60dccd509ca34025efc48b096e40c4682878f19cd2f7615a803b0936306c3028439100a1df45ee82c91fb202640c1816b030a05f46ab8d2b19ea52a46724bdd8076126c30284390ff6201c5ee82b505de48948628d1100a242b468d43c185a20f025eec03b0936181421c88050efa306c5ee8bdf0131306e03082b5007633e41648fd91a112f7e15a818302d606140be80b51986332c65d94a919792f7615a8061059233e405a8cc0856b02e487a88030b8a2f7415a8bdf05de431401082cf1a592f7e03082c30596306c17790c50042019c0328f97185230ac5ef4c1b85960b0c87a87fb100e01849a782ef250243147c68c1b183a0084033806517bf0bd41548419060d0ad605c8bdd21ea20143be88030b8a018401d849b17be3f6404c82ef200e431401080231a5a3e5c0c4817709724df47628f2709464aec2af82b4a00f0bbc16890c5004234b615d864921e52f7e87a87fb100e018416492251efe4d3c7c34bdda02602cc03080b9200e390c5ee8bdf21ea20043cc87fb100e433440185c50c0a00ec24d8095059e091c72982b91fb247ec9a783830596025c38491191c8a50bc71880c51c3a402c6968e4c818b091c62a944305460312809c0b300c202e48038e4317ba2f7c87a88010f321fec40388030b8a181401d849b012a0b3c17582ed1ca63f648fd934f0596025c38491191c8a031470e900b1c9a2fb472a500b9c96139409380e301b60c6c0618e3103520e341ef40c5885a091c026944305520d6c03580c4a00f02cc05c806100760b24800cfd91ca53fd638491fa9fe700eca1f4fef886217d42494f3ba2b61b9435b859e86db0c4c1b64f2f872a1ca26a9c04d065648f45b480250492448c07f4a67900e1dca1e0d13b09224be2178c71308120f02030c0611fe646b40308ff32502299c1788ac694cf01845338ff323592bf60ce823694cf0bc4030803b0936299c7f9928125e62bf4302843895fb1fec4038d65210a42aca3c909894cf299c7f749c3940201c44e14a6785e2018416182c914ce3fcc57e84b9218a02bc0338065193632740f1823105520d6a57ec2f12025299e16582c905e2018401d849b011e10943258ff325024bcc25c90c5015e01440ec8afd024a))))) (q (q (q (ReplayFast.packedGroup 6 0x107404b82c3093600ec667916d23063a6c93b84e70f4a200471e879921da3a4c093924501b63a840608240a30738ac0da85e711163aa48c5872523064aa41bf93a31d261a5427286dd09ea28a28c1c5e7231610740da94c9028945b60338ccf023a38ac20e80970586126c01d86111cc62a8c14e916d1d361e9471e819d071a28141eb83dd06de1f3a8b6caa30c2210740da85e7111628445028ea9145a1c8c3a591270e7628da8b3c4d91da128861c68f5e820309cc08094e493bf0aa4151835a8717076c1c59426823b0b0c03389df023a288405980b51a0e031458f4a9b85da2a6a88cd1190306063c7dd51199f2a061481a4a21823a277c16180b3012e288488c515f8996206288cc2c300ce126c01d815521a635546a68d2909be10dc40090ed22ee356c9898cf30aa2162438a8d6282ab2e445ca804d035a10749ef832b1aa60f5c1518d4d07061bf461e8d551fda137c06080c7086e33cc3fd8551219a055261ec41d035a30f2869c1af0df13fb68b380fe987b179c11d918b07fa04ca08ec9df00ce047461e80b51e673e541628f84987b047430889df00ce126c0eb80b5012e3e147998fbb1f6a182426f8c3d008a018c2368087143603b45824f338c1206ec50d846d187b3eac02b917f1f8d075e0598fec823b18444ef8067093602cc04b81d7146204741628ed51123409c02b917f2081047609c804500ce30f461d90371daa3fc479990d3082e2244113927b023a13ec803937b24d21f9a869cf3303323cdc76a8c3b187a378481b81390aa23fc47eb849b200e42743f384df0bca1fec400823d219a43b40e4815307521622799ced5187630f46f0813926b608fc2f2909c94633ccc68c41d7812e184403381ad03ae04e469685c91daa179c2f2909d0c1228c284ed0031fe23fec80494970fcd075e0d6809713be02cc30882c300ce126c5ca8d1924f218246a6880111a243b40eb8cf3213a355426f8551144a160c2c485c90e1234b407893d0a13b10740d68a110bce222c5188d6306f253aa81bcc3d187637848014f3381660b1469449df8586019c81b8e9b012e277c72880b9199e3ccc8228e891d261f9c40090ed0bbe154471e8b1f03424272799c06713be394404b90371d36126c7319279058a200473990ed1e66177c7494f338a92154489d8e3c9463286c2658a2c93bf0b0c4ef90d314433ccc1958b1e93bf025c03390370586333c869806709363a6c8798e7300761094754872b0e2a28840cc8e3d0aa2277c2fd8439100243b48f849df833238f47398ea90e2a3a9c123804d04f24a9407582fb05724884324865513be17242f293e71d4252544184a219ce63aa438a8a21099647b451850f3a7be1c2474984df21ee200487691770b123a842a893131c79434e04b8067206e3a6c5f982c30936398c3088aa324f20b144008e7321da06b4a748e3d1d26154426f8583144a16242e487091a5a14ec9e850378586019c04b90371ca202e466790d31ce60b1458f8e62a1a73aa40dd909d0c222a8c50d84cb145a17747495037812e06bc16190371d52179c0d7888b083a34b4391823b22063a4c36e8a13145e1d2c98d8a3aa13b0aac6a950379ce60b1437c8e62a0530674a0e47a5a4ee2004876879909ce1e94061948903924fdc06d5025a4d249fa121c06308da090a809c0cb02c5402e004928893b7049c27289daa00f40b416284d91ff540061c693f89fe717ec26c4fed816a341a627cc4f199d3e2676f818f1e0d2a7e2af81b5071a2a7c0b187230e4a009406591c5057d3b56031846d2351399e990926098cb4f84632846e9cb7299c04c43798dce0de411f4de1827206bc2f38c4b047d30462ac81af182134b60d6841d047d348638a91ae9a2313fc2e88733168d312e09c8c4b26b5334ea748cf2999b137c6a64c4f817239425eec18317ba39ca615d269220930762f091f28497092c0869304983704d49204bdd82d6061471e94a91d352ab634584ee8f9705e4679455797e63a6ca7481791c79042e259855503aa4e1a033c10b268a019a085c7cb0216126c01d86051fb210e4402877d0132155c05a81831ce9155e01d849b0f96181421c88050efa02647ec80610aae3074556455780ce018408587cb0c0a00ec24d8439100617145ee8b1f0aad2ab6030810b00ce1f2c302803b093610e440185c517ba155c1268aac8aaf00ec24d87cb0c0a10e4402877d01323f640308557183630760c48ec498370184085803b0f963f647cb45578076126c3e58605087220143be80991fb2042c030937d0076126c30284390ff6201c60d87cb100a1df404c806102163f647cb817702ce30ac793855f25763edc2a68556983700ec03080670f96181430880451fb23eb45efc1bf08da0c045544bdd9c8a3b5472a4b1f859e2c7a3e5c067268a0b2c16482c300ce042c030849b007610940478aad0c0a10e43fd87cb17ba4114155804709b2091c13886c30c1a4b1419a869501160d1c1b984cb0982131c28884f5238e20642a4902f28e2408a5eec067021600ec24d806105920b2c55687cb05862c7e155804705ea13641238271285a1b0c306868908621a3c2f892610576031c1768b1e955b39147bd8605155a10e402b8f97288a1fea5bcc04501124ac40454b7590da1b9435a8276955b41147c647cb816a539a085c067268a042a382c2db0189) (ReplayFast.packedGroup 6 0x126c30880c5029e0de437c80b511212ace9818162912349e43fd88070c122242518d1051f8122461688aa908da3eac4f48fc68df3019c05a8f848aaf0f3c07e4379829e031430880c100ce10741bc85570df2224444dcf0126ba4222448c60900ce13c4a66875789ca137c78346f9883a00ec24d9279100a1df404c8167027208fc30482d109962aa22abd00326ba3b440d68ed502723fc411f8ffb0bca1f9c615900886f30304062814f083a1844033849b1cee179c8e9913502b618248c384e505a210740da85e72992222c558837922ca2acc55e415b82b64094768415b9cee1d5a0a7c0c50182019c24d803b1cc649e43fd8805100e207c3be8099029e39440be8bdd1c55053e0b380c100ce10740a78e2b26ba05c474d8e3d1cee28b47498e891d4e4a7c750414f97e62fc476a8de102723a2474d8237047e3a4c0e485c90bca3a849c994be823b10741688a9e818b019c0eb80c500ce030430880b31a3218240a78a0326ba04746aa414f8076126c93c88050efa02643048067172a04746aa817919a504766a685e71ac6462c36e910305a22af2062c0c100ce126c01d8ccf1cc62a8c14e92792496200c402800b0f721df43b8807704be02640eb811f05a20c6c0688167083a38ac9e2823f0aae163c9d040c180ce126c01d811d018203140a780b50df241140ad8fab09b23f1c2fd92fb13d107ee1558047048e486c26c415b8556011c161824709b209c436181fb066a4b1430691b70862194c26084cb098e0afc249815b04791f3e82089e9204d1be60338f3300ce1be43088891144213c444d8609160a11b43e7489b8076126c21b87fb100e019c7eb90030eae1cac808846d0e2a2c22448cedf058a459a37cc61100ce126c73b86f90f9e1d5c40487fd24fe401a3e7c49b058a22423abcff113d2403a37cc49b230e459a0a7c0c5018204741618067093600ec73982c51cc6091c26c804705563a9c2fd827108721b0c3fd92c5100e226c0288063215a3a22062c0c1012e0474033849b1406075c06280b3029e355493b84e7100243b46aa8d4d09e249146ad85e51aaa34a46b1872b07471c548e1414f80ce28c424d803b1a9a49fc27288030ff6200442290cd0f3234a498f85e71ac61be436e819f19e6030c94880e11ab60eb41dd83a3096e1d5c0a787312615031603381d7023a280c0608097093600ec6678e73058a398c0628e9b24ee139c400879921da3a4c09380e30776162c2eb8ea8818b3a4c93f84e5024e20043cc80db018638f40cf86f88183047403387cf03ae030405a80c49453175c97f40c580ce3b0c24d80c5208a3eac7da805724fe1fec40390ad1f8d0316033849b1f0a49e440187611f6a3f247e386dd24b6186430e807f1f55030603387cf03ae04741618e2b1ca203143088aa301823a6c2738a2895331b7459e4a299d363a4c27885d9144f2c142658b3494231b742ee910e8183019c3e78e51023a38ac04b849b1d26516c9028e3d01822dda0ebc1d7189d280e67180b31c551f3e04b811d0586019c24d803b083a45b450891cd0f9e32141558307208a45042788a21086e1fec40088070f322a6487d909d0f4a280c0ce8f5f13d23dd2501ca03144e18cc514509da14227a483d4c85a39a10740338a21190a126c01d9089213a1e940ce8f68990b00ec24d8067144210dc40090ed0c221074278909d033a32147b78f37248a18247b985e5166a175c7bb4c858076126c0338a21086e20043cc87fb219a184406187a52522036c0708c87190a400c84d811f04a218242f2823d26fe29e284ec4f10c22126c01d91c5142a18242369003213a1e945168f369443139c27290888f9f284416180c5036a284408e809722da473420e82c300ce126c01d8e770bce222c8c5811f027e1f3c1eb91d324fe13943fd8801100e1e6406d80c10012030c51091050b4242b485382412935474e7fd9075154242528e6c2c3018a019c24d86111da249e4304880121da461c78391cd238a067475985510b063c042eb8f14a39b137c78051879cee3bdc7898aa180ae45fa508d16d0166107404b811d0586019c24d803b19c628446aa927709ce1e944008cf30f3243b40ce8a2d1ab6152c2c185890b921c2411f8aa1278928b60ee85e504752846508806722da02cc5c88b95023a338c20e80970586126c01d81b50946179c445918b047653246b08725023e072425982490b32136c21b87fb10021dfc3cc80e301b60c6c00483d7014e0ff417189df191509265c88b950abe15642ad866904923152508d16d016604740338ce3083a025c24d803b0c22346493c8609100620043b087991422355427387a5239a33ca508cb91172a107416181b5153e179c5088cf31ac6462c51680c3023e1d4c06c82510c8d45b620e8097023a0b0c033849b007638ac8b69187008e0aac8e98e9b24ee139c3d288011c7a1e6487691d91d4245dc74951d9833a09040ee93f5251d474e749927f09ca1fec40088070f32474c7508e771d124a7c75351d3836a10742f1918b0476047c0ee80db018638f254cc2ab153209cc44d8aa186362a828c3c11d00ce38ac20e80970586126c01d86111cc62a8c93c88010f32461c74d84e70f4a38f48e6c19d238b13c4512518797e62fc420e81b5153e3a4c71e84e50186289407080db0636047c9e2858f231545b608e80671c56)) (q (ReplayFast.packedGroup 6 0x11c900918d01e204d41ad82a5048a09dc01586c12365463627880c7155a461c884929b23664862556c67d1559461e34c868509dd460e2e685d11bf945b6026832b04f11bd6056840101550e1637a838494e729cc77644d7897a4e6a066c4d7022a03328b3c6b70dc9446618b8315059e0ae287bc069097a114a879c315063207640cc815ca1cf011487350258aca0c5418c9024a1cb1cec2e1500b833e402a869c19b10dd40960ee816483eb0b14622407da04a07d203cc07d00f200aa025c6970d0a0c5c18982dd0096183413c425d807a0972853c2df038142761a5834f062a0c640ae930326490bd615582f4a06f15948eb50258352402e2af9324a01301a425e842d296e2a74a1c47cb8f96372a1c8c0c707225132615c1871855401e23380669ee312841658f70a00349cc2cf4ff38bea188a7f6c1811bcd308e1688c229f133f64a518001288a214a799d2bf276e0d6a797d0ff242e185c13a42b5856a203a15bc029056e124a768cb8d086d398e42788588f9f1f3c3bb4ae580aa2b9272dc2ef05a20e3415c488b839a4b7c2aa888a8fd305fc18e82c70e261fa26f0c4ab09fe51e43998cd3901a210c2d54c0198023812666c0550956507a649d2cf10b92fbe24e8bee990b43d4934934e911f0b2444744778c3a118c14e8607241a11da3f4c2f10fd21982627d0ad22d6198a61ec18d18571c642c54c25a1d620043cc860b09320b1c8724c238abe06a48004c01a8f2384a118c2cf046116b62d692de97e7062c7a590ef26e12f7e25587330ba213fc2d848878072221a5eec5d309fe2d0a4fdc5a70cd922360e4888c908f2d7488189fa8b5b16b43d6c7ad108d2e9e88b8830972b04641534b1788be4a7a587c4ff18a2497494b4afd8c0e1c12487cafd1dc924264848255121d2c2634887288493181c1244afd88be29d255ac03d02fe0c7406c4a4f8fd20bc251dc2cb05923f3212ec31d04b928c65068d87007a370a506c039006e3b2a505c189063a500404c45758aea10d23d3c4ff039a16b42aa816d107e21043d3880b20160542431c86110c61ff44058439000242b2501c4cb168507c625f81f09137116c2328df091232ea45d3835a85eb011c17a488b8f4e20fc2d74877895e2c5a3e7c7ff08791f2e3998dd08f73174ca33472395b2022a382cabb149e18cc55e46f9821a4a4a2aec2ef26a115366498c9506b5040608092110d2219fc27a450f83b22bf21c5c6990d1a143a17fcc23184a0d6a15ac8690cd90a8e08681f884930b24325885a83af1c8c8c6415b85a20aea080c48908fe48448cf859c818b05940e240c1835a0cac1eb400b80ce0304062800b02aa02d40ad8fb5016a019c7ca935f1d862c7c03380b51f2a4d7c7618045184a126c01d86111f0a49e430487fb100a201c3be809902ce4464080855f25762f7c7d5854d1461056e0aa80c50182019c24d803b02b6075c151889a83af2c7c033849b007609240eb82a38eae10dc402877d01323e240c4935d2069092624d803b205a3fec8448b0f24f1075e09c804500ce126c01d81d724f220143be809902ce053c0638083252630040ed8349068208fc265805e83af3b547eb9037297a3fc20adc155001603140608067093600ec73b815b163e075c8169075212a3c040c48e5b13d1075e03381d70ff6201c3e7935f1dee27a478941d7893600ec7f9843882b739dc033849b23a6075c0ad9279230e1fec9af88070f9d075e30885e70ada04e40d79037226a0bfc3049111157a2ad429c89d682ab002c06280c100ce075c0598d2902aa280c9af8d4c82ab019c0598d29093600ec0aa8d55031e02643bb87ff199a10da0aac067016634a45ca849b0076128c2f381af1ac2055426d84370ff62014403877d13d202646a18177096a33cc2af8877257505566b18d61035e34a4608859b0b32356c8a9855f0aba1ccc67991550e5205dc3598a0d146e28ec18086391415053e0a78177031e3dba0a7cf4702f240d208ec7090a110406a528f4703063c92005c0c50182019c24d803b1ce6002c74d818f01321ddc3ff91ef086d002e03380c51ce60304080800b00ce03147398bf317e2030424d803b1bc239440c180990eee1ffc21c85fb09b22a8a005c06703ae019c0628e730182002c080ce2b26be3a4a005c067199e031473980c1093600ec0058e9b031e02643bb87ff21ee3a4a005c00b018a434a036c1af00d9002e0338ccf018a39cc060849b0076398c551829d24f2492c401880500161ee43be877100ee097c04c811f06360c740b3818f02ee38ac74d8e3d01f6128c2f3855f018e13b4797859c818b0314382806703ae04040608067023a053c9ae80b31aa9053e06080c50202053c0338a02823b03040628101029e107416d8067093600ec0da84a30bce222c39294e10166462c11d8b9519c609242cc84db086e20143be809902e20474679414f883a0b6c033849b007606b419593df009a0ad4a7080b307ae0a8c5ca81550dfa30f47f68d55018e1f2a080c0c50e0a019c0eb8067199e031416d80c1093610740808e9b26ba38ac0d6832b27be43cc02683d70dfa05e471e80c71fd9040603380c1018a0b6c20e8bf317e206d425185e711165324392814f1c56460c0b88e3d0716157c4ef859902020de6891869509e9053e0da841d05b60cac15a83d7054630f2062c0c100ce) (q (ReplayFast.packedGroup 6 0x1a442b08b310b8544762df85c10ac62cc220ac36f28211046189836f06b50ce620a83390821410e82180a90e2240aa821c7130e2a4222820d3451cd93b6e0c2817d1db520ee24b883a8c471d2431147cf89361f3a81ec49d29e53e2622d8f8897e7127c5f94659859e1962328c4270ca140ee24b948e850f11b414344d7a70a135a207c3e3081d40d624b922c988b178c6225033818e4b621c2c3ef070940b625191b683eb0b240fa4a0d80762832813c24729b9407624b9042989b04646264115822a4af280dc1bb22393f5e25792229fab00c48e54f9589564c227a3c49125c13b7e37f84929ce7438ca0480ae9bbb116c0054d29833646aa3b7c7610edd311e23094788bbf072c0aac5d909be125c2a885df26c24f6441840a9a05a40740548fd51a52119c7398c471f2a489480e815523723772623cfd51a52311c054901d205a3f5469484671ce621fc0e480b91bba444ca128edf22f23d1a739d01d205a3f546948467006a02a481a946d100a1dc480d8ddd1fae3e5405b92251ce53f5e8d38fd726ce3b7c09392251ce6014c812c29d00ed406e912800a9fab02a48228fd708da01fc80e902d027a1844304812508ca3e4e36e8b2081534074816902708b202a4694934500164dbc6ee4edd839645e2054d01d204e01bc0548d271dba40d47a2c4a308de46da76ed01d205a51b43fd8807204e4d3c82040a9a05a11640549479206a20243fe946c988f02dc7394b1188be2c42622c559266902a68168edd1dbe02a4739911301663772054d02d1dba3b7c2308c47188a444c6ee80b901513b762308055251220443b88031024e01dc6238c45053a3f5c8d38ddd016602e473980a99f2a179c054812520823d1c2e885551bc127462e589d09ce3109ca3841ef83de0e4c94e4ddba6263cf2693cd271ce2376a693cd27204a3e4a738c4a51a4e3e4c97491f09a4f406c81d91df1bb64d9c76e8d272066139c24b8425241239c404891a71faa12947cc87fb05a6027c0cd903d1e8a12cc3259246a413477c2238ddaa3e71a5434084f2a1e31fec4038c3e9a4f47cc7c990f11a4e2a4c90650f1a1e239c490491f323723e4a878d01b207a47cc7c984a30bce4e2422b92171dba00c490c90f11bb5486692682c31fb240ea90bd1f31f264d9c906cddb21e2406a904c0b31bb543c68f990f11f2547ce8f98ddb204b02d48128e70a3e74e0c8f8cd27016e111c7385025817240921bbc23904760ddc0a2472f89721cba8efd01b21e3018481d5025a68a349a626c5b724e515d6302864b0932109442a87fd102615d48fd48498e221c6442447a5807e1e9259dc2d523bd190627284df1de90176915805d0c812cce09c81ad046d05860b0800a826f132409b4b01831643c47a549dd90da03da487c9e9113b2274337c61d0c9612ac337488f8aa2172c0ea8244826f0bec09b437588b63a1a09fd45904e904de09b8047098e022486b945306ea04fc17c830f04e21b0c30686892411058622d9074826f277494c82fb06ea04e426381610946129409b890f220618448a0888f23e1243e58384f118062cca09bc61102c245044ee84c705f60dd409f81370272128c252807b16022cec81282f92206243c27191f31fc12cee25184a524192c0603d86112282128c27884c716022cec7ef4b018946131c278848308fe2c0428886910d322cc42e1840105d64992598c4030e7527762518375027213c409b84c702c2144c6268b3100f6184490b89dd09c62c0259dc607167527768248fe113ba417290bceeb1dca3b2c4eec45f13b92cc66268375026e058428984a3027213c426384a51662300c580d10316012cce30891db11362c12598cc4d268a2c1e232800a96032cc45838b010a6a2cca583c51f0a422c1a626c4c72452313259dcb0514f218d459d520d80f6379477390531fbe4164902c18b0491313617d837502720584626488f8c224504447889b14e9223e8a08611111d313625184c7094a125417c91410c2231348f8888f00f63f7c8f9c2c915f9223e5ca8a7508b641d4779888f1fd547c68298c0514e931366ff8de51c0a37f46c58e011b8e152c8c1871109ce3132598cb311606149459b4375898e0dd285ccc03204b379c2718d869807139426f8d8c972b1814a534af78d2a42c20b0c2f902c1188e3a0874715ed0a4e846905b09ce3c120b0c46d00c612140b083fb05f64e5c044416182c211b4149822506e90a4e0b0846d05260dd617d808a852701fc14986d508da11fc03184511daa128c2528483026e08cc85c90cf1806170c1898315204a4cb41ec81c482c3188c241837508020fec0b0437589064c949f5807f05261b54236835b219e022c1ba84c9047d188e23f862300fe0a4c36a846d00c6114420e94e1153a3154867808b172a08da311c07f08da0a4c242847f153a188c34792608f9f00ec3e78098a3df476c03d91ed8c0e370a8edc6050c123732554cabb155218c455e51d9808a020a8ebc49724d9474e24b84590b96523a148c0ab015e005c1488133291649d22b4c2931fe50e462b4839098a34a2492e8c50a39b136ca1851c58596062442d51c38bc251028dbc4b7279d46360d89354a30f07b42e14aad90fe4e242db93b28bef127c9f3428f851e17dc3144245896213fc92f937a827b1b8c3758681068a188a09ac4f1018e04f455691872212) (ReplayFast.packedGroup 6 0x21ac17f43a78732185417a93451722153434b834d0682294c3148a4914960ac461d829d0c3a296c5288a8d06060e9a529c39905ea0c54189928105fa0be454b8a4b8d261a143944a498c2a31ba39ec6930d0a0c5418983d907ae06d439346158c2a0b4c17a861505f24a049a2873d17762e1c3d28c568e7b185417c82f5218a01441a086850dca0c04181868d0a9a192c9a2869709561874524860f14ea4af426590ad101e21a4336861d1496181c23b8b610e7a2e7a525cc43186a1b745254a49859e185634b86850c1a0d0434286e505ea12e43469345069a0c4c99c82b11412185457e8c4294132af4529862f1585185617a9345069a0d0425c831326720ac41a586930e76282417a9345069a0d0425c831326720ac434286e50d1a1d1c30a8a7509962d9230ac3410d0a1b9438242f58a9a1a5c349868506960d0430a868d0e761b9403f8aa905ea4fc43078af1149227bc55d8ac1157a19ac3a48a9505fa2a92578caf118dd2aa630a868d00fe2aa463782d315e32f346ee8c6095531a143498aa905a21ca2554c2cf0c2a1a1434b860f13de1534346807f14920c0418183410dca0d2c349873b069a2aa426592fa95532bec51c8af0949331dc7c48c6a91230bec15c46158c2a22445244a5788d2002a448c6150a9a192c52b918f11222ed252bc6850d2e18341a086e50d1a18545c08b6d0c0a002c22b92bd06022aa2524cb9117e202cc5e6489181662f9a30ac6970d261a141a6834b06821a3430a8b81234e1834630873b0dca31ac1588c2f15fa29d414e830305be132c39488908c2b1a5c3428a49049a18541a683411492093415880410d0a1b941a586930e761a342a68609257a29d43828fd909960c0c16f8b91192e1ca414e889094932924526d1a7187529262a6864b231e469c5bd454d8d261a141a583410e761b9464d8a49149a295c57f82cf06960d3c1a683410a9a1a3434b86850c1e310495e860718ce3fb463f4aff86960d3c1a683410a9a1a3434b868505ea183c57e8c4094af1a34524807f18ea4d1418093f117a637746334a4d94920d0434286e506960d3c1a6854d0d1a1a5c2658a4d06020aac3078c410c0e2aa2526c4cb14920d0434286e50d1a1a5c53a93030c1d29261a086850dca1a3434b8a49099629343068a74949b0c5c18a8a4c94932e6418b83151492293617d8301057129261a5834f069a0d042a68a49053a31048d38bd30f4a319a524cc9b06821a14372834b0d261cec5248303149a295c3a38a529493326c1a586930e761a1453688910e520b44526875314a522465368a910e8a1d3c3a88b5c86330d341a58341069e0c5418c81650b8622445e481cd0e661754524482190a620843374a3994722aca531c4a515fd2986189831921cd29763f78338874f0c541898a5d074e298a52dc3150626298418a831307420ec452d5303808e514a7f6d4570dba1c245594735950a29ec54487470e692e2631889a68e7b1b745c445bb899627e228ac5bb080a046439e86910a292bc6578874f169d2e3601f901d09ce2e32791cf231b623fb46c3520f9b3a379c0ba8d869e473c8c774817d1f3d3c8e0c2818b1d7530567838f231edd2f8e60a8baf016a2f8a3c7c4b10f1d2d8e1ab920e946728cc0bc81751b2928ce70681711e150e1e1f6838691a323440154a07918e00aa502ca0516c628d2502ca33140a18ac5034a338c6618e45194a0994ae18e45604a019402282297dc62914e9120e296874d211911fe23f84830b854be63a68124a5e7129c88352e1830605dc78e52d983163b5a5bcc2a716f12d9e16793cc943b28748fc80a8943b1c54389905e94032804318863d140d28065008633143928e63a3874d16cd282650f8a090c6a28e2967c06701514b2e3a08a8094eb4af453a52bf83123ba295ed2bd0c5a18ec31b8a8aa57b4af4318863515094af6541863d16c12d96526863915712d8e51c862f14112ace5b28b630e862d3a0aecab302b94ae62bf857d12ed4ad618182ba9d33061c16387191d314ac6230888ea55312742508de6a4fb3e546974a2b8e3206342738a2aa4e74ae493e4289851249ca94fc7db070948ee1f2923aa53b11648bb928d25114a6601884e329254a5614e860900ee487421d51d982724762947c49d25d517de2eb87110bed4a1638891ae8b8f1c4409241e58bc215640f292f31e36171c9968508a447157c911525b8ba6496a93dc49704bd49e61328414a2a314a48a85273850a00aa91dd0c124761032938c6ff0e7149b627f85d10a79324e01d84a11926528a3d2c46900cd097e0ba87a484b321fc05580650a25001612f800504b1497e882926921d51e9e25487a6a4bb3dcc0e78e3ca4b715540e6845f0952512c628883f00124ad2925c42d08dd492624e855101263332880c67f2201491e2db92cc8ad71a54347856aa483125c26f93270b15468e2ed85dd0baa421a74cc49921d63a64400847b23453a660208e98a47b1a5434084eea45b0434913c5b903f1488e2169222a437486c7c286091f45488e25a8492a43718143038f7c889f31cc015844f0236144a90cc49729310a8e9d782a2a42f4a349b842bda4aa1eb415e520da4d210ea904c12523e3030c0b980daa3bf030c01f817122624f4a8e5c4592209447625288948ac312fc0f281f125e617942b08511223946de22b902c8ac3)))) (q (q (ReplayFast.packedGroup 6 0x7940be81710d1a078c3488ab6957b18745a14ab780c233b2555c45924fd1a460be81710d1a0794348934500c238da554c5491fea2fda44ec89d162d1a460b380cf02e205f434681e50d222aa473b84a30bce06240518b0715551a6602b8698955712cc32584a11e7a3d347a9845f220a187491f84ff101e20342a48869105e462c2cc866d023e136c2d2853e8d23128c2f3855922e612dc60e86bd09ea44b434885bf0b7a079c39d4aa982fa05c434681e500c23d5a0f2c17d02e21a340f28aa91cee3d7c0518ddd1ea92aa60b881e319e507960f1817103ca38e49a28cee83cb05c40be868d03c6079473b8cf283cb05c47af81711c7a117c0be81710d1a07947b9807b093649fc3fd8807162e3dd2546c6dd24d90a563139141052a43120f1c17d02e21a3454681e3016638e47b481e51ece48947b58f6d1eb62a5e3258733095e2a5630e82b515c92a2e384917283c702cc0f1455b8ab6504a0f1ca8d02fa05c43468189019e059c23581e3152a2a2a2a2c6dd0ba2151254ac5e7152a02a47a4847710d63caa54ac06f083a462ca64814506f615720f1ca8b0bce07949128f3f1ec23d8c7ae918b083a1b742e88733220608ec5ae81e30e7d2a3e03080a8951b062c0b88095019e05f43468c1500c23d42545c00b1c6d2a265ae8b5f0e9e2be2541c347068607f22abc55701f129ae00e8a6b21ba35aa535ce4714d6002a536c6bd09dd29ae723842d08b63922532c80121da200c2e2818d0e32162423d865e94bf152c38892a294b71afc19a4a518186154427392770ff62004866879921da4dca37dc6fb233d292e0758ad89077152c25793148a9b152c2a645c790ee3f345288fd326d23b2441d8f7b14be125c5258d0d03a602a47e784590b8e4e2a525c83b14963dea41dca511fa6297c9b48ec9094a296c686934521a6395c7958fcd207620ec22b81d5223a349a52dca5b1f99297e2eb812494b729447e993691d921294a3688010f32294c7958a5983363d0a529c0c32531294652891b91ef529462538a4b25d23432526c1a7258d292e22380b71cad29269268a09802e27be17c80ac912312743889185250921de80b88771bae02a40308f8f017202d48208d2290ef02a480b93691db200fc4f788771a4e40b422b902f1fb20b0c9f8924d1a463e3c223889090ef27bc054901726d23b6424c8425258e069c0d98f411f1e40bc325887693df4b1c9b48ed90152405c8d38fd10c1640ac80e880121da139c278849902ce04949758f8f0c221cac4f2c849167d224605b8e6c90eb068c2af83bf206607f240ec0a31bb91f76232927e8e7b1bd40fc4735988e4a3492246e5821e050a346c68d1e391a66325845f189d1a36792868d0d32365a346c68d26de339a346c6e51e3e1a3478c8f2508ee3c9a372c68d1e323c947938f290c961b946cb936903a6339c39a8f1d096a12648c788750586186499190c88e6b0a7430384571e3a3c8424c92670e0b1b7494588028dcb3c9478e869980ce1194790469788b6019a346cf25234e365c3468f1f208a1a5a346cf25234e365c3468e31268a1a5e67387a51e391a368d38d970146377478e468589ca049c019927f1da2200440282510f321dc406d800900ed185614e8f848a9b024461c44018802494a23ac4012891114e35583b1063d0fbe2b185bc874f0114043438b8a4e0e16083812e869f1ae49fe434b8d720dcc19b411b8236279218cc3cb26010c5e8668866862b11ec23a85cb09be160208ec5d102390bfe2c784ee85eb192c259881c8573126c55041f5a4d2472a08ec4611bc101f617791188097012c16186970d261a141a58341062e0d3c18a83130d1a1cec372811d070a093430781f5179a2f4c5ec83a705ea0ae415f8bab05f60bf4177848b092229d41ec84cb0e4e01f418c41f580960e141a0834b05860d3418b834f062a0b240fa82b905ea0bbc17f80b517e10e1602582c3062e0c541c283ef18750e1602582c3070a292c17a811d062e0c5415c82fb05de0e2c5f08bad016a304a1c2c04b05860c5c18a838507df22441c5c6970d0a0c4c3068272870b047402582c3062e0c5418983a707b20bf415c411d86821a14372868d00960b0c34b834d0d320d3c9f891a726d20ac4864860f002e114c4f783851882310c5bd8c2f14ea126487a8c850982200c61985c5207a47ec1c584f5023a30da1c2c04b0586469c22989ef0d0a1a5c307834d06824fc415886e506961a4c39d868d062629d42658385053a09445cf8add15ae1d1c56d43858096114c16382c3234e27bc34286970c1e0d341a093f105621b941a586930e761a3418a8313150a299452f8a83151229ec1b18735070a0fbc33587470fba29643f782fd081a29aa229c6850d2e469c307804b05860d341a093f105621b941a586930e761a345c88a4d192e01ec14e8a750c122a142658a890e8e29ea1d3c3a705920b2c61643a7975a0b1c5d842f5883a1cf2025c61505ea1a5c349868506960d0425c868d192e1cec372804b149201a4940845305f60be43068457074e2824315870480970d0434286e506961a4c39d804b0c2a02a464b868d05ea4d145c8854d0d2e118c30e83a706060c0416d860f187629d414e84cb14da2a3c3a48a8a874f2aac5628ac309961d1c55b404b8c2a0bd49a28b91069a0d2c1a0834f07320e9c0258bcd0172) (ReplayFast.packedGroup 6 0x5bc6df428981fa155c9fd426fa2de1082136c6f70d661ca2134c24705aa478a131cf91026236040c68db684c31bf439642378d6a183210fc6c106f10866493874f1249084615680470116435c1b88270826304c476d8add1bb104c67c88dae825b159425f918682570cec40a40f58ada17a2075c51d020e04c2074cb2d15d2084456980f506e204ac55780e907324bbc5918219165e0edc51180eb28aa04b210cc37107324bbc5918aff025b18e453b40e982562abc1088ad301ea0dc459680e915fe0f4453b92ef0c722c8a074c12b155e2cb41088ad301d221ec42f8ae9163a1d4c597869f024a0f0c1e78adf144615f4a0d412b81ea2cb41088ad301d2220c8a588790fb62ba458e8753025608645978125025a288c1e28adf07c644e210cc12b1922288c096c219067104ae1da83b3165e324451140f581ea29dc58e8ae913ce087c596853904222b4c0748883229622043b2875306d2104c19e914881eb2c7457489e7043e2cb41088ad301d2220c8a588810eca1d4c1b780f504ca2abc19c836907320ed41d9828b165e288c52286bf020a04b419a40f584222b4c1b78b1d15d2279c10f8b2d0a7203a4441914b0ea60ce41cc8331066650443628b2f161615e4241859b1f7103a65748b1d0ea60da44b886a3161608dc4f38539043e1b8434f86a1165e2c8c1308a7727fe0dbc13580cf01d203d4a08828907320ac4037812b0f460ce2130c3690dc21a84591869f165e19e433b86c506261b243198b290daa43f42f78acb25920f9486a826d0826041c55787ed162a1f6c26a90c116c21a6a11bcae906d22c743a986a3161625c41b8853b282e03c411b8a770c7209a45918aaf04c609bc08782610c722c8c1cc83690dc219dc34f8633165e2ca41e390fd15be48ec565423795d20da43a986a3161603c49ff8b230d421b842908237162908465968ae9163a1d4c1b4831904221a8c5854211965a2c74574875306324ef42908b15059a279c10886a506d2103453b8237019e03b41908a230f8e086452e423786f6044411b8142881b2cb4352836915f218cc5918b290d8217bc87e8acb081a1fc43e4831f049a183a18ccae9163a220c8a58b2d04221d4c1108338859b08443a9940f043e220c8a5833884231d4c1b48399075a0ebc1d8839b155e288c5978adf05664e345658a4504220b34441914b15f90b36a0786a3277a279c585852101da165435e84f284d31a8c31c8b0b164609b429d42618a42051458a808900c6322211bcae9040225c41808aaf22162cb41b48237163a1d4c18c8ad3059a288c11f823b07660ce43f8887d0d462c2c29d80f104d609841348b230d421b84290862b16f62c5459490bd03ce31ca18cc75306d21a941d683390fe21f2443e90b306421a8c3708b23019e2c2c29086c1225a2c52166d10b165a2ba411b8b1d0ea60c045578201059a32440758b2f27fe0ed459181250cba0f142078ade859b442c5968ae9046e2c743a9836906022abc10089e7047a14e41458339024a1fc41e9887d282a2cba145c3b506322cba11bd10b165a0c045578ae9040210545918237046608a44f38a4505160e641d6839d076a2b4c56f8b2f0dfa164c35f872c851704141f3836908161fc43e487a121662b4c1b7812d0516467459783d314b50a2e2998b0b0d8a164457d412d819e03cc0968533161508de11b8ae922162cb41b48301155e080451183b3012e17cc1d9824d0fe61ef41664237a2162cb420a8b230d420c045578ae904022d9456982370d8a1afc5858b2f0e9e0ed432e83390fe21fbc43e885f273e1c844f3857f168508de5b28ad306de442c5968301155e2ba41008333066e0e6406781ad1446025c1458adf078e2cbc3a783390fe21fbc3d087af046e065c2bf8b0a85170c045578b6515a60dbc1998337035a288c04b80cf0732442c596841516462ba41b4820107c6102c3f887ef0f421ebc11b819116160534522822d13ce14cc095862b00de2ca414582b096cb10545918ae922162cb41b48301155e08041d690b30f8e1fbc2f9c40b07ca0bec565441595d2442c596836906022abc100841516ca1fc43e48b6d0be62b4c3528321019e2e04119822913ce29148b18b0b0d8216448f98afb233a4b245974b8195d2442c5968301155e10545b287f10be62b4c35283690f920c840678b6d1446035c58586c10c1e179c8f94b7b86f6043c03c81448be7442c5968ae9060217ca11bcae906d2080429d89e7046e45446268b148be72abc20a8b650fe21f245b686c30c1e17c42f9937696db0934135903f15a52d9610083390e9e2cbc35d85e706d20ce4205874f07c62cbc89f8ade882b0ed420a8b2e96c31bf456f4319873a0ecc56f8a2302b305641fe8318882b0e641d68ad304d610525a1c23314451abe357831e95ff0f4493c4afd87ca104a57dc52909e713cc26a8b14881b0f942064af98c722cb2414c5590b39064e8b881930f621f82282c6cf067e20a42824af19dbe1cea0cac19303c60652452c0d701a622920b4d15d03c636c40b48d9c95bb06040c38d8495b74bdc8e84ad7a0be181c7f04ac580aa049c03b4ac384ce44ca560c48927812ade2a8817b058e46142c3469181721a320f2cced03ca119467741e580ce33ca0f1c1e302e2062c0f28cf11eca4d145838f5083cb1a440f2817d02e21a340308f4e8d23)) (q (ReplayFast.packedGroup 6 0x9c206929a84bf02046408c83091e123424084870bce097c0da901b0841097e216805d0102416c56384db0076126c21b88050efa049412f83c301320b2c84b425f824a10b402e808120b62b1c26d803b093610dc402877d085e121c0b381af110e026427a8fff05861b04362933900150206040805d090e10b423791be810302f404084db003a10bc01384f1221213bc18c929b04be1036216805d158e008c2438379045a02ac0054379885a0174240848708de133212fc48d004e10b4828906304be05e47ac815f262608b42be431980ba10b40b381ad033208d4831905104bf127c02e8d3b085a1cd48348561049f02cc7424235891e00a4216849b00762b1c21b88050efa0c6404c40bd803a4d9c8ca84f081030174246801d085e121c013842d1bde37ec65c8ac70102108405e910909de383494d946d27621fec4038c010bca16f498d85be817b10846f7805d197200d42168ac71bf62f6c5ec84db091e123424084870bce2fdc276901b0e52385c37b92e70ff6201c1bc8c00810337bc02e8cb9006a10b46fd8055158e136c2118029003a10bc0b38081033e06bc6d58d9509ea024c061812701b61b0436287930f321d6c400876d08762b1414c824f04ee3742040c1671bde017465c8035085a37ec02a8ac709b610bc27884ef1c1a03b40cc86b7092e51b494e8dab0ff6384c2a888070ac24d846be937b0a46148445b405d885e10b402e80bd0bce1794286825f081a19dc27884ef1bf6384c04080f30d7a13fc0d682351266263409283b112a5097e05e85e700ba120400e80231c0a416c846809b26ce34a424b8233046a3c147b6808708ae097a206c42f085a02f42f2850d0bce017400e840d082a46ac0408dfb1c260a4ca424415881a10bc21680bd0bca143402e801d004610541198973010a22b4885852912fd1036217842d017a179428685e700ba41446f7906320d24d9c27f8ef109c625ca05ec05d017a169c2068def20b619dc2f9c9770a7625fa206c05d0be619dc2068e048cef4d9c54984f08be7120424384cd0b4e02f422b805d091a00744bb897f0a76381499a809b26ce34a40d8908d02ce3c147b681250bdf125c01f8a508b4f007401192028a7710bc21685390a4222b49d88972881b02f402e840d085a37ec2188e190c4214ea206c05d28461032209c521116a4ec44c4440d886210bc2168e17224618144c889a70a72148445993b1130d0fbe35d860c817b017426d80bd07de381426f8415081a104a1f7c4db091a4cd41f7441589ca137c2098a93035e3652209ce0d07df4d9c14940bd89b601742468def20b64cd49b3841320c5017600e842f0046009c21680bd07de416c83184150afa017426d84e31de204e407e808510da206428881e1060a08f202ec0bd07de418c24f805d004615f49888e8520c6416c2169051086241b4310906f0c3a48fc4be855109e206647ac457da0b610b4828842f0a1a41a427f85cb130914ee30e897c85270a4c27284df1e15105602e801d004610521f7c05d003a008c1f784158466132c04343efa68a120424384cd03bf115c00540bd80ba059c2468481090e179c8df81b5035e115c05e859703be0f369a2800a83bf1c240928ef1006e41b416591810c9641ba05ec487237e115c02e81af033e179c246842f004610b405e8225276202ac2df800b20a2416c7788f591d0a0a9483440bd80ba06bc21784f50cfe16540da8487009646fc22b819f0bce123c014801d00460214182823d03be02f418cc2c324c1077e21784f50d8a4cac092842d20a2416c7788f5903be3a14152937f20d10a9694892d32209077e82d842d20a210bc011848726221bd40ef850d20d20a9427f8fe9063a24ca05ec48d0902126ca59405d891a007401383ef024a01745fb85e7081a108409c80f7079a44d202ec05d07de049404a8027010228cc29d8241084210547788f0b1e0a02f418c84df0aaf132c4b04415885e10b4286818b213e41f4846841529090c667788f0b1e0a3c4424d803b09be4ae42e583188a77078c75a44f38a3614cc4574081803a10bc01381390101120e210848311960a4c26f841389c63bc202ec05d003a10bc0118487085a104c8df8089010e46a488593b10842235446688cb0a360a4a209c457086210b4005905120de188430e88d280bb00740118487085a01721f7c01d0046121c21683c307de017686280ab26224b34466805d119e4504469842d2812104c2d388d880bb132c02e4413a102187485543ef87860e641f7841309071084465840d082a3c2a210c48d085e13c427a86bd17ed105626d840d20c61394846440d891a12049d443ef87860e642b683ef019e13c446584e305250fbe206841307de3bc2209c023003a4854013813926ea4a4a206c40d1d0a103e0598d3a881b018475480b31ac50fbe2788f0509be232a1e1c18f0786418c03090a28787009c246817707860e641f7816309022fdc2f386fd233e16621f7c42d1eb23d8c7b6845900150f0e0bb8023090e43647ac80611eed0eae462893f075625721dac189110d0ece3418b0886f33c6c1f781e122c90dbe27f8984867b174c3d3433b80ae30fa19cc4970a9617349e5433583c645847744331892e4f2a131c497271504c613181310306061c0bf8d8c8633152c9e542cd892e4db480e42ad816634ba145ce0d1b56) (q (ReplayFast.packedGroup 6 0x86446688ef080a04342dc81fc917f008c24390e301550da602e87db117e047c482801d0046021410d8368917f047c4828721133600740118487117d0e3e390899b003a008c24383cf149622e4180890504360e3c45fc229010a23bc0558071198a029417c8420871f241445c801d004602141b4c07119f90a2618d8369071e22bc14483cf27f50a26457910b051122f606a84411dc90a2649d84131352241412a9103085e0a24291c6b709dd0a2645c801d004e26041448522882710c420948af886208dc014801d10da442c13b438f805200741c7940700520074894933e871f0c6c218889f08260e3a44fc48f00524fec43cc3c5057d0e3e1b489a912261f6c02e848f005224ec1d682571f9a0f6415d838f0eb62cc44d7862f221615821b4c31b091e00a439586b30e4e1bf41ea82be86370da446a831b10da230218dc36911aa21e43ed88c5003a10bc013831b06be22bc44f80f7117a235c39586b3073213dc393933311961bf446c86b122c6230c94f87c4917b0c6c1b488d510f21f6c462805d086210bc3848745143a23641ed807b227a1c4435b8ee901aa232a457c369220623521b4c8790fb6231402e848d005200740118487004e0da43a787530e92235c46788d90e564ccc99690bf0dee01ec8ac83990d7a1afc05888bf02be22f446880ff118222bc466c20f014a29aa457c3e509020074100809b255202942058d6f1c6e39f471187f10aa21f248598b0090f31f6c462805d091a10c42178023090e009c44388af11aa1d4c3a488cf11b21b4c99690bf0dee012c05888bf02be22f40eb91b321761afc46188c1073621e2457c7db118a221c02e8431085e1b4445788cf0e96236445ac04b03ae09b2457c7db118a221c373889f0b1e232c013801d01f21234240842f085a3cec43683471182144406a88cd0a3a3b9a443c05d091a120400e842f004e235c2cf874f11aa4d0c43686b7110703dc27a48819b3a38dc05981e490fb2ff40eb487b8bca450a43cc0a51cd1217e0388d1e873b00a400e86bb07391fce240801d01351fb62dc91428fb7123c014830305fa0aea3dec431085a18823d3c90512de18ec4d4432d886200a400e86110c1a0cb413847a3866a483a3d0c7a10f4626843a0899a8f471d1c3a689ba8f4326d44dc8743132d1db635e84f68eb710c421690b68e6b053479e42539212094412989368e5b1cb44dd874b13351cb63a8874513411c863a8875313691b8630989b50ea6266a352c51b13091a8e06a8ed685ff1af417f46a193721d144da4679880a44da33bc05d0c261d3c3a290e3137118d602e895d12b61d043a6895f21c62552316c74d12a9184e3a78751132d17be45b874f114d15f6218842d134618944804561920a1d14483450d8b6a14322abc6d30dee46ca294c95b0c56255a229c35f08a510362068b8912cd1036316840c8a47035476544838c6618d44b5442392d625bc3a089708843086448c4415879a2412209c6b50c251036315896a86df0dbc4d743cd91ee1d3c481436f935a1d3c4ac4293929e25ac3a7896e818b1234013822501890a2e49a874b127908d624f93ed0b0d02f60bc8f3c80bb02f411a8e17051602f402e93ac851702f41458d62817b0a2c21680bd05262b1c033430f81723e9a05ec2351bde0a2c21680bc851708d402e842d081a0a2c187845b07990c3e9a2842305170a2c11a8e0485170a2c187845f268a0f34210430f80ba3e9c22c828b00ba0f347d3428b8516169c209428b80ba08d46f7830f08b20a2c6d58dbf268a35f40e584150bc2384c2aa8244861f0c3c1b785a7082a104e11a805d1b7e10c4217842d1c32188430e89ad043a104a20ac235086210b470c86210c3a26521b7c2351bde1164217842d0bc2384c28684ff0996258a187c23500ba36fc217842d1c1a17641878d7d23360dba187c057046a37bc7068497082a10c4014801d0906374418782ab17d9120e11a8def22fe38621b7ce130a1a17a41b7428b9c1a36fc6d5828b02aa177c0e4922b1af90a4e11a805d1f4e37bc2418e8501720a4a241c2351bde017405a8fa6884701747d38421816a3a1220ac421058608d402e830106f210547428fa7016a37ba20ac235082a002c70b8f891c31105600e8023085a115c20a4421846a0174216840d9bf610347d7441581122b1a206c0b501723a349a28d46873b1afc13b43798046121c4f74293a68a34ea12fc25f073a0e84489425f92160ea44ae424f8d8a13d211ac481003a4b42040c86d01f901761bc808100ba10bc21685e70bca143411a824f04be351c6ac8d51290a357a12fc42d00ba179c2f28235049e10bc2868081003a009c12f8229045a03e4241829312e622b403888fb221625fc294908d1c0a062c782425f8046121c21680ab04be37ec0598e8c84bf008c24380ab081a097c706440d8046121c055842f085a143420690e91d2d103626f897309fe384c0598ea4849f10b42e48023090e414469d8def20b6418c834854b088a0724055824e846b17942f3808100ba00740118487085a4d9c8d58d29045202ac11a90511a76416c83190691eb24ac47424235885a2b1c1498556817b37ec65c8e19190a385a040c235010202f470243c3836246aa18cc1730bdd097e0598e9e846b020426d805d085e416c12f84f1221213bc18c8167035a066411a4319803a) (ReplayFast.packedGroup 6 0x5c635f831302ce1204218842f06e24b1419b81d715e630245ff817117710f3e0b3801d004e0f3c07c43d18d7e1bf41e38728879f0dc435f821902ce1234240802702c625241cf834b06663cf40a688ed071f08b47c591b502d6374a1a5c48f00520c6e1e882be84cf059c00e802701fe099a13cc97f0e5604340b38029003a009c39391590d7e269c49c80ff01ae099c1e48279122209d612b8eca84cf059c2468481003a009c0b1826581361e8a10cc167091a120400e80270c76265c36986f7009646cc35e86bf0b3203fc4bf89390af604fe06b8ee8821b0d2c086813f0fb6017424784310432183433f86bb0dc2099435087bd16620dbc1338ac30829099e265848284cb01741a587db043210c430686bb027e04343a788c304ce1ef420a863306dd086610c810d0052007413c830104ed086610c810d059e09d210cc05d06960c6c10c813f079a01ec086826b04ca230c3a789a70cba24421a5c8af02190a26a6c8237886208da086c2190636043414493fb03760d2a144c10d027e086418d87db00ba123c01482890e9e1d241e6838f0e4226ea1e6c05d0b260f4c1e74289821a04fc10c831b00ba0f341448593079f1afc8a7863a879b123c01483cf10f10a2602e87db00f626d4389813f021a0c6c52585ef05120f3400e8023010a217a144c07b136a1ad432e8766821b04fc10c831b0fb6017414484130d4e1b8403d810d136a24e4350865d0e26244445f83d91f9a0954180841487b306d40de8301079a09547be8dc3016a3962086c413051217ec353831b0432017409f86e10b221b1c3ed8431085e1d3c3a4893b137644f44a5839b0f4e04341ec47a79f9a095412b89050602244a353c13f08260c6c10c85930d4d1d9e18089108d4f017431d83ffa65a123c014913707fe0b0231dc63b13421d244cb463b8ea61d2c4dc460191fe1d4c4814413827e086418d805d0826164c35986010c7609b4374869391fe1d2c483463b8da20864218842f03ae0d048ad460188261acc18d82190b260a242fd813f00ba18043498c2f0e520f5412946018d661b44218842f03ae46cc13686fd051609547e6839b128a13a63a5894c88270a242fd841309d2442c3d344e98432123424094230996165a209c219091a120420984e90a33508c2cb44e980ba01ec3898289053204fc3a282190636007401184cb09d224bc4b88255117e02247e68e591a1e06d405b921a89d318ec144441385121a9c09f805d0ea208642b6831b00f61c2c88588f511fe158418585910996143447d88f911fa146436784cf09d2208c41287690ece18042294289827e086418d805d08620074013842d0d460a2435a8413135224dc48087510e8a26444d586250b22132c28689a3220625ec4b38987116603f445e46b58c2226a43a789a68d4710c42c9832d259214a64c88753134d0cb6218842f0da2104c4c8874b116a26aa144c13f04320c6c02e861113521d443a289911356164428684cb12ce261c4bd8299003a008c22b851900ea0224698413f827e18443ed8431085a255c144895d065a23dc312915706f314a44ac432d8fb6255c144895d00f6012c09f8219063610c4217832d07aa1ad40eb825318610cb63ed832d0c72256a196c7db0512257424780290d661ca437e82c10eb618bc4ac428980f61f6c32e890b0512256c180889e85131f6c03d805d0e2604fc10c831b0512442c47b428985123f349fd825512590a2603d865d121606d40de832d1efa370c05a83791cb104fe18d802905120074351813f0fb6255c03d86b507de442c4ad46b587a60f3c4ae865d12151a8e3ed828912ae1ad44ae807b0cba242c351895b07de099444fc63911ed0fbe4ab84310052007421682770c4a0fba351c6b50512086424684810052007435185970d6e21b437482768d4701743ed86b512ba01ec389821906360074013859112a221b4881892d114e03f435146b585121f6c4ab8029003a1ad44ad915729b11ad63ed86138f7a0fbe3158958851310c414483ef0fb601744ae807b0e2610c430686b512b60f1636e90168513086418d87db091a1204218828907aa099c47b860d22461ad42cb84cb12b618f44a7428986361f6c24782890c260f1459d461392ba01742478029003a09c4894895b0e82257c1b48ac28513123c1e58b3a84330c6c10c848f0fb60a24460895c85131f6c02e82890c22255c56b871100f50cb632e825512160f3c4964289851201743ed895b0e9a25543de89590c62132c4a74289886208dc02e8a1d00520074885813e84330c6c02e8289143a0cb410c82d5113d0866196805d143a1d3c384861300f61c441bc82f905be39f410c8de7014a02d44768229265d1436217842d0a19227e209805d00f61c447f0910b15ae240400e802322060a740428d32865b123c014832d11a64ddc209805d00f61c447f088d7113e1974129890091af3f8420988f310da094a196c05d143a00a400e88d7065a04fa46bc05d143a123c014801d11a644a443c827891a701743a78709091e00a439086a08513123c144831b11831cac1ea802907960afa144c28911820c6a461c05d136a1d244dd848f00521c8213ac431005200745f68274918301744da87491376123c014810d0e430aec1b4c48f00522cc438182be821b0c0402e89b50e9226ec390899b06d222e411988bf05f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c4881810c81af1d3c49c80d709e225fa086c8a51262034445640a180ba04340b380a1027e05c410c824104ea01ec13c89bb0e223ba427883d884f3028402e824104f208dc08681710e8a0fa449d89a906be0ebc18d88b9042603441c494188637028402e813f048209e411b89a902e224ec10c810d005200741bf93431302442c5ba80d70ac209547654279821a059c0508241043209d40b887db00ba2574496807b0e223ba406880d7114e4d0c4a842658e5a257c4ae874312a9090612080a10d660864368810d02ce12342408431003a10bc0138f3b01360d048d981d70dfa058c13281e31ba605cc6ce42659dae3ab40bb8d86848302843598219021a059c2478481003a121c3958727237a099210cc171014204340b3801d004e086209fc171014204340b3801d004e04fc10cc0ff268603da09fc7db04820864496895d014204340b3805d086210bc13a8a1d07b644f435b89510afe04fa120c0a1021a059c24684810d661bdc2ab872706823cea10cc0a1021a059c2468481003a009c0b882192686167c07f8241021a059c00e8171004e028410c934301fe1204246859f1276260406b8ee90af6266c0af8482843308640868167014205c400e802701ee09d4120c24100f509d62468481085e167c35b84f4848304341db817102ce1f6c8fc86b507c20b7c7914219821a059c0b8801d004e03dc3ed8481117224ec10980d1075e3b5c75d83db228609048b9848282e321b4050c10d02ce1f6c02e848d004e02840b1827906660c6c4a483e3073e05c437089b500f60d2c38882190d4e033c10a8193029a099e87188ec84331b844a4839f004e059c2468163085a0f6c3199015202e491c2dc898b09fe349a0b8c333021a028418d8949073e09e40138167091a058c02e821904ea42fc476814d180e155c0b886bf04cd0c6e199827907720c6c20983130d7e155a1dcc33300ba1f6c37083a58f7a0dbc318838f89960a4a199c027021a059c24680a102c61f6c02e833312ba0eac03d870b0e221b1c31a88e086671f6c4ad82790096155c35d861312ad0c6e13c810d02ce017400e8027063603fc36e86bd18b6155a13cc027021a059c24680a102c61f6c02e827912b6257c3a0895d06960ccc1c783b90f450e3e3ed8279066624b44ad805d12be1d044ae862d021a059c00e80270b1e03fc1d2433380ba1f6c13c834b12b6257c3a0895d06360cca1a5c38f021909e602e810d01421a8413c8749129a0e7c025834b078a10c421781d727461b544d5862b13610d2e1a583b908250d2e013810d02ce12340508163071e0c6c3d1427980ba1a843ed862d021a02844a4839f009609d40b8834b04cf10bc536826682e304340b38431003a10bc01381710b1e075c49c80ff12fe035c5ff4275821a059c00e80270e5605c42c7893901fe25fc06b8ed6814304340b387db00ba007401380a10c5a09d435086fd07a24e7407f841312fe24e406b83af04f20f3c76b427580ba1f6c050862d021a059c00e802712b6257c3a0895d0dfa0f449ce892d01fe25441d280d70e5645641e483ef12ae09d4485462d8c7647d2050c7db00ba10c4217913d22861c8405086e112b618b44ae40a1821a059c2468481003a009c1e886bd01fe166439583c901421e8c1208f228e4310bc218913d0e0604340b38481003a009c0af90bb0e420f1c9ce8725079203fc05087a28e4304340b3815f2176123c38187db00ba1ef4598836f27ca132c308840c8d8f24fc0b3848d090210bc0a683871e7a3d443f083db0b3e1ec40ca82031096229a319c6c70e9e252431988ec8d8f252c31988ee865f10c421790bb065e44f20afc48d004e058c3f6815e8d431a843a7874913751a9e0b3848d090210bc3d1824f849e167a1c7c1670fe50cce3ed805d06261afc2ab895f0e8e2554013810d02ce12341e881630f46179c0b4431b87a204343ed805d06360d2c395431b86261afc2ab802702ce12340b1848f00520074199895f127e1d1c4aa858f01f20c6c4aa81670902446c1c786a725c236c40b68d9c8d4f008c2438139045a2384055814d11010e3e79e8dd3029a05ac470822d1f150cce18986bf0aae009c0b3848d02c6120400e87490c7625342c7839f01f20dc41a58f3d0c660ccc1c788f089e71b4c37b804b23650ee60868167003a009c07f86bd085e13ba1d2c05d0fb60434025816709020074353895f0e8e25542c7895101ae0f3c76b83b9074a242c49f82b30dfa1b1c2798ebb0306026c6c344f3804e12340af842f085a08b49f5851109e63b9a363ced70046121c756839702da23840588ebb1c46178c0ea8eea8d4f1bdc3698167091a1204218842f004e075c8d986bd12a2166406b90bf1dae057c1d290bb127d104e02e842f0e92104c35e84f48827104c35346b5821a059c24680270906058c12091428d4f04340b38481003a0994395810d02ce123401393408907059c240801d04c9104e086816700ba123424085990826120c76b8409075e0e7c75d893d1256178c8a1448382ce123401383d9217e057c85d84830c6624ac06b89428c670e7c39a448391be035c4724413886210bc1e783d90da6012c0eb43d99306035c49e43cf886210bc5ff887c82e3017408687db12b608642c7897f02ce1234218842f004e0c4c1e8816312920e7c1e78171116e034c5ff81d71dad) (ReplayFast.packedGroup 6 0x34c4a880a10862115c21989570d86183c135819281a710bc0798591027d0206077886d016203bc082808112aa440c06980d5925a007401388a72846254407e85790a5e035477e40d381de020424684810a3102060b880b1020a257c077850d12a6034c2f3823301e20074013808101e2254411988a70a3a1aa4100805d10da24b41b080eb01aa1e7c77e87c70e2a458a069c105016203bc078895102e2257c2868953091a1204462859f0afe440c4628951003a009c45380f901a6147477e4105a22203be3ed80b10c6a02c4132805d0e9a25540ca88a704ea24fc10088e1021a0fb4082830d06d61b24077833f0fbe1d9409788f706020bec12f83eb084104be1b580710dba04ba13ac171016221ec4af419580ba09943a680b112aa05c44af8201045a08cc96e814d804e12340b280b111c224fc37988c507560e1c0a687df0fc21f243d881950ada15fc4a88275114e086449684f106c6033c38d427587da0c3408680ee84cf05340528d6903c6386a132c0b104c9081e2db81f882e305c4058805d040e1d04132c7db12b50866217884a840f02c44ae830502e2017439887a10142132c2118193803a008c216808914a905c688887310162028402e826501e22544083c23701a3132c4ab8433129d02c6050805d080e02c4398874504ca1a8426580f1046e25bc4c08433135102c605880d1136a01742038107052605c431e841482e326d402e8293086210b4312863106dd041e068805d09961b82068c23701a103c600e842f004e4d0c35b916703260dcc44140d181621ef44d7910b135218bc48240b180ba1d4406880f10162041c3968b310cfe1ba410341078162034407880a102e208dc265875b049e14342018b3121c61cfc33f86ed0e06168c53786e90432082c1f3827511f625f4456897312860d9414081070a4e099a13ac4331202268c4598987128e0d9414081070a3a099e220830d0a09086647c896112ce22a44b1894112d20d9414086a9020e1b3c267830d07c617aa058c0d101e20284058821902e2438c2658237049f25c44d584331305086602e8751043102c606880f100ba1d440588219a216081e10382371321081e47f87bd0c5e26520b8c42f0d6e064c44384ee8163034407880a1005200742178023004e132c0588887118e08dc46884330a46232a058c0d101e2132c0b880b0832710bc2c885228163008c050801d040e02c40449103032502c6011848701620284894837d22ce082c4668213924610cc48e420b91d610cc47242078046121c058891b119a238a0c9c023090e02c40c9892911462374286820b00e6247c2938d00832710b446688a1043601cc22d8cfe82e30344078823302e2132c1008431085e24a448d88a311ba1434039836707ce247c1c587650fea102c1d883a1122a245c35c913c82e3034407884cb003a008c11980870402121c05880a1085a0f940b888f111c62284286807322160d9c473838b11b61b3c083879d04fe1f4422d8b8482e3132c00e80230466021c050842d014a05c445d897100e6116c6634171891e00a4081d2dd058103c602e874f11aa1a8407892dd129103c633b805d080e1d3c07885ef00ba040c0b882f9122105c602e86a105860da2081c6e1046623b42038023090e108405888cc81e30c34203805d0e9e1b8435081030cee23b41f38367020a03c43b1810d84fa0174218842d0c520dbc141828108420bec20a410380ba10c421686cd0d9e0dbc4c586290b6a0d4439f40f180ba1d3c33b88ed07420f9c3ef913881af22fc0fb40d180ba1d3c00e802702ce0edc06880cf02061b84350815f01ae03dc45b929b01f20cbc109894907c6099c217814d032615b427740d782ce017408186e10d42057c06783b70e9e035c4768207021a0f9c078893906be0e2438d410d840e033c1db8167003a009c07f897f065e15fc4a483e3029a064a081c167003a009c081934310da03fa081c167003a009c4ee40d7880a08b491640d182ce01743a7840701421234240842d01a205c437080d70b3e25fc2bf8ef508b60e3a06bc05d0e9e13c408180d71271040e0b3805d0dc21a840af8407076e1d3c218842f085a0c2c1af871b0f8a08642f78c89131613d4367867f0d822cc44d3842107ca043420a862506f60dbc08182830fa108661db835f0e361f1c3f7805d0d42101c217821309ea19fc598842107ca102a0b8c17101a221b40b3827509e20284216824f0432116c2348d89255a33720b8c0d110da059c13a84f1014210b40b88ef508b60864127c5a7249508661db805d0ea22594497896112e2440c1af871b0a1a22a43e6896304261d94075417182ce028421692b90afe05e44c184cb02be258422d8eae81a30344436805d0e9e101c05086e101ae05c44bf80d30bde086436189a7048310cc1c7421986e21a840b38407086210bc89e92c5066e0b6c1ee4171885e04fe36284f681af059c2468481085e093a068c3b702ce01743a78407014212342408431085e10b406b856d0b3a167c13a86a11272057c185835f0d5603442f78c89131613d4367867f0d822cc44d3842107ca043420a862506f60dbc14181030fa21f1444484530c161c7c37992db1291040e0818109028608b4476410d87ca1b3c1af830b04aa09fc22987c50f8e1f443f781030212102c4768201080a489a06bc05d01ae)) (q (ReplayFast.packedGroup 6 0x83c14c81c301aa020437b91590439083e0e180810dee456406a8a7483870204218842d051a44da0c9c09d0142064c4b0417192d610cc4d34159810202c635d80b081db10cc356894112c60c3426783850f3a17fc3b440d1915210cc45940c5810a1f6c04080c50d7a254405086bb01a1031606280d589960212062c7db0162255c05080850102253c21982ff12a102c6218860c813b0d04042c05d0fb602c404e8081086210bc1a5804b03ae0214316895b0dee45544ab889f01621f6c040804b010a18b4218809d069610bc0eb86f722aa10b40e1408581021acc06280850fb602c41b0895b0696255404e8081091a12042188029003a10bc2cc88c52686085c11f804b03ae21b48ab8237125a09dc47b895704aa3dea042c7db01620d844ad809d0102120400e8023004e0e6439486fd22ae440c47b8171010a229c03880c50136231498b823f194a05dc34640c58fb602c4040915711ee440c4538071003a008c042823712ae027401480270b2a21b44a8892d04ee03f48a340b1813a1f6c040848d0902017402580b10b321af42ab862d10da0352058c09d0fb6017404080c5073202c407680d50c5a0ffc04040d588621f6c02e834b01020314204804b073210bc359826d0d360a2c37e839b09d20352076d3fb079902c63ed805d0102012c014801d01620e742ab82890c5903163ed809d010203142ca80ed02e208841078c91126a23a40ac8945049a02c447f40ed818a017405087db069602740408481086210bc216804b03ae02a40768f8d0d2e36bc8838f7b0c161a8a076c0a9013a02042ca80a1091a00a400e9335035e0184076834f22ae08dc136869304ee0a2c19682551b8103b605480a101021f6c31686f722aa181429440c58096020404e848d0902166435e87db00ba155ca11862c813b020400e8481018a02741b1809a818b020406280ed042a1a7435d86b30d7e017414c87db010218b499683070e560e641e4826104420d943a98ac912720cdc8a2426192b618e44ab4215809602042ab87db00ba1b8c31640ed80961f6c04080ed0aae02c447b869300b903b63ed8081086210b435d86b301da23dc0e1c62506f103b604086b30162180402e40c58fb60204247802912aa03140e18171042a233c0ac8c9101da251449a824d11fe0c0415f424d8102093437387db12aa265c1a882930fee1fe2126c6bb0d6609844c841c38fb62554040824d126a035434e86bb0d6626440e1826111fd070e18082fb121a24841f281c284c318e44cb40d58fb625541af804b010210c4217855713420fa406a869b0dfa25141cd840b0fe21f2402e862d22ae08dc47f899104aa1aba126c04b01021afc2ab87db00ba21b431640d586960172062c7db12aa02040118487015623a410783e7018a1bf4126831b05660bec06a86bf078e098206ac8ff121a012c2188029003a10bc49a827101aa070c5f1869d0d35093604087db04760f2c39541c386be10c41d6824c818b1f6c4aa88e907ce083c0408431018a0e640e1823b047a0f541e980ed121a24d44bb835f0d62093620587f10f9242cc18f8991049a4b220e1c7db090e008c055848f00520c6c17c82be818b009c2468165018a366c0e188ce818b25143ed895511d20f9c040823b047a03140768c91019e25dc49a86b106be0e6c1c4832086c70f5439543618db20d42149c2930be64d2c29686a486a31f6c04084f30c590d2e36886d30c590d0604082ff885e0bfa076c0ed0d7a10bc2ca84f6867f002c65040d5853200a400e827108624b2406a4337849a10c449c82552592269a199c0a1046e132c480843311f10cbe01d92c08637255449088cd11d10a4e2f982930a6614bc4cb429391620a4c45b421d881a15f44b48637135905c60b8821b043a25520b8c8a7044222c2058c301091e00a49bb4081810202c2081cdd30e32379a058c48f005202c40b88103137502c605882fd12b9094e01e8252862712448bd430b88b21ee2160ca61189508161658204852714b429d4287893a297a141c49d250905362ac814c821300dc08440f3824603ca140c499255109f62518c1c84f33b54143427587f244da040c709010109ae24b865a84cb117c587425f807e3b42129c2c51415090624b93608433402c54f4205806e535a101c037294107ee2428f46832b05bc2ef415582de05520a6c4a3238504fe24e8c2a825f0b3c0fd406da01601b2086c46713b5042616594da820f12bc2a94105893a52d207cc49d23c903ce01f946a81e3109ca3740ef816e36ea075c193014102063ed808081af01c403a88a881ab094c48088f504ae23ca040c0b101ae03ac4aa91030102123424094230b2e0352075c0d7016203c44a881070141035e058895b00ba1d341d2895481a70754346408182e202c44af86d300ba10c4217831310da256c3a6895501a6231407591b3227a1bb449f83ab01de254c04085a30b7223840a683870212080c3ef88a7104e08642818950810302c40b8895f010221b44ad805d0e9a2554069815f01e6035c47040f3885e10c40b880b112be03ac89e886d12b601743a6895501a623140e48205029903be217843102e202c44af80eb227a21b44ad805d0e9a255406988c5085a16d428a90b111c2053410188a681d702c4436895b00ba1d344aa80a10d8a1b0c4a8824112ad034e02e838f0162) (q (ReplayFast.packedGroup 6 0x18747ca92970cda002427d8731066d147620e84928a3315b4614818b19a90e560ce841d05a20e3481483d70d7e0e5228ac38d033a40c4a488323091612442b4926502c6007c22a43958e4e19541ca4513814a19ca206c4bb0441008e011812908190ace38882b28a1b0a646454505a9c645b2281c2db27290d96171836489ef50cc17b92aa84170604105813e89e744e438b870d0fc5083e54e839e841b030c01f855102de083c80e9035041a44c2277c719092e182c7cc84e9100611eca1544e9892e4db47cc44e183aa030c08587ad2565055e2aa81d502ad135626a8596872b4d241ca43ef8c160fba26ec6dd1c011006881886d221643ec95742d589324f1c80e422f83161c447a582030ef211ec52341fb85aa06d42af9491071a100481882190ca608bc0fd4451835a1caa166c60505990c263b686bd061100ae2288a9d0055133e21284df16f912fe22f890e89270774247c19d047512360e491d882ef05dc95f901882ef063c96c40bd817a40640bb8f50817b063c05e4487a4d227a2219c1a30865120e96f92a101e50006000929c890311941b9447985922fca229c03729a5113e9c28c58888306a42af844084b7096c1df4441877e40cc613942884b7157c02681a32066096a219d125206651440fe443189524bc462341f583ea2aaa217c49709be472c22c926a885b116492f431580ae02442548459239602849468314881b049c7614259a59a09621c7c38f14a503fe639840d01fd108e30380d6884315a422a441581e2202458b44138a9612742e587190b01103689580f68817181c7f1427789da13ac13b400f801e2ad2203c0e1080b0bdc2c44403a4e21ce43808216876b01a47eb4005863a0ed486380048803067480943ff835a04e49ca4373893a0dca1fcc19b240d056624e8158810b156404243cd89562a52135c09304d509ce87d827286d3126c1e6432d893e0cb21a6c34d06d10fbe0208b0c81af127406b43eb893a29921f4c4670d0909ae212826a85eb024417a43e78b9228e21b4c35516c50d3e302918881cf0da4073834e87cb287c3a48a2287c72c64571874901d102260238089042248021edc0e907b6188c56743db963a2c6c3a08b1884e721b4885827287b30f6473f8fa103963d4a1ecc0d31c8e073471b40cd806a00fc01d8ca08057033401543d19382283c50943cf95224b2c53e43cd807631ea012c02527b50f2e544862316b61d1457a43c994d229fc3a28a8082af055c00480a6878f1cf405540e38072138c071420f892e083a1dbc3b706b50f16022839e841f407441b820e859b139c16643b9a4020e7a197c057039e3142129c4e7007e09020edc18f02f238d209ac4e109ba1faa071c31d076a094c07187768107182424d832e8093011c09c80490332020c0ed8134876f011460d43afa8da49a462340d3839e034a1d6c80723950eae08d8512874b031c0cc92928743485c882439f818e00aa1cec4df04810e6e0138a72871f4a8492a438ba17237f46f284e71b150e260bc81e48463107412382ef18aa08c432c815b0552122c93a412f859e04ba1c3c2ab19150e1616d8d5286f3063c0c581791a4e376c76b437389be181421a436f9afe07546c7436980324eaa1b3c16f0aa203e213dc6df0db609ea1b2c4071ef10d8e20e8b3286c3346c9a28e6486bf3a3c9a28d4886bb353c9a28e9486a33b2c79693131fc50d2e061817301c10d06870920084b7096c0fe4337a72207242e043338c92085a196c18f1a410c8613091728637111c661430d9a1e181c69b42ff8336465a159c71902490a6e1558293a8862c7a0b2c559097e085a08ac11502c909769a28e58801f003c12e428d8b8649942de428b81264c1a144c1730d19007600e8ada84ef00742ad426d803a2bc2133c01d16f5098600e86fa84b700749284255803a100208dc01d0235093e00e86e480f3007403c410f803a043a126c01d24e508de00e844e81cb00740724221803a4bda10ec01d243d085e00e849280570074015421582f21a32097c12f060d084e9f4872283f302bc032840503f1004e00984790f6e096a107c4e70b0503b60d280ec841720d43cb80d083af0b241638dae8387069434641938e221d520b8c2d90d19057e2a8812a82b3063c3e940ed8aa21a32075c1992465038e3cb943481bb4da46fe40d78e322ada06ac0d501ae2bd428f8aee81af14d42928aec81ab2b9c571852115c10346071800301b9031627d824281632a0c37c81fc8143109c2a59212813b117c122409b90420202042c01d094612dc2f08493238e46440fd408189424a9a02ec29b0ec500a602a84630a963e52013ca210eae3c02011cfb502423c0200ec431085e10b404080850142012c062809d003a1b4426586b30dce455c11b915b0d36155c0c9834706ba1bb437e824f0666034428886cb01ae086c011896312ce14740764023810a00740409157099603aa00ec09d018a028402e80d502b20074127874902e225fa00ec09d01aa120400e8081010a02c42c9809b009610c4014842f0046009c36990bf265a22fc2ab815f03ae1afc85d80ff0386238c48d8a0704ce25020e1c085117e020499690bf013a02840ac80b1018a083c10585e7119902c604e80d5014202040e1897f016205c20e1c09d01aa0314050805d0e92070c0ac824e841f027410980a08387) (ReplayFast.packedGroup 6 0x21dc36e8ab28a27126438983bb1c0a14946ca44e189320e5c43b8d8507d237021cbc2c70e263742194ccb90e2614b20fdc4b5237e115c73b8deb195637946c38def00a6049c01886dd0c4a370c25a85e709460b3c139832917a24c640fd82608653091c1678d871bca179c73b84a30652374c20e81b523160dc462a823b07c20d2e89b86690e4a4ee48968356865336746f78bb9073205cc00e8de90ba2138200ec4b509464c7c10b8655059e179c189850b0a0e021400e834b279a2cc417e82fb05da0bac8d0835b044a0ca21a5d2dd072e4682150c6790b7902961a580a505420f9e9b48db685cb117c02b90ad101a210c40788690c3a12cc399851317bd0a86052834b26ce37cc06e845f1aea015c856880f0ec2382470686dd23fa18146f340a58696444c0528dbb1ad636cc6da84bf00ae187422f82e5215a202440787fd0ec20a846528c851b610a86889806f017e1e343dd8db10c0a43ac31f86430dbe0a82052c34b0946444c2f381af014a37dc5de83e70932181411c855708de43d45608629100508e60d7823887cf0d2c88980a51bc50b0636e8624814b0d2c0d785e70946444c2d0889b058211bc44a91bf2422136c0528d79190a327a052c9e9101a210c417880f10d202946428e011c1e2a3470b40a58a6632d465780a519710b0630e85e7058204e48c58b1e8583444c8ed8611226a04e40d791130582462c36a867d0d0e1b443698bdb169a1ca41f345a1869618348898d6f2226188c30e84a30b42203c4068869108637946f5846f112a37bc0528de88c1b0d2c889860c8c5317147fa859c8bdf27a458b8d76869717bc1a58c0509e21704314907120f63bd48d386410c0a00fc3088b051fb211bc16193f08c5317bc1a585c1180a18a478380271d3600fc8d389e920062024304862c8c533e2464282c3017e44849f887891a2a1efc17445c1980a35d46c68e091bfa37cc85c8632869717bc1a586292042469c2e08f8d24363ea47d58ebd1efe1194325803f0c6b0b1c3af4633807e52e44f4462988b640848d385c1243618a47da8e511f0a3b0c318c9e900821394906462d8ffa10ea314cf89190a0b0c9f88cf9058e33ea2e0ca930c590d2e2f784a3084a226c2e08df11bee36246b88db3234a192c24c86051fb2139404884b30bce49fc0958803100215242e287990cbe1c245fb8bd1036a367c6ea83bb069517062f7889b0c6235e46c88e0113d220243fe87dd08e617047a28cb51c1e047470b45c18bde226c314806f0b8202fc3c887c28c6317bc44d86290c3a12ac3258c850c1e02fc33687890e621efc2e085ff19721ccc29946299b7635ac6da8d810932121a2e0c89b0c5235e46c885c113d2139401f88090ffa10ec2fd84d923b518a630e84ab0c96183c337866d05c61cc42ff82e90f9604be1c3812e85d3183c33784ab0c3a192c33683f1093245fc02b805b05d1183e302849910c5121e243927e8bdf17bc307862926de41248d3905f1a6611dc7f046299aea38246fe8df31c0e2c5c407880d10d2210c0528e0c8c1f183c31486310c5a3e6a318c62d234e33f47d184771ef918b623791bf0366179c81081008c5337942378cab1bd635bc6d88de3237e11dc25f848b245e370a312c29d0c0e01dc3b78646814b192c5ef80a52415188e231845f195d184e1e687331af9183e9c1860d9bca37ac6f1860188be17ce2f98dee8bdf17bc3008de71f3e11bc88e4601a6de379a2f7c5ef1e8917fe2f084a3096e156478d85bd03c245942888357076614222f7c6010bfe17ba300cf9d152637922ffd02d00f6115c2ff8f9b1526378a2ffd3830be735bc4f4861d0dba203c3b0863f0bf613648f645ef9f4e2a4c6f74239858244d20ffc1af02724d1489a8239082e07fa1e2ca9d078917ae60483408bbf371c6f88aa11c0501266d380491b2117067da8e01152642222bfc4a70abe15fa2a9c5550aa516e616384e7031a13ba2dacdff0902381a2d3c385163d167e14181248b2b040c2ca8dd2841b139c106459989c630f22cac2c70cc1164618e85510186101a2c7c31d15a114fe26f853e86e70dcc6f84523a3b618442ad85228683012c02283408b07201c9d3457f834e16721c2c1bb070915f682780571d0515ee72c8b131cd104d609a88928683107459981ad0272079ca01801f0681082e271831d0246082a2bcc2e3025f0aac09745698432078c12445619c721b7472044899b3e46ec6fa437986f204a40938ec486f33c0c0908fb685230de480c4199824e477a075c1d901d64a0c0cc839309120a422adcc031b16139c6fe4557995a01846a14371836a10748c594c906e205122a9c0910c964a1c085453b85b61d745b443f5a93a2d9c1fa83068a6b4b3c6544533996601846ad4531858e195a297c7130a5114b65478ca88a530b1ca2b452785e64cda1f7c29d058e0c741f7452589ca049c12f452389e22c12229cd8b262636821abc1b5189108c6118886a83fb0b2c2294151818607540a887ad021507ee12382cf1536067c0fd841d285e0e341ab81fc81c3030c01e831d02e6219c3d4879701c214c406c4521806600c4765447d853a11f228ac6bd22590c4695283112361086620e82188227318c5bb82ed02250866168821883fb14541eb4113822607f223ec0c302e60c747ea4337884e1544047864b08fa1eac07888611012)))) (q (q (ReplayFast.packedGroup 6 0x32bc6f2845d1be111f623e846108ce378a23eccad08b232aa18bcdeb08b237da080d3670bce06cc8108101062d10e62aa811c87fb12649a342a1854216fa13ac5e717ee19e413a823a87df1394061817307de47c21fcccaf194232b46598cab196a139488280cd29710fbe950886687cf21dc6938dd5085a374a1ebc2c7287d0ef62f18559033e4fac0ee8376874f0e9c23584691f390e9e680846519f90d2e093847c8653471c188429f853e11942348cae853f37942358caa8217226c6f140df9956370c6c38def00f628c40298127058102966e284871b0501ae05280df00d60f9c76a9367196235d404884b3021638249b38de70c0a0a0487a88030b8a47ec38494c31bb21c4c706410ba6ce37f47048dc91bce182414e8033084a11ac5e18bc7178a192c14090eb1fb221c440187fb058e186c2e287610faa37648fd864729d21bc436e86db0e3a368a035c0a501be444c035810b1ad50a1603f846d0486185c81682368217444c6da8285021501e6031807f08da090c0df8617205a0e9c6398078850b444c6d88dbb0c0a126423290451b7e329436e90f5100617143b091fb0c8e1c4c14c83851b5d042e8898db1222636b4304804108ca10942598091094636ec325849921d63f6440187fb03ae17143ea81bb295247ec2a4868d1b7e1c240cb859d0bc236e2035c0df014a042c035419789660ca2085c4b5237e115c0d78ed52226042c5d28d6f193e35e403684250c96126430290f51ad20a143fd94951aed042e25a81af0bce4d8c37584a32226065c1a586051c02385c36e810b053d0d2e88984b5237e115c0cb834b096602440d785e726c61bac1eb83bd1c0212d42f384a322261b741f7829f853e383a1dec4250c9612641de90f487df00d425a91bf08ae179c0d784a304fa45cc26d84ed0876200c4008761105e191c14c8071070a150c39484fb0dee4ee21ebc425035e385c5ed864b093243d403682850ff636ac9a98e128697109425981af1daa32bc5b88cb5197201b432584990c0a328c1428cb3065317442a942858932128c13e917309b61c249e38434832f06bc2f393630dd6128c8898de51bde1b740858def053e37a2085c04b01cb06bc05fc27d09d6021205dc5d1021501ae06f81af0bce4d8c05284b50dd618448df84571daa444c06791ef00d635cc05d8d6f193e35b46bc8d7d0f1600d40cb406b896a444c8f781af0bce4d8c3758611237e115c76a84a3012212cc194834b07ae380488984b51c2e2f3c30891ef035e179c9b1804b237e115c76a80cf017e0a7436e8b4f150a174489383050562383c035823f050a039413e43d7884a192c24c90eb077b200c3fd85c515521f5205fc041017e32d465c878b032f3f6436e87af058e065c51a434b994e371c6e88dcd0dba126487a8b4f100617442e28dcb151647ea194d1ef1bca32ac6e18deb1bde014c019829d0dba2a1431283052785037e05280df06520d2a015c4a5096a010c031846d21a600aa194d1a707760ca46818ec11c9a3ec47cf8f83006211ac093805309ca4a52194c3bd234e13c430883291e0e3bf47678ce11e16181487a8465053a1c12194d1a7007e0ca46a490891fee11a424c8fd907de0b0c81581b11fb50ca601f91a709ca11941eb812707f23f641618fdb03621cac19443f9a006428c30486dd13da440c59e4329824e1194272803f093218147ec8b0513da2cfc265910306522cd497c8b3c87af469c68a8d551fb20b0c1638fdb036234921ded1a71dd23f8473e90531a66418c01e846b024e014c36e862520bd0eee02193f1060206fa1a5c0a501be35d46db8d8d1bfa12cc6f390b908ca0c8465880531c12049c01f8465093218147ec92e71006200440285c510d220bc3b891fb00ee0a6414e8dc90652376464582e31c1a47fc36e87430a8d0ca61dd83bd0a490c8623690450a45037e25a80df0642074c8d3861124360ca48d3902102820d2c66a8ec31d6e3afc75c8ec708d614ba1a5d1a720420d2c6808fb510ee3e04234837189320fba1a5c03f234e408427284650876200c2e283710696049c26589e086e3119401f84e5087620043cc88030b8a469c81084a30696049c4f6942304c227f42bf86dd24121a321a5cd0719f633e432584990a610ca67d38ebb19fa3e747238f7d1f461b74029803108d6049c3124321896a39dc18b431fa43a01da18bc5e703664934251902107f20c0c11f823b2992447c8ba83211889037e06f8db51b0236c4272803f08ca36fc36e8dbb0c0a3f6497382c3100620043b0882f0c7e191c30c807f194a0504093829d0a86151c6d684fb0b9209cc40c821f13f90a7e39985d103f7100c5ae40df896a46fc22b85e71cee128c02581fb1ae602ec6b38d791ade327c09384e50f1a00fc24c860521ea1f246be880310021b742e287610f32191c8fd829d053e1c24389870f063e2f444f980de83f707ec25a85e709460c5c5e893192656086413043179cee033425a91bf08ae179c25183291b2238042728317083a06d48c5837105a208ec1f083d707fa0d2a18bcda7018639dc65a80531c02049c5e780a908fa05cc6e680db059e09cc00e8793062e383a194ce77019a109425980910bce128c25a864b1fb21264302843910061fec2e287d523f61524384821717ee165c0b381b5043e4caca11832909c200749388513024a) (ReplayFast.packedGroup 6 0x11ac70f90210b8e05fc5518e59149a0f6c71941a7808211947ec4197a70640843088a4d032e043c43b820126d2050410482d3034d082605b8d4c834f181c1638208832f2934810820126d205040d3861126d20b4c10880b719e634dc0cb8ce28423181c10482c7016e347c675819719b1082610089d70412086c51e826f1549069e9b482d31fb6069c0e7c0b719d2335c6878197839611948bc410f816e344a007c00f1aea01ac087800f1bce0324155904505261702064c00f1aea01ac064810f816e32c2064cdc91c12181c6fe8e0d0dba03246f9807f08da04f46f3861108ca2c82064c45f072e0dba007c06b001e03240cb8d771af2192c1088c9f1ae604a4251820108d6073c6b884b51ade109424c90f50ff62004a4a882f1ad2051c6b384e5021d073e64f864b0c25065e0648d790422327c6b9812908d635bc24c81cf0c0a43d441588030b8a47ec384850909b6043e6be81078bba4bfa064c21104fe02dc064810f096a08442518201196a32cc6558499053e109408381471946065c65c41478abe096c15b92ba820f32ac21285d3196a181424c864b16de2dac25980911942051c09184e5221a200c3fd8801025616a427e850110d2041c417866d0ce2151c30d861f05ce09ea087c0b7021d073e3028499049d043e10880c9053e17842ac84b5094632e42ee86dd039e013410082cf048e017413982a9060a043c57a821b13f1073e655833f028e048c272910e828f32d46508cab093249fa064c21104fe084423e83d3205a27d425980c905c6051c0e780a70f06202c2f780b71959032681682cf042244cc3298621048e0b3c23e820107be013412d8311019207dc154861d021e278c1048a4287bf02dc1fc414787be37d2087c10f028d0f9e70b890f1bf50f4e108846e8237178425b85590946091c11082170626046c28891650d06142413e872907a60f548d843298ca60c42174c4990c0a2024127c64b10aa1ff432f84350e122dca108d0450556011c1088d731af235c422f861d0c9612ac6b78f890c1e0b0c337866d1e5e0b8c18391111afa177436e873316aa17846bb4211a08a0aac02382111c0237c46f2889b1f12243c16182e309b20c442f892208217117c0854211849e434402582ab008e1364167831104221a242f8920105da4882127c2e90556130426585a7049d03266fb8de31bf6367c0648df4849f011c200904509460804127430b89320c2a127c2ab008e1364167824700ba087c8d883ab263e2064191824e85d30aac02384a30ab212dc02ec2cf0651003e035800f00ba35b46bc8c9f1ae60a7423586071ade43d440187610c8e1b746be40c9884a10ea02ec05d016e2dc465a8ca71966181c3258cab053e109402084991fb243ac16182c710061fec29a85c5292a47ec65187090191017613f85e1096e15648c884a300ba02dc65a8cab0c0e0a7c020849921d63f64401880105860b1c2e287990a6a47ec38480c91052328c0dd80f319410b0665a90eb195509fe05b8cae822b4b7408a414d80660b0202ec0b7194d003e0078d6d17462e846b9814d1ae2117c6b78d790c12010430e84ab0c96126430782e90cde45fc428866d0f820fc413f805900b905366b9807f08da35bc09e91ef08ca35f43088f92801f003c03c83e7029a37942ef84991c010f9e03c8de3084a3714304810b0966128c6fb82130c96126487581bb2952200c3fd8d9f0b8a4d4c32f8df50e120f5e2f0882880f3011403c42e595ee42d2109cdc51bc6042c6fb83f71ba90536109843f029a37ac18b83d6829b012c300849900ae45fc0dd84a3175e0b942ac84b70bc205348e382768427184421f8213205a48a41f38deb062e385c8ed84dd16410f9e21f860108b20b941f383f780820fd61638fd88427115c1098deb07af385c8ed836f09ba0e5e407876123f9084e26584c108ae10fc32585f323b6084c17283e7008218d2172cdcb05ca3742109c499094615641108217062613ec9bd88090ffa43ac1cb8dc0801f01ac007821286df117c4f442139b16371c25984a3042637c425a824308da133427d91ef205a38142e48e011bfe31cc3f485ad10ee2ddc6d0421380ae371c7008de5093245fa007c4b3094601ac100800f04260f5c25a824308da184426684fb205a17246398b7703ee0fd48ed846514820dbc0e5849924b90dbe520945d06dd0fd66c38de90b5a36721ebc2d11b8a36245de8df70c0e378c0858c5309323b744018d9f0b8a3fd4064421380ae10fc016845907ea1382016c6011bd5003e035800f09460fdc8ed861107ae12d4121807f08da2a7426684fb0c32084c81685c9046e00b42758d9101523734232858e89d7192c24c84eb093211943af8ad104a22142275cd8308ca51721ebd1db1bee37146c48dd5113646941eb43f79ba6370c6c38deb23de1fa46f7400f80d6003c1fb84e188b2476c6c886311b990fde22c8057087e0fd624c917f01490e5e2518559096e17841108217062613ec9bd880910aa198c1cb865e801f37ac8f68dd31b86361c22f89e9058e048c40487950f6a003a1efc4bf1c1d0ede12382cf285a0f7417682eb076d0f7612382cf07e903261c681a918c6308c5bb83df07ba0fdc17580c906d909862f0827d04c220a221dc499032d0f6e01f84e5018644c421d40d587b60f2c06a851f0ea21d2c5a5445d88fa)) (q (ReplayFast.packedGroup 6 0x5de3998a80814b154452982f70b0100ce00c80a5006505460598d32814b054412280a502ed064e0598d34814b080c583849f050202940c9828b816634da0c9c5cb093e0b2430392a70166216469d884f0dba1ccc0c940a58b96152c24f8ed5014a413482886070dba1ccc388903d1cc61d52052d23f139e0292140d0650c960b2430386630166214c69a88071daa0dbc8254203893e2c1c7f18fe50a96080a122c1510b4605dc1228b070072127c98985a300f648d41648607254e02cc42e877d27c605e414885eb0711091624f80cf160e3f941a88551040748fc7ee8ed5056d05de122831f0502018430382c9254e214c05988071a660dbc76a822e82a30a2c0bb8a0d09e20544583836300f648d432582c90e22080c8c08ed7072a1e8a0a8c49f096602445838fe91fc63f9476585d70e2204242a5864b0316138c98a8fcd02a223240ce8f2c82ef091418f828100c20b24774905d10e609247a8839502ed0d8e1cb906c85170a2c2f28a0d09e20d8c1f683d30c96018438882c9246a46041018ed70a3a1e8a1f6c39707a72c1c03d439780c248147784363960e3fa403d8ecb0bae1b7438884e31672502c59b428b848a0a2c18fcb0720bd0a2e32580610c0e0b24774885b02ce078c0bb841d1459091680180611fc108be824806120f5042e2a5923e81bf0b241174033803200cc06f40a589660dbc27f8cd28067003c052810b00660a7c1228cb51bd60a74a3691db10061d8432386dd1c2d091614f84b3012212743258607048a0a741608def084a137c0d3812b058e15242a8854b1a4e44ec6d24245995632cc21284df063d00ce98985e5053e091465a8deb1b4e014c019829d084a125c26f91db0aa20a2c3b5884d00ee047c69680a902f6090429c8646848b0a7c2598091093a192c3038245053a0b040afcdef1b56109426f815e85831b741f64245893a32ac212824485171ff414582c128da37aa145c7fd096602443258245051651b46ce42459956328c26f860b02bd042e00780a50966024476a810b07de0f4c2a582451bee378c24e864b0c0e109426f812a848b172c2a58245072e07241b143ef9daa04e405285e51a5a084c1cbc05706de0e5c4048deb10aa181c2ca43ed89f240f21efccb31bea11dc70743d39bea37a41d2c057072d037e00c80de863f152c0954115a6f204542e140df801e02941d290b909e20a7c06f8cb51b2237ac0298033053a049c24b831f24cd037e14f86110966024424e864b0c0e25e458284cb01be2cd40d3812b0bae15cc65c83e91b290e9600780a5217213c41d283d308da48a41ef84650a450f7e3088deb23da2a646f743d3896602440858df71b12378c109849d0c96181c212826b0256152c24443a5801e015c0168397892e45fa19fc49703e90c1627f880d105e2742052cdcd014a329c19f83050c961274259809108d6370c21284df0693181409543058aa2152c182433f9b06138c0528ca71b9a192c24e84b3012211ac6e184f10c221094291860509960b540958571166902966e6864b093a12cc04880a51daa371402b845f247e02842a883059b964c4c6cc40a59b9a02946e184650641029624e8dc508be02946e140138c9600cc25980910c0e0a74333801325e90bd69c78f9884ef162c239858482d3192c24e84e30966294c2a887930f2e1e6c17a9169222e20d4215842907da13cc2c44019803209dc2b6806b016615b4035921b063615b40358b071f4633f4164808100f2214c0b48f9a84ef00642b6806b009602cc0ff827708ae117c8df84b514aa34ba13bc1ff0c220c142f381af26c6128c259809100162e0c69b830d0c96128416492a710a6215c403883d06de34bc25a86eb1a761b744d2863f263a18642fc827683ff179c0d79363008a04e476a82391a5a0e941ac86d30bfe07fa182c5e7160e343c6188238828b21b4a1180fa803300640a2856d00d62c1c173c0b319b5051600c82e70ada01ac5838145016633f20a2cb070bce0c140da841d231653240a28349016615a469b4305960e0d5c19f42e78ada01ac58382b78166343a0fec4a103f90a162f381b5083a462c11d94c9028a07241bd924f273105a6403836e80330adc0b482e7060a486c2b6806b160e3e8c164808110a6201c1b78f9b16ee006414242e782d20adc2b6806b06ae2c1c7c58fa305ce3aea1abc19f0abe179c2518bf726321af41d984f485cf06241244169856e15b40358169160e39dc19f82e705923bb219fc1e3049201ea0b4cb071d7605a41248fa285cf3b9477684a10c0e1a6215bc56d00d60cfc17382b7060b179c251931926560862173c2b70bce128c73b918b023e283417380611e5a3b2c7ee80c303c60dbc22f8809060a1e5492c8356867f15b4035831b960e3df215bce77056e0b9a182cf2d1d963f741528fe285cf3f946ee8ff0856f01842508ecb1f9a3f740fe8a6706dd0a4e16593e284f701ac0b6800e84df093c2e380b71a1e335c01f8d0f19ae345c1f78ce8849f04a40918cd68437314c89780f282db469c0b642118932516a0cbc46508d633120b6c19727060844810816d199239ec7498e6d006611a41fa416da70608443088aa3204208049b48141149a086c094829d08d6274c9f489d90af6442c4fe86dd0ac20494717816d07b5086e667831b198a0b1c0d34211a706397466093690252) (q (ReplayFast.packedGroup 6 0x128c0d7814500da042c09280bb8e66174436e81fa80db08040518033107e02cc5c1806d1a7602ec676412f81460804035800d045e04bc1ab906320320424774422f845e1284165887305cd03fe04d80a3040201ac019800d004a11bc14882db055a13fc142804d035a0cac79780ff16210a16051820100d6117c88288110f0e0a140a84291801a028c100806b055a028c100806b08be4414404810b045f02cc68f410b90aa3dc4207409b81460804035800d004a064a006d36f0019021e2368063048601fc0df82e5010d003603d809b021612743258201014600cc15590450ada00942598091045e0e1c16d82e307fe0b0427884e303160adc0069371052220c40ce88c90a9d0ade25f904a845f026c085849d0c9608040518033208a0094048822f0a960bac58f82b685d748fc80a42b78b96152c24e82cb02b22fcc41894211dc908be693904b08be27a48b582b68217127410080a3006641140128de90216378a097cf3d1eb20424756409b80f6080405180330556411403584b30942192c097809b070e0b6c17183ff0582003414882eb0abe08ba175c387026e0aac023903109160172160c4bf1dc90a4625f8f4c8137028c100806b094200cc822809b202a0bac91f409b81460804019802505220804051803300d6128409782cb208a0b0443982ab09b20f7458f85fb05c6026c77242eb825e08040518033004a155414882c0845f12fc117429180960aac822804709b20b3c12391b106220eac54d886d163e087c344829100bd0b0610080a3006641147a88c091e9a179c11c8579097d04be10080a3006641140128c5f20ba412c2f38239025e12fa122c497096602443258719099d083e3058f99058e51ea008c5cb0a96138c0c6803d063a20ec0088406801b07543c79291001a1e02066c4e314a60bdc13b4025804a447422b82eb01ae4d9c25280cd0146080404a806b041e463424b842501520914029803528da1fec402877105823acc8d38127204a3cda160c4a5096e12cc04885510faa192416990df04424982122cce3063233ca107c025094a463401280cd0146080404a806b0ada4d9c27884df0ada469c30881dd8e560c6a066c02505d60334252911d08ae035c8c691a726ce014c0518201012a01ac052807a81af4d9c2f281dd0aca066c9f58376814b0294303829d058204947ac834b1de1029624e8fcd1fd23cb476587190bae138c05240cd804a12948d3918d00f6009417580a30402025403584a5096e08842f290df05a634ec1078d1f061a343c2eb80d719d9009610080a3019a012c12282eb00490c6e30289e485d70804051936f05d5098625b8260862b109c21841a78932069a17cc49d0b3103ae87980ea85eb119c2924297858e13ba0abc4b102ad09c625494be8463125c18a40e38316038a0a2d1030289079e22d860e80fb01f411841e1806a14820afc3450699028625480a08257109409540e3893e038a012cb07004a057c05982cf262617942b68d37071209cc69d85d70e221b745ad8451145d057e05982cf0ada13c42f28cdb09c609cc9318d3a804b07840af8151009a12dc2f284a30ab240b40d78c1123222fdc9b1827505423c6c285844b089a079c1ad89df004a0a5c17e82f9047e4f74138415f896e057a0f0c4b702be05441de801d8bca12dc2ac919109460b3c206821704e60c4c00e8507036a02120afc46f237e0542066c01905d607842f284bb059e091c18d8247059e179414f800f0ada12cc04880cd02be109424b84df05ea32d46d3946d0aa2385c13987fb100213742eb87d5105e2cdc2a386492212047c696926085eb003c32581690aa2181424082f51b5505a626f8497084a0d220afc247059e17942b68deb1bde09cc2eb87110dba2d6c8a6916d0e55033614f856d217205a424b80cd086e057c4008cb51b22369c3cc8a5282bf192c24b84b3012210dc40185c50c0a40f40af4169848e0b3c2f284bb1bd632ac0b4831b83ba159454d85c30636121496e90268637103439d41699b0e049c018864b17662edc2b690b9096602446ce87a30aa2036e06d816883c3003c25b85e508de11f444a90c315820c6c02682cf204e488496e82fb08fe16f418881e10d2a144218dc5e5218615b485c84f1160648842eb82e307cd0bae00c904500960bac00c42f5a22a40f2175c2ab096e179402382cf048e136418886890d1e17c408a825524c10a4616791b116fe457a12ac38704d21074155824708e2095414842b7893e192c16591ea85230aac17582ed2976433c02f841f099608f2097c2e3025d0a06271812701b504560ee85650229083e0ee8565153643920ebc1d5071d036e24e8719031a162441888350faa1e5c00880da834f109425980910c960bd200cc245006600640d3831b0502083c0eb84b5093e2c1c7d18fa102163e6a122c033034e0914140c0b3160e33f2122c0190066069c18d84b7041f486c0eb849f00722c1c7d182c9254e214c42e88070efa0dbc7a593e31f363aec0bc846d00c60114107868c83af2c1c7cf41a7806600640078dad1b62125c26f8465008210dc3fd8805100e1dc41b78db3048a3294029829d00ee049c6c08dad0c12119426f8497084a12cc0488dbb0c96069c09581d70a92154489d868c848b36c4304804100fe18646d88321008a06fc14c885084070a1c2d5851b0ea9) (ReplayFast.packedGroup 6 0x2c2065d36f001a37b2064c00d017f02dc69c40b19452490c94740a7816e355a044c00d010b02dc65b408186f2048c6724063896a11b403183c480bb06e49564011a9520efc95d80c703460e4c05f80b0801b004405a800c804706ec05f401b85a20e3489d81a10922427415f801b004500960d48b77004a032c04240258226308a011c2d1018e44ec1e0839103420e34248856705da057491982bf06b2092a00cd0cb0101003600880b3002202540518019001a2c1c7d18cfd008e0aac8228f9b097e0b8c91082cf0651004600880b7001a0044012936900ba008c8d381e100a6028c7d1806b08ce51b440287710c2a01da02ec011016e192c006801100de00949b48141234e12cc051806b0ada12742788089014e049c27180db01920b7c7ed89d502ce06941f4868d182e306402e40c989c6049c2b684f1001a01bc0a08f8b0c16032206dd1a71ef63df416f846704d6070c7ed40a7a6d2469c0068ebb1d723adc26f82df034e03b47ed4089a6d215b4278806f0282469c1cc87190112049c271872b13e1022638c849d1d763adc26f820e80bb049c01884e30c9612cc048855102ea036a012c011001a03bc00880b7001a0044051800f1b6251b440185c51b62181481e8dbe8023029c8d380110146003c0128cb50c0a120440185c5207a32e2008c0110536029a008c0a7208a009405191a7001e125c44d80111b22121c6fb4011814e00948d380a3001e137c3259045234e226c15580470146003c24b856d009612cc04882cf048e136418885fb0d12194c0959027057615242a583fb0022022425b84c700b90386305903c814f0094053936901c24dbc00681410ada13c426f861101fe176408184650c12289a081c611049e346430289ec81ff00342598d0719f2335432585b908ca09ac0b88cfa81c3029c9b48025001a028c035827b09e24dbc0a08ce11a2a048c2728609019318444f640a7804a028c00c80c909be176405380e1194e0a7c0ca8ca3196a069c74c8549227632a2070d1db0c22011405180c9092e137c2b6801908ca065421a87fb100e0dbc07f8df71b8a069c2a480e081ff11b403f81bf160a48f485a40e19b3e44ec10940a7804a028c064856d09e200642ec861109be476c59a84650996148a024c25114f10096024802480670aac02682cf048e510c1db8a9b285a0ee2016c4b7044100960199369004a32ac9b48dc3014600642ec804526d22ee40258deb005a378c031824300fe021c0df86170a160a9c1cf8c551b3a108c6e9406d82de072c5d39432806700cc024d1a71956469c8228de3005b028c0164033801a00942b68033028213c467e8cdb09c6048c308830d13d900ce9b780a30032361c0918dc30ada42e46f5849d1bde00ae0c0864b0e224a3c41c88350b8a1e5c5f7865f04ae0342012c0a3001e09ec9b78d32801b00cc8d380a3040200cc04a806b00da172c2a58049005600349b3856d09e2137c2528025014e12d420180e108ce00d412081671e8503863088d191ac618243998b40814f172c2a584df014e119c01a83af04823bdc0b3818d013e0b7c05440a799c60cfc6a1406d809200ac0518201006602540359367094a00340128d5b1e1a51b4400879914a629647b940498066469c006803326ce028c100809500d615b427884df094a4634308856d03b900ae00680a3040200cc04a806b26ce12940128043255a4fc486983c302ce0124054806d00560b5c8bb8831100e472c2e5854b1fe23bdc7af80e104a501b67868f7308ca0c62024d2ad02ce125c26f842509660244325930f1a4e0a5c1228551234e3cd2019c00d014a003407f849709be01240368201014600cc21280250966024465a8e0f08ce014c01a946d0a96172c3fd83310efe43342a78649059e091c15d82bf05c60e0c70b80a702ae1c540e48da7292202a207fc00d0402028c03580a581462c1a04dc047010d01260368201014600cc0068025208a2c1c03583171c1e37dc2b6833f111e0122036c0a304020034030806b0ada01b432580250966024414f81690a9616d430288030b8a40f4709406d801a12643258201014600cc2128025096602448228061113601ac2b680110a96153c40a87fb1016472c1b940119bea16d402b90f0801b009410080a3001a01b404a84a526ce01ac0088d3720ca3bb40eb8a591ea90046036800d234e1844008801383624d62008d1a70146080404a806b093a4d9c01280910022026c2a580a503363f6c16180ff0b8e0494388801281ff078424e864b0966024438c828100263b2a052c091004a4d9c0518201012a01ac8d3801100a611ac052409b8ada13c47f18d271dd6102c2718127063a27b456c8ad4802312743258d351a3e336c6878719002101b6006806d051637aa04bd2351a4d01b6036800d004a026c0c980b3012d02ee37e87270d7a1aec28240978b96127469d87110e661b743aa8899106621548d7809717dd026e036849d0c9608040518033001a009425980911bd20a7c2a585cb01360b6c6f782730e221ccc36e87551132204c4d99153136d026e0128de90b96152c24e856d0c9612cc04881031bde1cac39986dd0eaa22644098999099625b2036c09b014608040358033001a03fc25a806d05b609cc0a880250bce128c05980bb1a7501b607f809b01460804035800d025e054425a80250bce))))) (q (q (q (ReplayFast.packedGroup 6 0x125c789900f0152063418e82f526de358200ec01b000611949b3801509e2007400d8003001a469c009808d00ee1cac02940778036004c8d3800d1e123b4ca438ee080a700d4029801b0026469c00683fd024e20143b88077053a171c80283191456066c79c408d9aae339468d85b91a5500769b78002802b0444001c003002a00340524015803a0034053904f003602348308c69002a117c06f809d20ce0d0439540df801a023400e8eef01124184001818b09e2029c827906b0942005400d83a120ce1794837940b24c5029e046800d003a000c00d8ed51dde022483584a120c241147f380df20dd0236001800d011a02960528112811b006c73b800d003a413c051857d18d2179c00180150472023483384b70ab217fc1508275226e06d41a983b30a210236006845f1dde128c00d85e7054a4a247ab880d263220bc26d80ed20dd00760528003802a006c0068ded17aa385400e8e0b011a029c6fc80031c22179409e408d801a007470a80150036023409ece0b1bda3864a05914d0dba175c3028b4e814f37b470584df1daa11b42788e1928164eea046c5e5014d00760068e15002a003400d85e71bda12645eb8709003a37e422c815d0472364c0fa8aab1c221fec25b85590b060a8200ec00d0036128c6f68499084a2f4c73b8cb7053e3864029860521ea1b7440187fb0b8a1d8432f86470c920a749118dcf003a36a200ac14d002a054403d81570119027600d800d0b96152c447809d091a3d5a046c00d20de1b7404690610e22175c5ad813d21f6442c5ab8b510c5e29fa046c00d209e117c8378c690036128c0ac8eef0b3606bc11c942322e611bc046906682b3003400d84a317a23d5c22f906f054a419c25b8559105206d480f83330409055e03d800d02ae418483786dd0e22175c5ad813d016601fc69c41578036003473b811282a3029400ac14d001a37b470a815102ae382a001c45900ae126400680150005055e70c86dd02ad054600681511c2a05640aec00d196e37e46f6846f21ea40b43fd83ad1c21056600681511bf237b40a6801b001a128c5e88da908b2015c2568e1509322f5c11c8e191b261b74302803f03ea2aac0618e110ff620044148509100e1e640b39423043e14ac5a74151801a37b4232800d1c2a37b40a6800d1c321b740a88e0b02af137c38885d71672508c5ad4151801a006c70c86dd0c0a1264212804b09462f4473b8da9196e014c87a88030ff61d84323829d1b9e00760a8801d1c2105463bf84b103aa48c49a9414d803600340a685e70bca132c0a880a520c201ec837904f0e220034837845f0dba2cac05992291a7105460068e0b1bda38547088e191bf21c44118414d8036179400d85e700360034051814d014e2c1c089414d9daa41140a68b071dde4184835906708f23f9a0a6ce0b1bda38547088e191b2642e46e78c53106e0a1a089c0b31a71029e6f68cb708ce382c6f68cb71c2a384470c84df006a044a021c043255a029c1199038827f138c2028a52825f15440bd92188257138c2c8411b89c6104a089c711067104468dc801a800707d400140a188f60282046c5d10119042e877815882070a5c69340a18e224702001c4df0932006c10080910a9610bc118929d0142223c8e584ff00061c6438b870d0322193440484d30f62206a077c1ad2699036e0d68502803703bc00d80db001a3ef47e38fa509be18149b78d09234e4da430884f102820de44f640ff808a11b412180a702222de206dc0ef2226003400d8fa51f8e006c0068ec5007e03fc07781031a12014c1bc91a71f0e036c7e54103894e12dc2ac82170c924fc481682c308ae43e207fc0ef2226006c0068fc31d8a3f1c006801b01de12640fa8fad01fa342423391a720423e1c1b88f9681fb4ab40dc81d281df003400d8dbd014a3e92076c45f1519032e2af8216817f090c11b807e814f11b492b408989c613948304085a206508c07e4081894609f428a83d6808317842ac91c91e35006e00d800d010a129c04085592706469c9b49021149a12dc816821708ae09843248167017e003402081cf0196126430282c701123b82020c00d0196126430280890ebe01047694081810a006c0068081270602fa040c0850036003405180a7234e4da48108a4d010205040fb826f01da02dc6b040ed8c16469c0068611016e272c0e58cf4814f129c00692f310de444c81092ed02ce0eec23280a701973c4c76e8f74814f003423284990c0a02240068ef91e1e10b47694089824613941ed825f1e920c7479c4085803602d40068e15014e37b40068085001a38540658d930bc2011403c8e1908ca18142ee86dd0112377c38985291b9e0aac08d4089837602240a28611169d032e24c800d09ca048c70c8465019328443ee40a7801a37b40068e110146126405b8cb708ca18140538d9300f237e419791050a9215544048da90ffa50f421940a7801a02dc65b85d303ea51740628df881130aac1c2401b819202d40068089019602d4064808926de02d4064800d014638540538465032a36a470a84df0bb2120440090ed027e006c6ef40a7801a364c23285d904c61c4470c40898112003405340898112003405b84df1ac2469c9b48d1b028213c467280810b72086c0c08d2b19ea06944e240db88d60532065d36f1c15032606480b5019502c627181810246) (ReplayFast.packedGroup 6 0x22440185c501c23db202bc5630dfe085a021c18703023b62013c0030122034402184ad00ae02740b480271f39027602b84ad008a000c04880ff009202fc22b8463223a34c482a92ad02ce06c404e9016817f011402b849d000642b4404885502e21c6405f887682e3192c8fd8665058644841a740ff808a4d9c02b84ad087e1294001809108b6009c08080ff255a434c0d88f6b063240ba07fc04526ce0404273856d09e218142378b05234e1842013c45b004e30fa021c0d1008a1294001817126ce010c83b8ef3208e192c30282d523d21c6416190230362027a021c04500864d9c2b68003234e004c43b872b032603fc69885b919bd064e2b684f1008a469c3088003069e1c6459f81931fbe0b1c14e8abf06022a1a0c9c49d00da139c080417181a201142b6800302d23ea47ce84b30c9618140c98ebf03a60b541d3946304d605c20c9d369008903fe68980431fd50346022856d00063ed49b384f10736415c8d380130c222e54395909720862cfa05fc0130089027630e854b093a192c38c8e7101e220c440488610b0e27ec224408d8b9a0af2043d1a7008901b6046911521e9011e3ea8813112e21840684045800600140368dff0a96380c700864b0ada027465780471b8e37940d381930ab637c40228086808f0014001809d195e380c700806d1bfe152c3258247008e02fc6f881931bc901b600180051bca000c00281a11b8e001400181991b16380403681951b6a2f045df81a90a9215442b78da1227607bc6eb8e99016e32bc07f889a835300140018e011c061094259864b093a02443ea885301c238120d0c003000a06646c581951b6a0a6c13f4163893a154496a836680db000c00281951b6a380c700849d1c0a1c44036928f10721714046406d800600140cc8d8b1c063804325849d032a36d42598e050bb601b46d080c7084a1c4404893150a92059c0c38163071a375a04ec003000a065404e4199800a000c7018e010c96181416a87111c09065600280031c0612cc700864b093a02446f284250332179430281950faa15442298da109ce40741f5851d1bad065600180051c02379430281951c05066600180051bfe00140018e031c02192c259849d01223794212854b102620242a687fb21ea181419d8caf203a37c476a8d8a832b214c81e8e048327109c2598091092e4bc419d41618c96482a068c66d0c561d5205ac1e70cdd023630291fa8113182c80e405f89ce004c8d3805f01523d242e388490aa205d4274405f89ce0c640c68f75052e3ce2019c45b0676009e2ba8808801b066c9c082fe800b0014006401180c23582002c0050006425402480612809001600280891daa0044025800318ba411c0198fdf004e115c4f4880910aa415c250864b05920d3c331402798ba012c0198fdf007204e4022805f171631540ff80268113004400180d0800b004400280031dcd004605a80110296126c0258005000602246108ebf00663e0415c8fa900f24fcc0ac8fb48113018400180a301123b540b04089800a000c03b4011903a004400180b51f52018483a40118022168c0028003010e011404440118936012c0028003014641140468eff1ece01fc022801103250236236849b000640b40468ed503250236002808c832741140318f691e6206469f981588203000c78140b38a962212012cd031a160cb467d400d800602cc6988003016600346a64005816a001400180251f02064400290450201009600280cf0006028c60f8fb71f3a18247da864b0592324c8e291e927de3e3c0128fb08323001405a80031f52028c6ee8f9c831f139c80e883704ed05a60018fb682bb46dc00540058166001208fc59f1a4d01fe847806120a9009e82b9053246a21da002c027000a0122013c0050006415c0138005000634c4001807f08da411c02b90ad0c3a243c40482e30eea07f443b841d05a20e1c1838fdf0c220d3c87f82c9157501fe001807e804f00140018457004e130c03fc07f0bf613641a7407f8006130c024905b021221dc62e84a1009600dc03f9053031600647ef804704a901fe168905b18ba033c2f3902d237e06d410c90552422473c0f18733043e28da024c00320b1009e00280031a610016001800500c23532002c0a303be012491482ab0532018406780030146425c7fd8b950c2237740029075015201fc73b841d216a13c401386810d1e2cf457587270e9e2cfa024c0610006028c0248e7702c10126030815d0116047c00190890316033c01384f10146377483a90451ff62e5430887cf00922e320aec0a303bd001624d8609058a00120acc0390031042e0c7810a80330b2430380190131055e233819882a344bc529414d8aaa0c5209ec49f011e10949c7946c8237176427b4113824e11841828c468217042c14940f3830203cc17b8706822306949564101800602d40598d0081db061410a40df884a125c91b40d79cce28fa068c0b51f39029e05c8fb4814b02e47e0409d816e36d2006c06100060032046c003011302d403bcf0100c23afa00ec0031df9006e02181d2802b05fc144400d816a3402001c01b001a000c00e906b26ce3bbc9b7801520c2022424e93671dde34e409391a700263f9c80f8719031a0c740688797106a046c2c490670aa2035c7ab4053a6de028c080401d802a000c00d800d003a42849b391a70026)) (q (ReplayFast.packedGroup 6 0x3de01e8057014203dc0ba91a7025609120bad1a7014203dc02b849d048a0b642e3812f8e3201b2095c25502de154497e823081ef469c11b403d81ee00f49b48276807b03dc01e91a701fd00f607b821900ae00f42dc82d9038503de0e8803d80ae02840a8817501ee1c648d3803d046e09140978230807b015c050815102ea03dc38c9367007a043c0fa812f03cd00f602b815102ea03dc0bd8719093a16e401e812b037105d602b81510aa208649b491a704ee03fc0ba84e709d207f6388822081ef015c05093670026072c125827501ee21da0a8c68d02a2469c009825504d616e413041518d1a4d9c13d40f782a20ff202bd369234e015c810801305b2034c07b827d037e0a6410d81fe80af469c9b4809500d6015c01980d301ee07fc129827d08ce309202bc09500ad07860b68261067a064a050d3f105860eec037864b00b600cc9b480a103c24f5c8f4849d04a209d40f384590e320524a3d843483c3127495693f1037207d40f081cb05c204440d8824504c2022410c41e189c61274956816727e20b0c25287190cce216487682f90b1217642a8821921a60982050d3f105ba0afa02dc0950ada015a02cc81f112d002610780090512078424e821303fa181424084df100620042e290ed014253b2007d42328161422004c56d001e0852003c4ff0952116426f85cb0a96125c3fd8801100e207c41790ed2512110c13885ab0a7a14fc2c080070012016402d83f30dde1a7c1b59421102e1f642f6867a8003152c0008240832f03fc8eb80d08007000c0cb41db8006076a169c00306b90b46001836084bb000c12e42c180060dd215fc00315450af600191f68577000c8f041498006052215cc00317e10ade0018bea855b000c72042a78006333a152c00319a10a860018e9a8533000c71d429380063a22148c0031d010a2e0018e508513000c6ba428780062fa2142c00317cd0a060018e2e84ff000c715427d800638a213dc0031c3509de0018e1c84eb000c710427380063a2a137c0031ce909ae0018e3484c3000c71b425f800638fa12bc003197909560018e3284a7000c737425180063892127c0031d0d092e0018cc2848b000c72c423780063302118c0031cb908be0018cbe8443000c72a421f8006392a10cc0031c8d08560018d7a8427000c6be420f800635ca104c0031c7907fe0018e8e83fb000c6b741f58006388a0f7c0031c59079e0018e2683c3000c6bc41df80063a8a0eec0031d55075e0018e5283ab000c74a41d380063a720e7c0031cd5072e0018e688387000c72241bf800639320dcc0031cf506a60018e84834f000c74141a1800633120ccc0031d2106560018e4e8327000c73f418980063a820b8c0031d4905b60018e7882d3000c724414b80063a3209ac0031d4d043e0018cba8203000c73240ff8006390a07bc0031cbd03860018e9281bb000c75440d780063322069c0031cf903460018e60817f000c74b40b780062fea051c00317c902760018bf88123000c5fa40898bb2048c01e84e309ed021e39984af0baa222a01bc1fd0ee6201c3bd88690b8a00dc0c482cb0942117c047864b0cde12ac30e8f711ce24a9c58b9297230219b437884d10bfa180c1f8873680a7007c00b80f68093023c24e8099095213fc24e85cb0a961dcc3bc881f284243b413885ab0c9a193c92282830b0e0fcc09a9330808b000c3258e710faa109473c4033800600cc9a2835f1cfa11940018033268a39f49b7800b1ae900ce6aa80331a66000c6658d3f00ce111c6584033800648946654027907e21845ef93d502c100762658b14802b00cc10b400588b60ba485640038112009c0028003013a005404880dd016d005600a80870139005604e84a7002a0224001909126d240848d3810110ee011413090990366181c3f48fb6802b00549b4809c802b027405f8a4d002a40848d3801d0112009c0028003014621dc13d804502fe3dac84c831d058e4e943f282f0802b027405f9021234e014c2d18089014607dc06980150c92192c7c38f971f960b1c38990df05a6035a00ac05301a6027405f9021003a01240448499084a12c400180151f1d012605f8027000a028c13d804880a702fc029809c817f024404e8089004e000c05bc0b7211635249f8801b058641c47c49052802b1a3400a926e813b009c00280030146003c701401d804e00740138005014609ec0804091804e000c8458027000a028c0354089804e001400180a3211209ec84a4087804e0014051805782da01aa022c027000a000c0518ff704f63ff2021c61d1a8100ce18980570b79009e0229369004e010c0198003016e353a021c033010e011400192ad0086022443b8ffd1e0601242dc90948113000c0d28f6a8087011495693f1004e08042b6814b214d00ce0138201008a15b4019814b26d2022402192ac81130114019802726d2072c0b784b3010e000c048849d0c96445c05b87fb1a62344c0448cde8123009c001820880874f5c0e04033804e000c04e80330412000c0438ffb008a0eec83a83a520ad00ce2598087008a000c0488043017e0eec7f580331fbd02fe0018087021e009a021c04500060b6443b82c70e32000c013804526d2010c043856d0e5602fc773860b05a6184455f40bf858e1c6424e85b9063a416c527945e813b021c02280031e623da49b48eb11e9e) (q (ReplayFast.packedGroup 6 0x12e4048d40d21b5022e25c821680bf1ccc0e04015888e0682006c46701c100060068577000202440d08008800312dc2f2808b099a115c00a856d0aee079408a80e300124d9c9eb84f10e56017c015800101c20e6c1d180a880bf4d9c0f7805f034d038e04584b70bca079408a84cd08ae00542bb849f001603340d3816d04c212ac19b408b802a15dc2528009019a0184045803d01c5022e2bb84a50012003404880cd00c217948c98495002a4c4c1a081db0116097401c8019034d022e09c82ab098e022a071c577002a003425280090122033403081b9026e12142b681f509e24884271818b04ba184415f82c9167e038c5588a2507aa072a066c3d301c10246153808180c2009a006c081002a15dc1008091001212949b3800d019a054410440cd8ada0394015814b01ba0384054827f0e2a0332072c56d026a075413781ef093a0aec15e802c812315dc52b802f002a02040e58291246a069a040c5770026002452b8577010205b400a85e5083a124c13085510522004c004849f011e33340d340818aee004c00480150bca1074249826102f20a4415b81b9093e012c0d38159048a091c62a853b03ea00b401ec711035100b62a8813e802b07cc048803d009600b404885e5094612dc2ac80150aee039404081b500c204240d4402d8bca128c25b8559002a00b42bb82b901c2039413f80810522067c0da84e5041206340ab82a71cee081a084c1f50212072a01ec5770079024625b84a30ab2085c32485e5002a15dc0ee813501220394102800903660202103c51100820d4c39d42058aee07bc102826f036a02020f9c57703a60a8401580090aee0184069418d876613520c3c49d199903362eb80cc829702a41508187031a0a2c9b3827e816f181c304906c816b172c1ce40a181423c4405a8d5f016e40340f98fc50296384c103909308d641a424d83e90105081e0508f1102e2062c0f1872f213d07ce05a8d5f0172384c0a5c44702e102de05b91a71c2502de05a8d5f02e2323c05c807d1f8902d69a28170814305c40509081215202dc6af91ad05c641a405a90aa816f4da470990932152401c83440a1a15202849b38e1300c241a2050c1711f8a09e46af93690172384a04ec0b900110006236814b095606a422b80a1001202fc04e80b7092e00040b885e5022a0ab419b80dc8143028406e400189be172c00380011dc600220f2c4b526d50686153802b054904b60f28ca3088e095a07dc06910fe4ecc37a8119040d03d6912846e815b17840078b5481131ccc1174027804e34e2029c41b097206b40998325047e03ec0299109015a4e74a414087897246fa013c1a1004e48940434027834215dc01340879a5e12ac21381a1004e021c0448ced012634ec69b864b042a058c7a28032811340dc96e812c810f068425c80270bca4b8c0434027834212e486d8089042a009c69a81a1097201a469780f5052a100c69d87330baa070630e8b5881eb172469a8d3b0e6606840348d2f097208bc69840899a6e009c69a81a1097202249c484031a76115c02380330e5e33b4049855501ea12846558a49232903d6399864b034212e407a8fd70ba234c207ac1a100a201a493e40478e66192c257856d0a9612742e68711133a267c5af8047229a2d4a044c64b1a6a12bc0d084b90b92179c69881cf1a7600cc399854b093a3f5c00b802100d20eac697842709fe263c10940279a6a068425c8495094a128c6558d370066023c2a580891a5e03c469880271a75022691281a0810f172410a81a119da021c01985e11a6a34ec69884af0e665194420880b162e48946974087810e32ac10a80f51a7633b40b581a10972022441881c1095634bc034928110fe16dc2d9845527664cec2628fee838306846768551093e024c69b864b1ce2445ca468d2e820b07cc9db408999da15440828d36810f33b410a808700664da46988ced042a05bc66d814109e2138c09189c50382298c6878d37093a0222043c5e1222634d469d808719b508de2d785b10a9213ec2108c64845f12bc27f861d162e203c4068869108616ac2d8847b03924c3433a4215842a489411742159a0200946828cff1a12341c11784b9113a2c5c171880d015e210c0e48bdf1a15009667e8d09042a32940128d031a0e40b422b8066842b111c1174007800e1f9a012c49f045e341c012821502b233e411b8cfd045e019c34b8457155a33fa11bc22f0437121467b40259a0a152c2b684a10c96023c11784b91a161ccc2e68fd7004201a467f942110620a0c0128e5b01d908560b380ed23321462109d2870b55073e25c8e72821f09440e78293021e09ca107c08f19990836015818883a3369c7078cb51c2e38546fb84391c0106065ed8bcb177a2a5c5b8417b995202a46ef8dd5190a374a0bac1a7057e4a9a097ce77034104ae9b481f481ef072c693826b10ee474c0e7403d840201aa015d369005607d401580f7007a015c24e812b05b2098404481b88257043c01581ca821f00f402b80f700560604163831d0352293c5f7402ba6d203dc01e80570142182c015810f0b72083412582d904ad00ae07b803d00ae127409582d9025e048427385b900560492097c12b05b24da402b849d025e09d2095c0f70c164da401e8057025605bc2a8820d25fa079a095d36901ee00f402b849d04f60484273802b0559) (ReplayFast.packedGroup 6 0x7d410c81a7052200ac00480350522069c01580090942028c1438005037204bc0b6889d006e2c5c17181cb10120e1c42a8245059205d200cc019006202040f3409b94ae0022040c05b160e002202dc27f005607ba00cc031002215b400c80050102016c05c800900ae08342418a4d0411016e04080050ada027402b80e0803301bc01882010022006400480fd2042016c087813503be0c2c1694019806205f400c403f89ca048c0644019807e002c066849b08ca07541608019208a08c2018c291013600240fa8011032608040dc85d3024603e40028141006205fc81081ca806300c45268193040209840fb83d901864b7c4de89c90f5243340de85930f2e1ecc0e589cd01b20ec411140f984024bb495680fd04c2059c92d816c813707d4008819302fa069c12482450372048c009809b02da13fc58b845f101a20bc2a281a8802303e407f810103ea05f40d380a3050e0a1405a85e10ab212dc00084a30372048c816846d02da033400781a9049200dc2ee86dd048a072c4fc82690022050a080c0f90012016c0d340ff81f2168c06040f981f2057400440f9800203e4145802b03ad03e60ae8009016a4bb402d902d08ae075409a81ef0422097a06fc21903c2072a06bc06f0065030610c8001032502ee004803580de004e00280b5001a00b400984b5006a128c05c8a57019a08640c981b90352179c39985d10dba02ec0fd81cb28164cf43898b5e806b00d41504013800a004c52b816c8177462c0da841d220608ec5538b5c8027001401680b501ae02ec05a818901c200b400280c1079a11ec00940c183121ccc06e40bb805a0014572880f10d219bc171846308ee32143b0880910aa187405c80b501762a5c0d440bb833203040b886dd1ee2191428680ba81af02e40ca828b02d22a5c11040b5801a00b40028001016a002405c8a57043102d602b805b054100d6069900703fd003605a8035000a003400487a5032600140068009006a1e940008219000a003404e40c181a2000407f40bb9a4e00040e140b5805a00d40068009000a02d4257854b0372172c05d877b0ee61de4422881f21da06a43888733040502ee2a5802f0372172c08581cb0c960adc2b684af0172086406b80bb048a0b249f1817929d2098205dc1ad083a0b6c19580c10176530a06bc1b90b96127c047856d09e207d40c584e3024e4c3c4648975046622aa05ac4af0a96192c05c813d00a3018410f4035801a00240028a570521004e08e80dc801b0034252911b005a0034015829104fe139c00280350ada0384278812708ce004c145814128d1004e015856d00020834013801302950036016802b000a014405480b526ce066c13f82090522003418c40b5805a00ac05a936904fd02d6016802b0522139c14580050242033c2b680e1028213c42ec810d099627aa028c02b036e06c40d2827f04120384015828b01e60a42016c00500a2002409a808103a612740ea80df0062138c09380b5005a09bc0d881a503ae046c12f402d82ce04d424e8719005a097c0cd81d70bb2082c06b40b580a2002404080b503a5037e028800926d207ba06bd1a7020102d609a9369234e4d640f7810104de16e40d3408183aa001404081ef006201440048135024e469c8108a4d020209bc12f831d018605cc06c879910020ff40d3408180a201669b4800880a3075458381a6808702e4002403b83b2123a013c54b0169007600e8d10804b1ccc4fb40158a9612bc32584a1011e109401d80df28ee2df43be87fb0132197421e4011868e0d4c1aa826d0519001600280151aaa00447a28005054e00446b08d431ac612e46ad8d4d0ba2022200ac005054e010c6ad8001004a00546a1887f288e35340e48cf3004e11940aa401580a220243fe8005002a32d46a687e7004d01460028d4d08be0a9c25c8d61215a014486d40498972436c01082ef015e022c0ad9436808700145c98b8f002a32d40088d43004e001c6a64011800a4894153400581ae48940088033000a010c02c808101f22e6c5cb8d4505a20b2401c80491a9d020600a8cb701ae06141c4818b042a2e740758ce480b303e402c81850102085207cc043002a32da02cc0050a96127402180d7011e33dc3248b9d1a8a01f4a108215106203e46b24005808600146ae404381ae004425c815f000a00cc31380591a82010c6af8711025a357c6a5845f0dba0452096cd4b1abe1c442eb86dd099603c65ab940b16a9016606b8011097200cc00a8059195a32bc2e58089197101660788d3d01ae12e491c80110066172c07884af0392351c38887330dba02cc02c875481e3023c00880330a9612740788861101212bc3258b170c3a19b43998d508023035c17780d7002a4a040088cb71a8a1a5c013401181ae004410a9281000a04b425c8015196632e465685d5011232ba008c0d7000a005494090c5010e014422b80110c9602046598cb9195a12bc399861d056a42b2008c015196e004401341398e6612bc25c806910fe4a040e482e3046e21940b040d7802a002406b8026800b009c00a80050012035e58380d6800b0014912812d8212009a002c4b7002a32dc09690db244a01446568005004d04b600a8cb90066005465b864b0002009425b82ef244a02bc65681ed084e12ac09681378126058a08acb2528162c9a084ca5500cd0396232924081c7)))) (q (q (ReplayFast.packedGroup 6 0x71c2358a15142e145c50c401180064894001800d0142005425c815f0c4e0964008802300520804223802c8053000c12c80291bf606ac7d740298006028401481ab03b2385c05782e3113900a605084ff0bd23efc2e58abc8047000c00a800d014200449a28005011e02e401180371f7e3f2424e80288047000c9a28005005e12e40af8627002a012c02c805118f241f48418faf06b648d49ab80eb083e049400f801700423bec01d819d0a1e099c0c584cb22062802008c003268a00148528c9d210a044c78b80eb26d2004200ac0030972057c9a280050e5e128c52680cb1fe6008c0158057002a00460088e18802b000c00680a1149a1cbc25c8259002a00b66fd8dbf09fe187458884cb17b90056001800d0972096405084a3019619243979345000a023c00a8fc91f5e128427f861d079a0c5458885a514050076399846109fe0072015c003004612e4526872f001a00ac9da802d1c1e3854044803fa44a37da016c003268a001401680b91f8d00b60019345000a029400193b509724d140028089017248947d5402b800600ac25c815f0946032c7f98a4d0e5e4d14002846b007e010c05c802c8087000c9a28005200e174425c80890172018c7cd403f80061b749a2800508d6174425184b901961924526872f007e022402180631bc5010e0018733268a0014a62860521ea0b0c40188690ec221140b0864706ca1d6201fc003268a0014235802d1bda04a424c860521ea00fc40188011b261714417865f020e1c248e6402b800612e40af84a301963fcc526872f001a00ac7088003094612e42af8a4d0e5e003402c9345000a11ac0158db91bd21264642803f00da37d46c7870900d2068c80084548057000c9a28005200e010a011c0030972057c25180cb1fe62934397800d268a0014015802300de01ac6ff87a520a901be0019345000a380c3d2905880d7000c9a28005152e01bc3d28db500d637c2037c003268a3e74823806b8baa018e09c90f680bb02e47d4402b80064d14015405b80064d14002904b200e37d2012c129017237dc0128e14805b00b46de402380463ed202cc00300ca07a4055402589fe009202bd2250005014600184b905e607ac057404581723e72021c0b91f4100f605c8f9e807300bc11a4037a6ca000a01acad70c0a18248014033806602dc80840338c0a181c7f440198006129400c403185b610641918ecd229a0f82016cfa500ce3f1a015c0051f7202e470240238172380200dc447000500668d58a09013d00560018013a68a010a008c0b91f9500369728002801713940ab40098f4a3eea001c00d000607fc07081b900160024009801100ce01e41604013801a000c0dc800b0012295c002400b804607fa001c00d0022000c0098465002a06fc9b3800a802b004c2328015001601740084015802600540024013800600340698219003200449b38012803300442f382b70471000e00680110032119422f800301a601e40b6401980360062005c00b0011008e88980108037004400580588033003400880d3050a0a4400c801b0046072a00dc011019e04ac00482cb0bc2003c0d485dd0dba102455c830315e9006600880cf0256002400680d3040200640e581830036037c03c804280370a44250800d01a6128c008855f077e031c0d188752066069c6138a83022e0564122814704b6475410e84b5051e21b41268a048033064c00880cf0256002400680d3040206ec05c8005006200641df887508820e440d387390352046415f86110e662d2200cc193040209841ec81f702d6496c4ff846d02d9003600880590ada127c00c80e1001a006c12786970371006e0ea80111daa41140318191046100660068019019a0184100849f011e004476a80c102da152c20a81a68033033400c8b070432010c14d801080332c1c10c849f048a00e4164818501321dec2e28174802b00449b4809a8023005405a80190022035a00cc015016a00540008019003600b4015828b00f611942ec8262805700642718033002a168c01580c103521764091928f01621b7441a845f105a05b40628540805700540008019005a00cc01585d70c0a063a015c22100561764072402d805a00dc24b80f3006a1c4415982ad022211940338008806b0374232803e8037006400a8035003500de01e8290806b038438880be805b07f4145401b8066000400d828b04320b34302847b05a9006e00d81b90c0a0382015c0dd0c0a06a200dc0330036176c06e81a905aa11ec166401b8066063c0dc4019802a000413b827f050207d430287110bb6006407281e68033059c0c2802c802b004400a802b0292006401a8009006e01142528051000a006c8d393d700ae0afc869901d01ee2004876917703120a5c0684057a34e4f5c15f901d100243b48bb819702060622028c06f00190116019800c806f00d402d8008806b00ac58380148033004400c402b802200ac00c403382ce062c016d2ad001100ae00a819303ea152c0d3800d095e00ac004808f093e062c5f9937110620a44164802d008900c627d84ff048605b200ac011002a00660198019017500560cc801503cd00ae0158290805b411412240158372075407084e7005600240c580148033074c02b82a08027004c0044011802200642b68031001201ac0168a9303ad00c6583805101c1004600c80110326) (ReplayFast.packedGroup 6 0x137c1ce921924ea04cc3fd83690b92014c866823d015207241d481528047000c25c815f00d2007c100856d00964d14002800f005e009c03b8c7d24ea014c43b886b1ff60b14041401f80064d1423480048033000c000800f268a0014005927b00fe115c5a293b310fe425484b84fb039212bc0464013801e419c34b907e8023000c009800f8006111c0018019002212e40af9345000a385400f84a31c2e13740118001020a17840b28559001e36ec7f9826d0252177442380ad0cd60bbc5664023800600440069345244a074200fc0111c12000c0088e1500324d140028deb28da1fec4038ae5007d006600184470022380200bc84703f601c4885940b0791004600182ef00060044034804b000212e40af9345000a4314940801f002e01940368019005a0c04864803700d600ac93a89df0822184403991ef00460b1c0bd80ef0092059c0da807500f21c442e6803a809308fc1f084cb0bce0c2422e838b1609006600184b9015e4a040088069009600040af9345083e089c93a801900d500b600183070586111c015c00300da4a040089345000a020411f8167005a128c8c5817b0056000c9a280050022000401b84990e260122016c003268a00140089281000200dc24c807500f21c440168605112102060019345000a00440008037093213242f3807500f21c44024c049005901e60088001008d01b600184b9015e4a048628011000201a439f804b02be4d14002822d044a08ac00c8037093201ac93a837f281a11748df80e900ea0f8c8c18743005901ae0c08bd680d3000c25c852680a3038c001402d9bd201b4708401b800612e400681f921890046001801b268a001400884a3005a01e40288069006e01260018499084a4d1400290f50ff601ac324804880d3014403c801b001a36ac70c8dbf1bf615540e682651c0901460018079005a0044251804b003612e40af800d00d221fc94086f5078e018c1719265215e18647f9808b0a9201446d58e191bde024c32584af084a12643eb40518006004425184b902be00b40068069078e21fc02580630dea49948578ff301164ecc26586eb270a4a0423a805100f2100c00d80810ba217546da408180064ecc251934502720f2c037858d103101e6001802d0096006c25c815f001a4d140028bcb1b72028403c806910fe4a0437a806308ea1bac8f38dff24ca04a42ee85bb276501e6001801b005a38449a280051bea32146f4406b800600349a2800500d6367c54b8da880d71944a4a8df8805b000c00880e3205900460019225000612e4035810503e2012c00d9345000a01e47058df3178e192c23b80111b920b8c4ef802d059e0c1a03cc003003601d4388849d097201ac08281f1009600349a2800500f22ea46cf8da908ee118c572861d0c963664404878513be2154171802d055e517a03cc00500f236f41b388350ffe43d46f640798aa2024c388849d000a33340368de280eb000c0069345000a36ac70c8e0d249237ea035c003003600349a2800500f23474040806b00ea026c6d58e191c1a024c2aa81868137000c2548427003600349a28005152e36a46de81371c1501ae001804b0972057c006806910fe4a0437a83c700c649949d990af098e01aa040c003268a00140508e111c0e1274388806d1bd101e6001801b268a026c03c9225004501e600184b90036026c04084c70806132c9a28005053a01e404e8db71b7e36f42e68176813b000c25c800d0036026c04084c70806132c9a28005053a181c03c809d1c3211dc9128074813b175453d910122b243ec1e7409b8006006c25c800d268a00146e58dcf1b3236b46e88dc900e6192c39985550b9e0ed2040c00300f2006c9a280050c0e0a74308829f14e101e600184b902be00349a282fb0562018c05740759b3e36cc6f98df9039a05bc24e864b095e445c41882831bf501ce6e58dcf1ba22a5c6e2406b80064cec2fa856b0115018e1a392b680bf000c3258069097a1ccc2e88fd680a30144001404780064d14002804700b21e947058c851be500de6f480371bdd0166824905d152e4182015c02b1bdd00b6181802c80ab000c9a2800520321e946ec405185fa4a02023c003268a001483187a51c19010e50d8073138d00ee001849d268a00143d2860500da063c6c94039938601cc03a89be806f378c54b8dec805b000c25c815f05fa0db48ee90c48053000c24e9345000a02842a580290f4a00ae6fd8c851c3100a66f79051041e41ba011c3df1c2100862e5854b007100560019345000a3f047d090071b71003601b800c8023118c961400d80064894001800d002a17a400884b902be4d1400286270042028484b90991f72423483c85cf0a96127402a84630c3a264c7ca4021800612e40af8627001a00542f48011268a00140109087211e3ecc84890730e22468c23b861d1ff203c48d380b923cd008600184b902be189c00680150bd20044028873f00423ed484a90752346017a010c00d002a17a400880510e7e008483b804720e100860019345000a003400880150bd22a5c8458fb70b9a1c44010872b05b202e4701402180064d14002846308de2c6a008c00309720144006805704b2004400a873f268a111c17790db015e007c00b802103b2396c2f4872b004611bc00184b921b6008417790c3256a0352011c00510da508c042846f0262)) (q (ReplayFast.packedGroup 5 0x2643bc801121da004c023832d00510056001800f0942023c0069345000a317462f8c691812113c325814c8027003c04a811f00a9002e001821b001500460019345000a003c0178013012e4172005c007001e00240308011064e002a008c003000212e420180690096057c9a2800524ea1b5c62e8c5f18d2113c00e8c6c8017013420f82a901b60e0487d814501ce0212004c003001e001c9a280050012002c02b801500220c3a00ac003001e4d1401e80048023000c00784a1268a0014047800d01721a347cd80110aa220c47388fa48023003c006868d0bee3e72005c003244a000c0079345000a401c34b805c8013000c25c8007001e00349a284a30012019c22b84cd01f60422004c003001e00349a280050d22000c0079345000a01140018007268a002400580f52059002e001800f268a001404a80b9002900260048003268a001400780b91f4900260018555001e12840479345000a192c0a680111f36017c7d3400780f6000c006804b000e007c00484b902be002c6078f6f1eea3ddc00b8f5f00323dcc0f88f328033000c25c84a3001e00349a280050b46174439984ff017209642018b470bce1a3200bc003001600340258009001e4d1400284d70d21002e0019225000612e40af8009000e012c00581f1020a0d6c34586d30082321a005c003003e4d14002800b191a31c464a8555023a3262005c00305de000c25c8259009600240af801f001a4d1486280af039245f4151801b0dd6503429b85c9001600447e0400b8006007c0078095268a00142aa84451f560094841400980060d0c00f8007001e4d1400280090002107c39f8017001600648518f150047179c01140198006003c9a28005003e002420f834300021cfc00b800b000e00642e485d121363c34011c1af26c50066001801f0012000425c80070032426c8508089244a41ea00cc0190005005e00180010972007c003800d268a00147b78f751eee3dcc25185e70dba1ccc2e880168013000c25c8007268a0014007800d05de4894057846f00c640b405c8008803f000c0079345000a029c00180072112006625c8091010d001e001800f268a001405c8003001a003c00380ed268a0014017868d1f6a1544233839d0bae3f22003c0030096003c9a28005000e006420f84170972007c0af800b18fa49d200fc003000e006420b841f001e05e4000804b0972008c0af8c8d24e9001e00180010ada012c9a28005001e00bc0068f69181a303c6058f7308ce001c25c8069004e3d7c0af81e3029e135c0298eb28033000c00781790032007c2a880010ada012c9a28005005e12e4034815f0046423c6468f0d28da) (q (ReplayFast.packedGroup 4 0x3bc200bc003000e00240058011009612e40af80690002003c030801524ea0dec20f8003001e018425082ef00fa15740578a3b11190046001804b0972057c0348001001e018400a92750276005a005c003000e003c00480610002002c0088017a0ce3bac91280030c960004006800f00c23d4c82a84a1012a4d1402d84270956005c82e846f010d005e001800f011e4d14002855125ae294a008c00300124d14008801381ea021a008c0030016002402584b902be01a40038001001e018400a9275083e004411e81c90006001c007800900c2003419a92250006001c007800900c20004250800d268a00140098831100e005c325801900b2418a00cc4af103e02cc88b8f58802f000c0078095268a00140378c47209d004e003800f0012000404a8047050600a2008c0030022002425c8013045248e2009c00300a2002400081cf000e003c030800b001a0cd402584b902be01a400a9275083e02549a28005006200e4027861106fa4024021825900660d3c23583e507a100460018007001e0024030800b001a0cd402584b902be01a4000801524ea02549a28005038a014401c82a90c2228ec0218033069e00d450e80208017000c004804b0972057c03480070002003c030801524ea12849a28005005e0254006800b00ae008c0298a3b017a) (ReplayFast.packedGroup 2 0x18007001e00349a2800900c2002c0088001000a152c0098f50800b000c006800f00c23d5c3258f4f002212840479345000a0c547a6805f1eb1000600180070012002c008804b0972057c0348001001e018400a9275027612840479345000a155400b8ee71dde192c0a68ee500be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35672 : (runProg 6 (evenMask 217) (s35672,get4 s35672 0) p35672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [41, 49] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z7552,(R u1 Z3 1)⟩,⟨Z777,Z5078,Z777,Z777⟩,⟨(R u91 Z1596 91),(R Z6206 u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2548,(R (R Z7019 u108 108) u118 118),Z2548,Z2548⟩⟩,⟨⟨Z183,Z3863,(R Z7790 u128 128),Z183⟩,⟨(R u27 Z945 27),Z5402,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),(R (R Z6650 u108 108) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2932 121),(R (R Z7134 u98 98) u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z511,Z4292,Z511,Z511⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5753,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2177,(R Z6786 u108 108),Z2177,Z2177⟩,⟨(R u121 Z3143 121),(R (R Z7275 u108 108) u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z684,Z4616,Z684,Z684⟩,⟨Z1446,(R Z5990 u98 98),Z1446,Z1446⟩,⟨Z2350,Z6902,Z2350,Z2350⟩,⟨Z3384,(R Z7404 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3699,(R (R Z7696 u98 98) u128 128),(R u65 Z26 65)⟩,⟨(R u8 Z797 8),Z5155,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1655 u128 128),(R Z6324 u108 108),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2641 u116 116) u119 119),Z7042,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨(R Z298 u69 69),Z4056,(R (R Z7840 u118 118) u119 119),(R Z298 u69 69)⟩,⟨(R Z1010 u24 24),Z5443,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u37 Z1915 37),Z6714,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 Z2948 57),(R Z7164 u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z576,Z4396,Z576,Z576⟩,⟨Z1330,Z5776,Z1330,Z1330⟩,⟨Z2229,Z6830,Z2229,Z2229⟩,⟨Z3184,(R Z7300 u108 108),Z3184,Z3184⟩⟩,⟨⟨Z703,Z4672,Z703,Z703⟩,⟨Z1504,Z6029,Z1504,Z1504⟩,⟨Z2381,(R Z6925 u108 108),Z2381,Z2381⟩,⟨Z3434,(R Z7448 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,(R (R Z7730 u118 118) u119 119),(R u1 Z45 1)⟩,⟨(R u1 Z833 1),Z5271,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1773,(R Z6394 u119 119),Z1773,Z1773⟩,⟨(R (R u52 Z2669 52) u56 56),(R Z7067 u128 128),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5498,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6734,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2980 121),Z7196,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4476,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1378 91),Z5806,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2246,Z6851,Z2246,Z2246⟩,⟨Z3265,(R Z7346 u108 108),Z3265,Z3265⟩⟩,⟨⟨Z720,Z4910,Z720,Z720⟩,⟨Z1526,(R Z6076 u108 108),Z1526,Z1526⟩,⟨Z2431,Z6948,Z2431,Z2431⟩,⟨Z3539,(R Z7480 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R (R Z7757 u98 98) u119 119),(R u65 Z117 65)⟩,⟨Z911,Z5350,Z911,Z911⟩,⟨Z1827,(R (R Z6558 u98 98) u118 118),Z1827,Z1827⟩,⟨(R Z2775 u56 56),Z7090,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z484,Z4212,Z484,Z484⟩,⟨Z1138,Z5709,Z1138,Z1138⟩,⟨Z2129,Z6758,Z2129,Z2129⟩,⟨Z3075,(R Z7246 u119 119),Z3075,Z3075⟩⟩,⟨⟨(R Z668 u69 69),Z4556,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1397 27),Z5854,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R (R Z6881 u118 118) u119 119),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3326,(R Z7368 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z757,Z5015,Z757,Z757⟩,⟨Z1552,Z6114,Z1552,Z1552⟩,⟨(R u104 Z2463 104),(R Z6991 u128 128),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3595,(R Z7525 u98 98),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z7558 u118 118),(R u1 Z9 1)⟩,⟨(R u8 Z782 8),Z5085,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1622,(R Z6256 u98 98),Z1622,Z1622⟩,⟨(R u52 Z2557 52),(R Z7024 u118 118),(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R Z190 u72 72),Z3873,(R (R Z7820 u108 108) u118 118),(R Z190 u72 72)⟩,⟨(R u91 Z970 91),Z5407,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),(R Z6665 u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2936 121),(R Z7142 u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4320,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1254,Z5759,Z1254,Z1254⟩,⟨Z2209,(R Z6791 u119 119),Z2209,Z2209⟩,⟨Z3158,(R Z7281 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z688,Z4632,Z688,Z688⟩,⟨(R u85 Z1475 85),(R Z6002 u108 108),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2354,Z6908,Z2354,Z2354⟩,⟨Z3392,(R Z7410 u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R Z7704 u128 128),(R u65 Z33 65)⟩,⟨Z807,Z5162,Z807,Z807⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6342 u119 119),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2646 u119 119),Z7047,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4084,(R (R Z7847 u118 118) u128 128),(R (R Z347 u69 69) u72 72)⟩,⟨(R u88 Z1026 88),Z5467,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1969 37),Z6720,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2952 57),(R (R Z7171 u118 118) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z583,Z4420,Z583,Z583⟩,⟨Z1348,Z5782,Z1348,Z1348⟩,⟨Z2233,(R Z6836 u118 118),Z2233,Z2233⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7306 u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z707,Z4688,Z707,Z707⟩,⟨Z1509,Z6040,Z1509,Z1509⟩,⟨Z2394,(R Z6930 u119 119),Z2394,Z2394⟩,⟨Z3445,(R Z7454 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7735 u98 98),(R u65 Z66 65)⟩,⟨(R u65 Z866 65),Z5297,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1791,(R Z6525 u119 119),Z1791,Z1791⟩,⟨Z2700,Z7073,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z4155,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1114,Z5529,Z1114,Z1114⟩,⟨(R u120 (R u104 Z2051 104) 120),(R Z6741 u108 108),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7204,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4504,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1382 91),Z5827,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,(R Z6863 u108 108),Z2276,Z2276⟩,⟨Z3271,(R Z7351 u119 119),Z3271,Z3271⟩⟩,⟨⟨Z724,Z4930,Z724,Z724⟩,⟨Z1535,Z6082,Z1535,Z1535⟩,⟨Z2435,Z6953,Z2435,Z2435⟩,⟨Z3566,(R (R Z7487 u118 118) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R (R Z7762 u98 98) u128 128),(R u65 Z127 65)⟩,⟨Z923,Z5366,Z923,Z923⟩,⟨(R u52 Z1834 52),(R (R Z6564 u98 98) u119 119),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2779 u56 56),(R Z7118 u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z495,Z4228,Z495,Z495⟩,⟨(R (R Z1169 u21 21) u24 24),Z5716,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨Z2138,Z6765,Z2138,Z2138⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7251 u98 98),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z672,Z4572,Z672,Z672⟩,⟨(R u27 Z1401 27),(R Z5946 u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z6885,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3341,(R (R Z7380 u108 108) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z761,Z5021,Z761,Z761⟩,⟨(R u27 Z1560 27),(R Z6131 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z6996 u98 98),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3604,(R (R Z7530 u98 98) u128 128),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R (R Z7565 u118 118) u128 128),(R u1 Z16 1)⟩,⟨Z787,Z5142,Z787,Z787⟩,⟨(R Z1630 u24 24),(R Z6285 u119 119),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),(R Z7029 u119 119),(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3881,(R (R Z7825 u108 108) u119 119),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z979 91),Z5415,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),(R (R Z6701 u118 118) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2940 121),(R Z7153 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4360,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5763,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),Z6797,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3172,(R Z7286 u128 128),Z3172,Z3172⟩⟩,⟨⟨Z692,Z4652,Z692,Z692⟩,⟨Z1483,(R Z6018 u118 118),Z1483,Z1483⟩,⟨Z2368,(R Z6914 u118 118),Z2368,Z2368⟩,⟨Z3397,Z7438,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,(R (R Z7717 u108 108) u128 128),(R u1 Z37 1)⟩,⟨Z815,Z5176,Z815,Z815⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6364 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2655 52),Z7053,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z352 u69 69),Z4096,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1039 u116 116),Z5475,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1973 37),Z6725,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2956 57),(R Z7181 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z591,Z4436,Z591,Z591⟩,⟨Z1354,Z5789,Z1354,Z1354⟩,⟨Z2238,(R (R Z6841 u98 98) u108 108),Z2238,Z2238⟩,⟨Z3211,(R Z7313 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z711,Z4708,Z711,Z711⟩,⟨Z1513,Z6058,Z1513,Z1513⟩,⟨Z2407,(R Z6936 u98 98),Z2407,Z2407⟩,⟨Z3456,(R Z7468 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R (R Z7740 u98 98) u128 128),Z88⟩,⟨Z894,Z5322,Z894,Z894⟩,⟨Z1813,(R Z6530 u128 128),Z1813,Z1813⟩,⟨(R u37 Z2714 37),(R Z7079 u118 118),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z471,Z4168,Z471,Z471⟩,⟨(R u88 (R u85 Z1123 85) 88),Z5611,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u57 Z2076 57),(R Z6746 u119 119),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7212 u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z640,Z4520,Z640,Z640⟩,⟨(R u91 Z1387 91),Z5841,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),(R (R Z6868 u108 108) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3280,(R Z7356 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z735,Z4945,Z735,Z735⟩,⟨Z1544,(R Z6093 u119 119),Z1544,Z1544⟩,⟨Z2441,(R Z6958 u128 128),Z2441,Z2441⟩,⟨Z3572,(R Z7515 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3837,(R Z7776 u108 108),(R u8 Z158 8)⟩,⟨Z930,Z5376,Z930,Z930⟩,⟨(R u37 Z1873 37),(R Z6592 u118 118),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2830 u56 56),Z7123,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z501,Z4252,Z501,Z501⟩,⟨(R u88 Z1180 88),Z5732,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6773,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z3111 57),(R (R Z7256 u98 98) u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z676,Z4588,Z676,Z676⟩,⟨(R u91 Z1423 91),Z5956,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2332,Z6892,Z2332,Z2332⟩,⟨Z3359,(R Z7386 u119 119),Z3359,Z3359⟩⟩,⟨⟨Z768,Z5027,Z768,Z768⟩,⟨(R u27 Z1571 27),(R Z6158 u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),(R Z7002 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3616,(R Z7536 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R Z7691 u98 98),(R u65 Z21 65)⟩,⟨Z793,Z5150,Z793,Z793⟩,⟨(R u88 Z1643 88),(R Z6311 u98 98),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2594,(R (R Z7036 u119 119) u128 128),Z2594,Z2594⟩⟩,⟨⟨Z272,Z3888,(R (R (R Z7832 u108 108) u119 119) u128 128),Z272⟩,⟨Z989,Z5432,Z989,Z989⟩,⟨(R u37 Z1911 37),(R (R Z6708 u118 118) u128 128),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u121 Z2944 121),Z7158,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4380,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5771,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2225,(R Z6803 u118 118),Z2225,Z2225⟩,⟨Z3178,Z7293,Z3178,Z3178⟩⟩,⟨⟨Z698,Z4667,Z698,Z698⟩,⟨Z1500,(R Z6022 u119 119),Z1500,Z1500⟩,⟨Z2377,Z6918,Z2377,Z2377⟩,⟨Z3417,(R Z7443 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R Z7722 u128 128),(R u1 Z41 1)⟩,⟨(R Z825 u72 72),Z5184,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1735,Z6380,Z1735,Z1735⟩,⟨(R u52 Z2662 52),(R Z7061 u108 108),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u8 Z364 8),Z4116,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5491,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z6730 u128 128),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2976 121),Z7191,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z602,Z4460,Z602,Z602⟩,⟨(R u27 Z1363 27),Z5800,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2242,(R (R Z6846 u98 98) u119 119),Z2242,Z2242⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7318 u119 119),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z715,Z4728,Z715,Z715⟩,⟨Z1517,(R Z6064 u98 98),Z1517,Z1517⟩,⟨Z2418,Z6941,Z2418,Z2418⟩,⟨Z3495,(R (R Z7473 u108 108) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R (R (R Z7752 u98 98) u108 108) u119 119),(R u1 Z103 1)⟩,⟨Z905,Z5334,Z905,Z905⟩,⟨Z1820,(R Z6536 u98 98),Z1820,Z1820⟩,⟨Z2760,(R Z7085 u98 98),Z2760,Z2760⟩⟩,⟨⟨Z480,Z4188,Z480,Z480⟩,⟨(R u85 Z1129 85),Z5633,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2112,Z6753,Z2112,Z2112⟩,⟨Z3052,(R Z7241 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨(R u91 Z1392 91),Z5846,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),(R Z6873 u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3289 u56 56),(R (R Z7361 u98 98) u128 128),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z752,Z4985,Z752,Z752⟩,⟨Z1548,(R Z6098 u128 128),Z1548,Z1548⟩,⟨Z2448,Z6986,Z2448,Z2448⟩,⟨Z3579,(R Z7520 u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z175,Z3858,(R (R Z7781 u108 108) u128 128),Z175⟩,⟨Z934,Z5384,Z934,Z934⟩,⟨(R u37 Z1883 37),(R Z6600 u128 128),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2918 57),(R Z7128 u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z507,Z4276,Z507,Z507⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5737,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6779,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z3136 121),(R Z7263 u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z680,Z4599,Z680,Z680⟩,⟨(R u91 Z1427 91),Z5972,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,(R Z6898 u118 118),Z2341,Z2341⟩,⟨Z3376,(R (R Z7397 u119 119) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z773,Z5039,Z773,Z773⟩,⟨(R u91 Z1586 91),(R Z6165 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,(R Z7007 u119 119),Z2537,Z2537⟩,⟨Z3620,(R Z7547 u108 108),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7554 u118 118),(R u1 Z5 1)⟩,⟨Z778,Z5079,Z778,Z778⟩,⟨(R u91 Z1597 91),Z6210,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2552 52),(R (R Z7020 u108 108) u119 119),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z187,Z3864,(R (R Z7795 u118 118) u128 128),Z187⟩,⟨(R u27 Z954 27),Z5403,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),(R (R Z6652 u108 108) u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2933 121),(R (R Z7135 u98 98) u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,Z4304,Z512,Z512⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5754,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2193,Z6787,Z2193,Z2193⟩,⟨(R u121 Z3144 121),(R (R Z7276 u108 108) u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z685,Z4620,Z685,Z685⟩,⟨Z1447,(R Z5992 u98 98),Z1447,Z1447⟩,⟨Z2351,Z6903,Z2351,Z2351⟩,⟨Z3385,Z7405,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7698 u108 108),(R u65 Z27 65)⟩,⟨Z800,Z5156,Z800,Z800⟩,⟨Z1659,(R Z6338 u118 118),Z1659,Z1659⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z7043 u98 98),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨Z300,Z4068,(R (R Z7841 u118 118) u128 128),Z300⟩,⟨(R u88 Z1016 88),Z5452,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6715,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u57 Z2949 57),(R Z7165 u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z578,Z4400,Z578,Z578⟩,⟨Z1344,Z5778,Z1344,Z1344⟩,⟨Z2230,(R Z6832 u108 108),Z2230,Z2230⟩,⟨Z3194,Z7301,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4676,Z704,Z704⟩,⟨Z1505,Z6031,Z1505,Z1505⟩,⟨Z2382,Z6926,Z2382,Z2382⟩,⟨Z3437,(R (R Z7450 u98 98) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R (R Z7731 u118 118) u128 128),(R u65 Z62 65)⟩,⟨(R u1 Z840 1),Z5272,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1786,(R Z6398 u128 128),Z1786,Z1786⟩,⟨(R (R u52 Z2670 52) u56 56),Z7068,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z4144,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1095,Z5500,Z1095,Z1095⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6737,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2981 121),(R Z7199 u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4480,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1379 91),Z5818,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2247,(R Z6853 u118 118),Z2247,Z2247⟩,⟨Z3267,Z7347,Z3267,Z3267⟩⟩,⟨⟨Z721,Z4911,Z721,Z721⟩,⟨Z1531,Z6077,Z1531,Z1531⟩,⟨Z2432,(R Z6949 u98 98),Z2432,Z2432⟩,⟨Z3542,(R Z7481 u119 119),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R (R Z7758 u98 98) u128 128),(R u65 Z118 65)⟩,⟨Z918,Z5352,Z918,Z918⟩,⟨(R u52 Z1828 52),(R (R Z6560 u98 98) u118 118),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2776 u56 56),(R Z7092 u118 118),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z485,Z4216,Z485,Z485⟩,⟨Z1148,Z5710,Z1148,Z1148⟩,⟨Z2130,(R Z6761 u118 118),Z2130,Z2130⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R Z7247 u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z669 u69 69),Z4560,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1398 27),Z5860,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R (R Z6882 u118 118) u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3327,(R Z7369 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z758,Z5016,Z758,Z758⟩,⟨(R u27 Z1554 27),Z6116,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,(R Z6992 u98 98),Z2465,Z2465⟩,⟨Z3596,(R Z7526 u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R Z7559 u119 119),(R u1 Z10 1)⟩,⟨Z783,Z5087,Z783,Z783⟩,⟨(R Z1627 u24 24),(R Z6281 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2560,(R Z7025 u119 119),Z2560,Z2560⟩⟩,⟨⟨(R Z192 u72 72),Z3874,(R (R Z7821 u108 108) u119 119),(R Z192 u72 72)⟩,⟨(R u91 Z971 91),Z5409,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),(R Z6668 u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2937 121),(R Z7143 u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4328,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5760,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,(R Z6792 u128 128),Z2214,Z2214⟩,⟨Z3160,(R Z7282 u128 128),Z3160,Z3160⟩⟩,⟨⟨Z689,Z4640,Z689,Z689⟩,⟨Z1476,Z6006,Z1476,Z1476⟩,⟨Z2355,(R Z6910 u108 108),Z2355,Z2355⟩,⟨Z3393,(R Z7434 u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3726,(R Z7712 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z809,Z5163,Z809,Z809⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6344 u119 119),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2649 52),(R Z7050 u118 118),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4087,(R (R Z7848 u119 119) u128 128),(R (R Z348 u69 69) u72 72)⟩,⟨(R u88 Z1027 88),Z5468,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1970 37),(R Z6721 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2953 57),(R (R Z7172 u119 119) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z587,Z4424,Z587,Z587⟩,⟨Z1350,Z5786,Z1350,Z1350⟩,⟨Z2234,(R Z6837 u119 119),Z2234,Z2234⟩,⟨(R (R Z3208 u118 118) u128 128),Z7309,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨Z1510,Z6042,Z1510,Z1510⟩,⟨Z2403,(R Z6931 u128 128),Z2403,Z2403⟩,⟨Z3446,(R Z7458 u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7736 u98 98),(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5304,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1799,(R Z6526 u119 119),Z1799,Z1799⟩,⟨(R u37 Z2703 37),(R Z7075 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1115,Z5550,Z1115,Z1115⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6742,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7205 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨(R u91 Z1383 91),Z5837,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),(R Z6864 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3274,(R Z7352 u128 128),Z3274,Z3274⟩⟩,⟨⟨Z726,Z4931,Z726,Z726⟩,⟨Z1536,Z6084,Z1536,Z1536⟩,⟨Z2436,Z6954,Z2436,Z2436⟩,⟨Z3568,(R (R Z7488 u119 119) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R (R (R Z7766 u98 98) u118 118) u119 119),(R u65 Z129 65)⟩,⟨Z924,Z5367,Z924,Z924⟩,⟨(R u52 Z1838 52),(R (R Z6566 u98 98) u128 128),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2824,Z7119,Z2824,Z2824⟩⟩,⟨⟨Z497,Z4232,Z497,Z497⟩,⟨(R u88 (R u85 Z1175 85) 88),Z5719,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨Z2150,Z6768,Z2150,Z2150⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z7252 u98 98),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z673,Z4580,Z673,Z673⟩,⟨(R u27 Z1404 27),Z5953,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,Z6886,Z2325,Z2325⟩,⟨Z3352,(R (R Z7381 u108 108) u119 119),Z3352,Z3352⟩⟩,⟨⟨Z764,Z5022,Z764,Z764⟩,⟨(R u27 Z1564 27),(R Z6132 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),(R (R Z6998 u98 98) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3613,(R Z7532 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R (R Z7566 u119 119) u128 128),(R u1 Z17 1)⟩,⟨Z789,Z5145,Z789,Z789⟩,⟨(R Z1631 u24 24),Z6294,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z7030 u128 128),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3883,(R (R Z7826 u108 108) u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z980 91),Z5417,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6702 u118 118) u119 119),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2941 121),(R (R Z7155 u108 108) u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4364,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5765,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),(R Z6799 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3173,(R (R Z7290 u118 118) u119 119),Z3173,Z3173⟩⟩,⟨⟨Z694,Z4653,Z694,Z694⟩,⟨(R u85 Z1487 85),(R Z6019 u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2371,(R Z6915 u119 119),Z2371,Z2371⟩,⟨Z3412,Z7439,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3743,Z7718,(R u1 Z38 1)⟩,⟨Z816,Z5178,Z816,Z816⟩,⟨Z1726,Z6366,Z1726,Z1726⟩,⟨(R u52 Z2656 52),Z7054,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u8 Z354 8),Z4100,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u85 Z1070 85),Z5482,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1974 37),Z6726,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),(R Z7185 u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z592,Z4440,Z592,Z592⟩,⟨Z1355,Z5793,Z1355,Z1355⟩,⟨Z2239,(R Z6842 u98 98),Z2239,Z2239⟩,⟨Z3219,Z7314,Z3219,Z3219⟩⟩,⟨⟨Z712,Z4723,Z712,Z712⟩,⟨Z1514,(R Z6061 u98 98),Z1514,Z1514⟩,⟨Z2412,Z6937,Z2412,Z2412⟩,⟨Z3469,(R Z7469 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R (R Z7748 u98 98) u108 108),(R u1 Z89 1)⟩,⟨Z896,Z5324,Z896,Z896⟩,⟨Z1814,(R Z6531 u128 128),Z1814,Z1814⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7080 u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z472,Z4172,Z472,Z472⟩,⟨(R u88 (R u85 Z1124 85) 88),Z5616,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨Z2086,(R Z6747 u128 128),Z2086,Z2086⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7213 u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z642,Z4524,Z642,Z642⟩,⟨(R u91 Z1388 91),Z5842,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2290 37),Z6869,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3283,(R Z7357 u98 98),Z3283,Z3283⟩⟩,⟨⟨Z738,Z4946,Z738,Z738⟩,⟨Z1545,(R Z6094 u119 119),Z1545,Z1545⟩,⟨Z2442,(R Z6982 u98 98),Z2442,Z2442⟩,⟨Z3574,Z7516,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3840,(R Z7777 u108 108),(R u8 Z159 8)⟩,⟨Z931,Z5377,Z931,Z931⟩,⟨(R u37 Z1875 37),(R Z6593 u119 119),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2831 u56 56),(R Z7125 u118 118),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z504,Z4256,Z504,Z504⟩,⟨(R u88 Z1182 88),Z5733,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z2166 u108 108),(R Z6776 u118 118),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z3112 57),(R Z7258 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z677,Z4592,Z677,Z677⟩,⟨(R u91 Z1424 91),Z5958,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2333,(R Z6894 u108 108),Z2333,Z2333⟩,⟨Z3372,(R Z7389 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z770,Z5029,Z770,Z770⟩,⟨(R u27 Z1572 27),(R Z6160 u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),Z7003,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3617,(R Z7537 u119 119),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7692 u98 98),(R u65 Z22 65)⟩,⟨(R u8 Z794 8),Z5151,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1644,Z6314,Z1644,Z1644⟩,⟨(R u52 Z2595 52),Z7037,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3890,(R Z7834 u118 118),(R (R Z295 u69 69) u72 72)⟩,⟨(R u52 Z1004 52),Z5436,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1912 37),(R (R Z6710 u119 119) u128 128),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u121 Z2945 121),(R Z7160 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4384,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,Z5772,Z1307,Z1307⟩,⟨Z2226,(R Z6804 u119 119),Z2226,Z2226⟩,⟨Z3180,Z7296,Z3180,Z3180⟩⟩,⟨⟨Z699,Z4668,Z699,Z699⟩,⟨Z1501,(R Z6023 u119 119),Z1501,Z1501⟩,⟨Z2378,Z6921,Z2378,Z2378⟩,⟨Z3420,(R Z7444 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R Z7724 u118 118),(R u1 Z42 1)⟩,⟨(R Z827 u72 72),Z5191,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1736,(R Z6390 u118 118),Z1736,Z1736⟩,⟨(R u52 Z2663 52),Z7062,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4120,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5494,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1995 101),Z6731,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2977 121),(R Z7192 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z603,Z4464,Z603,Z603⟩,⟨(R u27 Z1365 27),Z5802,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2243,(R (R Z6847 u98 98) u128 128),Z2243,Z2243⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7319 u128 128),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z716,Z4732,Z716,Z716⟩,⟨Z1518,Z6066,Z1518,Z1518⟩,⟨Z2427,(R Z6943 u118 118),Z2427,Z2427⟩,⟨Z3510,(R Z7476 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R (R (R Z7753 u98 98) u108 108) u128 128),(R u1 Z104 1)⟩,⟨Z906,Z5340,Z906,Z906⟩,⟨(R u52 Z1821 52),(R (R Z6542 u98 98) u108 108),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2762,Z7086,Z2762,Z2762⟩⟩,⟨⟨Z481,Z4192,Z481,Z481⟩,⟨(R u88 Z1132 88),Z5640,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2117,(R Z6754 u98 98),Z2117,Z2117⟩,⟨(R u52 Z3066 52),Z7242,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z660,Z4544,Z660,Z660⟩,⟨(R u91 Z1393 91),Z5850,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),(R Z6875 u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3317,(R Z7363 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z753,Z5012,Z753,Z753⟩,⟨Z1549,(R Z6100 u128 128),Z1549,Z1549⟩,⟨Z2451,Z6987,Z2451,Z2451⟩,⟨Z3589,(R Z7521 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z176,Z3859,(R Z7784 u118 118),Z176⟩,⟨Z935,Z5397,Z935,Z935⟩,⟨(R u37 Z1885 37),(R Z6630 u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2929 57),(R (R Z7130 u98 98) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z508,Z4280,Z508,Z508⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5741,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2170,Z6782,Z2170,Z2170⟩,⟨(R u121 Z3137 121),(R Z7264 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z681,Z4600,Z681,Z681⟩,⟨(R u91 Z1428 91),Z5974,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,(R Z6899 u119 119),Z2342,Z2342⟩,⟨Z3378,Z7400,Z3378,Z3378⟩⟩,⟨⟨Z774,Z5041,Z774,Z774⟩,⟨(R u91 Z1590 91),(R Z6167 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R Z7008 u128 128),Z2541,Z2541⟩,⟨Z3632,(R (R Z7549 u108 108) u118 118),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R Z7555 u119 119),(R u1 Z6 1)⟩,⟨(R u8 Z779 8),Z5082,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1598 91),(R Z6225 u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2553 52),(R (R Z7021 u108 108) u128 128),(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3866,(R (R Z7796 u119 119) u128 128),(R Z188 u72 72)⟩,⟨(R u91 Z964 91),Z5405,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1892 101),(R Z6662 u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2934 121),(R (R Z7136 u98 98) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4308,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5755,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2195,Z6788,Z2195,Z2195⟩,⟨(R u121 Z3149 121),(R (R Z7277 u108 108) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z686,Z4624,Z686,Z686⟩,⟨(R Z1469 u21 21),Z5993,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2352,Z6906,Z2352,Z2352⟩,⟨Z3386,(R Z7408 u118 118),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,Z7699,(R u65 Z31 65)⟩,⟨Z804,Z5159,Z804,Z804⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6340 u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2644 u116 116),Z7044,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u8 Z308 8),Z4072,(R (R Z7842 u119 119) u128 128),(R u8 Z308 8)⟩,⟨Z1018,Z5458,Z1018,Z1018⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6716,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2950 57),(R Z7166 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z579,Z4412,Z579,Z579⟩,⟨Z1345,Z5780,Z1345,Z1345⟩,⟨Z2231,Z6833,Z2231,Z2231⟩,⟨Z3203,(R Z7304 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z705,Z4683,Z705,Z705⟩,⟨Z1506,Z6032,Z1506,Z1506⟩,⟨Z2385,Z6927,Z2385,Z2385⟩,⟨Z3441,(R (R Z7451 u98 98) u119 119),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R (R Z7732 u119 119) u128 128),(R u65 Z63 65)⟩,⟨(R u65 Z859 65),Z5276,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1787,(R Z6522 u118 118),Z1787,Z1787⟩,⟨(R (R u52 Z2672 52) u56 56),Z7071,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1112,Z5502,Z1112,Z1112⟩,⟨(R u104 Z2048 104),(R Z6738 u98 98),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2982 121),(R Z7200 u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4488,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1380 91),Z5820,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2248,(R Z6854 u119 119),Z2248,Z2248⟩,⟨Z3268,Z7348,Z3268,Z3268⟩⟩,⟨⟨Z722,Z4912,Z722,Z722⟩,⟨Z1532,Z6079,Z1532,Z1532⟩,⟨Z2433,Z6950,Z2433,Z2433⟩,⟨Z3563,(R Z7482 u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3822,(R (R Z7760 u98 98) u118 118),(R u65 Z125 65)⟩,⟨Z920,Z5357,Z920,Z920⟩,⟨(R u52 Z1832 52),(R (R Z6561 u98 98) u119 119),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2777 u56 56),(R Z7093 u119 119),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z489,Z4220,Z489,Z489⟩,⟨Z1167,Z5712,Z1167,Z1167⟩,⟨Z2132,(R Z6762 u119 119),Z2132,Z2132⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7248 u98 98),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R Z670 u69 69),Z4564,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1399 27),Z5861,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R (R Z6883 u119 119) u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3337,(R Z7377 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z759,Z5018,Z759,Z759⟩,⟨(R u27 Z1558 27),(R Z6129 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 Z2470 104),(R (R Z6994 u98 98) u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3598,(R (R Z7528 u98 98) u118 118),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R Z7560 u128 128),(R u1 Z11 1)⟩,⟨Z784,Z5101,Z784,Z784⟩,⟨(R Z1628 u24 24),(R Z6283 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),(R Z7026 u128 128),(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R Z193 u72 72),Z3875,(R (R Z7822 u108 108) u128 128),(R Z193 u72 72)⟩,⟨(R u91 Z973 91),Z5410,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),(R Z6680 u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2938 121),(R Z7144 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4344,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5761,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),Z6795,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3166,(R Z7284 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z690,Z4644,Z690,Z690⟩,⟨(R u85 Z1481 85),Z6008,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2361,Z6911,Z2361,Z2361⟩,⟨Z3394,Z7435,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R (R Z7715 u108 108) u118 118),Z35⟩,⟨Z810,Z5172,Z810,Z810⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6358,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2650 52),(R Z7051 u119 119),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4088,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1029,Z5471,Z1029,Z1029⟩,⟨(R u37 Z1971 37),Z6722,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2954 57),(R Z7178 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z588,Z4428,Z588,Z588⟩,⟨Z1351,Z5787,Z1351,Z1351⟩,⟨Z2235,(R Z6838 u128 128),Z2235,Z2235⟩,⟨(R Z3209 u118 118),(R Z7310 u98 98),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z709,Z4700,Z709,Z709⟩,⟨Z1511,Z6046,Z1511,Z1511⟩,⟨Z2404,Z6932,Z2404,Z2404⟩,⟨Z3449,(R Z7459 u119 119),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R (R Z7738 u98 98) u118 118),(R u65 Z69 65)⟩,⟨Z883,Z5320,Z883,Z883⟩,⟨Z1800,(R Z6528 u119 119),Z1800,Z1800⟩,⟨(R u37 Z2706 37),Z7076,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,⟨(R (R Z1116 u21 21) u24 24),Z5569,(R (R Z1116 u21 21) u24 24),(R (R Z1116 u21 21) u24 24)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z6743,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7208 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z621,Z4512,Z621,Z621⟩,⟨(R u91 Z1384 91),Z5838,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2281 37),(R (R Z6866 u108 108) u118 118),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3276,(R Z7353 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z728,Z4935,Z728,Z728⟩,⟨Z1539,(R Z6090 u118 118),Z1539,Z1539⟩,⟨Z2438,(R Z6956 u118 118),Z2438,Z2438⟩,⟨Z3569,(R Z7512 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R (R (R Z7767 u98 98) u118 118) u128 128),(R u65 Z130 65)⟩,⟨Z927,Z5370,Z927,Z927⟩,⟨(R u104 Z1851 104),(R (R Z6568 u98 98) u128 128),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2827 u56 56),(R Z7121 u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z498,Z4244,Z498,Z498⟩,⟨(R u88 (R u85 Z1176 85) 88),Z5725,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨Z2162,(R Z6769 u98 98),Z2162,Z2162⟩,⟨Z3105,(R (R Z7254 u98 98) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z674,Z4583,Z674,Z674⟩,⟨(R u91 Z1421 91),Z5954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,Z6887,Z2329,Z2329⟩,⟨Z3355,(R (R Z7382 u108 108) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z765,Z5023,Z765,Z765⟩,⟨(R u27 Z1565 27),Z6146,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2499 57),(R (R Z6999 u98 98) u119 119),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3614,Z7533,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7688 u98 98),(R u1 Z18 1)⟩,⟨(R u8 Z791 8),Z5148,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R Z1632 u24 24),Z6296,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7034 u118 118) u119 119),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨Z247,Z3886,(R (R (R Z7830 u108 108) u118 118) u119 119),Z247⟩,⟨(R u91 Z982 91),Z5425,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1905,(R (R Z6704 u118 118) u119 119),Z1905,Z1905⟩,⟨(R u121 Z2942 121),(R (R Z7156 u108 108) u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4372,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5767,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,Z6800,Z2222,Z2222⟩,⟨Z3174,(R (R Z7291 u118 118) u128 128),Z3174,Z3174⟩⟩,⟨⟨Z695,Z4656,Z695,Z695⟩,⟨(R u85 Z1493 85),(R Z6020 u118 118),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2374,(R Z6916 u128 128),Z2374,Z2374⟩,⟨Z3413,(R Z7441 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R Z7720 u118 118),(R u1 Z39 1)⟩,⟨Z819,Z5180,Z819,Z819⟩,⟨Z1733,(R Z6374 u108 108),Z1733,Z1733⟩,⟨(R u52 Z2657 52),Z7057,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u8 Z355 8),Z4104,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u85 Z1077 85),Z5488,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6728 u118 118),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2974 121),(R Z7187 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z593,Z4444,Z593,Z593⟩,⟨Z1356,Z5796,Z1356,Z1356⟩,⟨Z2240,(R Z6843 u98 98),Z2240,Z2240⟩,⟨Z3233,Z7315,Z3233,Z3233⟩⟩,⟨⟨Z713,Z4724,Z713,Z713⟩,⟨Z1515,(R Z6062 u98 98),Z1515,Z1515⟩,⟨Z2414,(R Z6939 u108 108),Z2414,Z2414⟩,⟨Z3489,(R (R Z7471 u108 108) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R (R Z7749 u98 98) u108 108),(R u1 Z92 1)⟩,⟨Z898,Z5325,Z898,Z898⟩,⟨Z1817,(R Z6532 u128 128),Z1817,Z1817⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7081 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z475,Z4180,Z475,Z475⟩,⟨(R u85 Z1126 85),Z5619,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2093 121),Z6749,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7214 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z643,Z4528,Z643,Z643⟩,⟨(R u91 Z1390 91),Z5844,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R Z6871 u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3285 u56 56),(R (R Z7359 u98 98) u118 118),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z739,Z4957,Z739,Z739⟩,⟨Z1546,(R Z6095 u119 119),Z1546,Z1546⟩,⟨Z2445,Z6983,Z2445,Z2445⟩,⟨Z3575,Z7517,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3841,(R (R Z7779 u108 108) u118 118),(R u8 Z160 8)⟩,⟨Z932,Z5379,Z932,Z932⟩,⟨(R u37 Z1876 37),(R Z6594 u119 119),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2832,(R Z7126 u119 119),Z2832,Z2832⟩⟩,⟨⟨Z505,Z4264,Z505,Z505⟩,⟨(R u85 Z1186 85),Z5735,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6777 u119 119),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z3118 57),Z7259,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z678,Z4595,Z678,Z678⟩,⟨(R u91 Z1425 91),Z5960,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2335,Z6895,Z2335,Z2335⟩,⟨Z3373,(R (R Z7395 u118 118) u119 119),Z3373,Z3373⟩⟩,⟨⟨Z771,Z5033,Z771,Z771⟩,⟨(R u91 Z1580 91),(R Z6162 u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z7004,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3618,(R Z7538 u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R (R Z7694 u98 98) u118 118),(R u65 Z23 65)⟩,⟨(R u8 Z795 8),Z5152,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u88 Z1646 88),Z6316,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u52 Z2600 52),Z7038,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3891,(R Z7835 u119 119),(R (R Z296 u69 69) u72 72)⟩,⟨(R u52 Z1005 52),Z5440,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1913 37),(R (R Z6712 u119 119) u128 128),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2946,(R Z7161 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z560,Z4388,Z560,Z560⟩,⟨Z1324,Z5773,Z1324,Z1324⟩,⟨Z2227,(R Z6805 u128 128),Z2227,Z2227⟩,⟨Z3181,(R Z7297 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z700,Z4669,Z700,Z700⟩,⟨Z1502,(R Z6024 u119 119),Z1502,Z1502⟩,⟨Z2379,(R Z6922 u98 98),Z2379,Z2379⟩,⟨Z3432,(R (R Z7446 u98 98) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,(R Z7725 u119 119),(R u1 Z43 1)⟩,⟨(R Z828 u72 72),Z5216,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1737,(R Z6392 u118 118),Z1737,Z1737⟩,⟨(R u52 Z2667 52),(R Z7065 u118 118),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z4124,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5496,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1997 101),Z6732,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2978 121),Z7193,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z605,Z4468,Z605,Z605⟩,⟨(R u27 Z1372 27),Z5804,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2244,(R Z6849 u108 108),Z2244,Z2244⟩,⟨(R Z3260 u128 128),(R Z7343 u98 98),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z717,Z4904,Z717,Z717⟩,⟨Z1520,Z6068,Z1520,Z1520⟩,⟨Z2429,(R Z6944 u119 119),Z2429,Z2429⟩,⟨Z3531,(R Z7477 u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R Z7754 u98 98),(R u65 Z115 65)⟩,⟨Z908,Z5341,Z908,Z908⟩,⟨Z1822,(R (R Z6544 u98 98) u108 108),Z1822,Z1822⟩,⟨Z2771,(R Z7088 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z482,Z4200,Z482,Z482⟩,⟨(R u88 Z1133 88),Z5642,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2118,Z6755,Z2118,Z2118⟩,⟨(R u52 Z3069 52),Z7243,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨(R Z665 u69 69),Z4548,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,Z5851,Z1394,Z1394⟩,⟨(R u101 Z2310 101),(R Z6876 u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3321,Z7365,Z3321,Z3321⟩⟩,⟨⟨Z754,Z5013,Z754,Z754⟩,⟨Z1550,Z6110,Z1550,Z1550⟩,⟨Z2454,(R Z6989 u118 118),Z2454,Z2454⟩,⟨Z3591,(R Z7522 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z181,Z3860,(R Z7786 u128 128),Z181⟩,⟨Z936,Z5400,Z936,Z936⟩,⟨(R u37 Z1888 37),(R (R Z6644 u108 108) u118 118),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u121 Z2930 121),(R Z7131 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z509,Z4284,Z509,Z509⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5742,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2171,(R Z6783 u98 98),Z2171,Z2171⟩,⟨(R u121 Z3138 121),(R Z7272 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z682,Z4604,Z682,Z682⟩,⟨(R u91 Z1429 91),Z5985,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,(R Z6900 u128 128),Z2345,Z2345⟩,⟨Z3380,(R Z7401 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z775,Z5044,Z775,Z775⟩,⟨(R u91 Z1591 91),(R Z6194 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2542 52),(R Z7016 u108 108),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3633,(R (R Z7550 u108 108) u119 119),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7556 u128 128),(R u1 Z8 1)⟩,⟨Z780,Z5083,Z780,Z780⟩,⟨Z1606,(R Z6254 u98 98),Z1606,Z1606⟩,⟨(R u52 Z2554 52),Z7022,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R Z189 u72 72),Z3868,(R Z7818 u108 108),(R Z189 u72 72)⟩,⟨(R u91 Z967 91),Z5406,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),(R Z6664 u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2935 121),(R Z7138 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4312,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5758,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2207,(R Z6790 u118 118),Z2207,Z2207⟩,⟨(R u121 Z3150 121),(R Z7280 u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z687,Z4628,Z687,Z687⟩,⟨Z1470,Z5994,Z1470,Z1470⟩,⟨Z2353,(R Z6907 u98 98),Z2353,Z2353⟩,⟨Z3390,(R Z7409 u119 119),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7702 u118 118),(R u65 Z32 65)⟩,⟨Z806,Z5160,Z806,Z806⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6341 u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z7046 u108 108),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨Z326,Z4080,(R (R Z7846 u118 118) u119 119),Z326⟩,⟨(R u88 Z1021 88),Z5462,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1940 101),Z6717,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2951 57),(R (R Z7170 u118 118) u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z580,Z4416,Z580,Z580⟩,⟨Z1347,Z5781,Z1347,Z1347⟩,⟨Z2232,Z6834,Z2232,Z2232⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z7305 u119 119),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z706,Z4684,Z706,Z706⟩,⟨Z1507,Z6038,Z1507,Z1507⟩,⟨Z2388,(R Z6929 u118 118),Z2388,Z2388⟩,⟨Z3443,(R (R Z7452 u98 98) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R (R Z7734 u98 98) u108 108),(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5295,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1788,(R Z6524 u118 118),Z1788,Z1788⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7072 u98 98),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1113,Z5506,Z1113,Z1113⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6739,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨Z2998,(R Z7201 u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z616 u108 108),Z4492,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1381 91),Z5822,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2249,(R Z6855 u128 128),Z2249,Z2249⟩,⟨Z3270,(R Z7350 u118 118),Z3270,Z3270⟩⟩,⟨⟨Z723,Z4915,Z723,Z723⟩,⟨Z1533,Z6080,Z1533,Z1533⟩,⟨Z2434,(R Z6952 u108 108),Z2434,Z2434⟩,⟨Z3564,(R (R Z7486 u118 118) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7761 u98 98) u119 119),(R u65 Z126 65)⟩,⟨Z922,Z5361,Z922,Z922⟩,⟨Z1833,(R (R Z6562 u98 98) u119 119),Z1833,Z1833⟩,⟨Z2778,(R Z7094 u128 128),Z2778,Z2778⟩⟩,⟨⟨Z491,Z4224,Z491,Z491⟩,⟨Z1168,Z5714,Z1168,Z1168⟩,⟨Z2135,Z6764,Z2135,Z2135⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7250 u98 98) u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z671,Z4568,Z671,Z671⟩,⟨(R u27 Z1400 27),Z5862,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z6884,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3339,(R Z7378 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z760,Z5020,Z760,Z760⟩,⟨(R u27 Z1559 27),(R Z6130 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u104 Z2476 104),(R Z6995 u98 98),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3603,(R (R Z7529 u98 98) u119 119),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R (R Z7564 u118 118) u119 119),(R u1 Z15 1)⟩,⟨(R u8 Z785 8),Z5140,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1629,(R Z6284 u118 118),Z1629,Z1629⟩,⟨(R (R Z2589 u116 116) u118 118),(R Z7028 u118 118),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3879,(R (R Z7824 u108 108) u118 118),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z977 91),Z5411,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),(R Z6688 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2939 121),(R Z7152 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4348,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5762,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2219 u108 108),(R Z6796 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3169,(R Z7285 u119 119),Z3169,Z3169⟩⟩,⟨⟨Z691,Z4645,Z691,Z691⟩,⟨(R u85 Z1482 85),(R Z6017 u118 118),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2367,Z6912,Z2367,Z2367⟩,⟨Z3395,(R Z7437 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R (R Z7716 u108 108) u119 119),(R u1 Z36 1)⟩,⟨Z813,Z5175,Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6362 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2651 52),(R Z7052 u128 128),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4092,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u88 Z1032 88),Z5472,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1972 37),(R Z6724 u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2955 57),Z7179,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z590,Z4432,Z590,Z590⟩,⟨Z1352,Z5788,Z1352,Z1352⟩,⟨Z2236,(R Z6839 u98 98),Z2236,Z2236⟩,⟨(R (R Z3210 u118 118) u128 128),Z7311,(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨Z710,Z4704,Z710,Z710⟩,⟨Z1512,Z6048,Z1512,Z1512⟩,⟨Z2406,Z6935,Z2406,Z2406⟩,⟨Z3452,(R Z7460 u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3795,(R (R Z7739 u98 98) u119 119),(R Z87 u98 98)⟩,⟨Z887,Z5321,Z887,Z887⟩,⟨Z1811,(R Z6529 u128 128),Z1811,Z1811⟩,⟨(R u37 Z2708 37),Z7077,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨(R u88 (R u85 Z1122 85) 88),Z5603,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u57 Z2067 57),(R Z6745 u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7209,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z639,Z4516,Z639,Z639⟩,⟨(R u91 Z1385 91),Z5840,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2284 37),(R (R Z6867 u108 108) u119 119),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3277,(R (R Z7355 u98 98) u108 108),Z3277,Z3277⟩⟩,⟨⟨Z733,Z4942,Z733,Z733⟩,⟨Z1543,(R Z6092 u118 118),Z1543,Z1543⟩,⟨Z2439,(R Z6957 u119 119),Z2439,Z2439⟩,⟨Z3570,Z7513,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3835,(R (R (R Z7768 u98 98) u119 119) u128 128),Z141⟩,⟨Z929,Z5372,Z929,Z929⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R Z6590 u118 118),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R Z2829 u56 56),Z7122,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z500,Z4248,Z500,Z500⟩,⟨(R u88 (R u85 Z1177 85) 88),Z5729,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6772 u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z3106 57),(R (R Z7255 u98 98) u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z675,Z4584,Z675,Z675⟩,⟨(R u91 Z1422 91),Z5955,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2330,(R Z6891 u98 98),Z2330,Z2330⟩,⟨Z3357,(R Z7385 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z766,Z5026,Z766,Z766⟩,⟨(R u27 Z1566 27),Z6148,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R (R Z7000 u98 98) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3615,Z7534,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R (R Z7690 u98 98) u108 108),(R u65 Z19 65)⟩,⟨(R u8 Z792 8),Z5149,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u88 Z1640 88),(R Z6309 u98 98),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R Z7035 u118 118) u128 128),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u8 Z261 8),Z3887,(R (R (R Z7831 u108 108) u118 118) u128 128),(R u8 Z261 8)⟩,⟨Z985,Z5431,Z985,Z985⟩,⟨(R u37 Z1910 37),(R (R Z6706 u118 118) u128 128),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u121 Z2943 121),(R (R Z7157 u108 108) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4376,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5769,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2224,Z6801,Z2224,Z2224⟩,⟨Z3175,(R (R Z7292 u119 119) u128 128),Z3175,Z3175⟩⟩,⟨⟨Z697,Z4664,Z697,Z697⟩,⟨Z1496,(R Z6021 u119 119),Z1496,Z1496⟩,⟨Z2376,Z6917,Z2376,Z2376⟩,⟨Z3415,(R Z7442 u119 119),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R Z7721 u119 119),(R u1 Z40 1)⟩,⟨(R Z824 u72 72),Z5182,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1734,Z6378,Z1734,Z1734⟩,⟨(R u52 Z2661 52),(R Z7058 u98 98),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u8 Z358 8),Z4112,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u85 Z1086 85),Z5489,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6729 u119 119),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2975 121),Z7188,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z596,Z4448,Z596,Z596⟩,⟨Z1357,Z5799,Z1357,Z1357⟩,⟨Z2241,(R (R Z6845 u98 98) u118 118),Z2241,Z2241⟩,⟨Z3234,(R Z7317 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z714,Z4727,Z714,Z714⟩,⟨Z1516,(R Z6063 u98 98),Z1516,Z1516⟩,⟨Z2415,Z6940,Z2415,Z2415⟩,⟨Z3491,(R (R Z7472 u108 108) u119 119),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R (R (R Z7751 u98 98) u108 108) u118 118),(R u1 Z101 1)⟩,⟨Z901,Z5326,Z901,Z901⟩,⟨Z1818,(R Z6534 u98 98),Z1818,Z1818⟩,⟨Z2758,Z7084,Z2758,Z2758⟩⟩,⟨⟨Z478,Z4184,Z478,Z478⟩,⟨(R u85 Z1127 85),Z5632,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2106 121),Z6750,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7238 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z644,Z4532,Z644,Z644⟩,⟨(R u91 Z1391 91),Z5845,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2294 37),(R Z6872 u119 119),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3286 u56 56),(R (R Z7360 u98 98) u119 119),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z751,Z4960,Z751,Z751⟩,⟨Z1547,(R Z6096 u119 119),Z1547,Z1547⟩,⟨Z2447,(R Z6985 u108 108),Z2447,Z2447⟩,⟨Z3578,(R Z7519 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z165,Z3854,(R (R Z7780 u108 108) u119 119),Z165⟩,⟨Z933,Z5381,Z933,Z933⟩,⟨(R u37 Z1880 37),(R Z6598 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2915 57),(R Z7127 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z506,Z4272,Z506,Z506⟩,⟨(R u85 Z1188 85),Z5736,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2168 u98 98),(R Z6778 u128 128),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3132 121),(R Z7262 u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z679,Z4596,Z679,Z679⟩,⟨(R u91 Z1426 91),Z5970,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,Z6896,Z2336,Z2336⟩,⟨Z3375,(R (R Z7396 u118 118) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z772,Z5035,Z772,Z772⟩,⟨(R u91 Z1585 91),(R Z6164 u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R Z7006 u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3619,(R Z7546 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R (R Z7695 u98 98) u119 119),(R u65 Z25 65)⟩,⟨Z796,Z5154,Z796,Z796⟩,⟨(R u88 Z1649 88),(R Z6322 u108 108),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u52 Z2601 52),Z7039,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4052,(R Z7836 u128 128),(R (R Z297 u69 69) u72 72)⟩,⟨(R u52 Z1009 52),Z5441,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1914 37),Z6713,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u57 Z2947 57),(R Z7162 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,Z4392,Z565,Z565⟩,⟨Z1329,Z5774,Z1329,Z1329⟩,⟨Z2228,(R Z6829 u98 98),Z2228,Z2228⟩,⟨Z3183,Z7298,Z3183,Z3183⟩⟩,⟨⟨Z701,Z4671,Z701,Z701⟩,⟨Z1503,(R Z6026 u128 128),Z1503,Z1503⟩,⟨Z2380,Z6923,Z2380,Z2380⟩,⟨Z3433,(R Z7447 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R Z7726 u128 128),(R u1 Z44 1)⟩,⟨(R Z829 u72 72),Z5220,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1765,(R Z6393 u119 119),Z1765,Z1765⟩,⟨(R (R u52 Z2668 52) u56 56),(R Z7066 u119 119),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4136,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5497,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1999 101),Z6733,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2979 121),(R Z7195 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z608,Z4472,Z608,Z608⟩,⟨(R u27 Z1377 27),Z5805,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2245,Z6850,Z2245,Z2245⟩,⟨(R (R Z3262 u119 119) u128 128),Z7344,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z719,Z4905,Z719,Z719⟩,⟨Z1525,(R Z6074 u108 108),Z1525,Z1525⟩,⟨Z2430,(R Z6945 u128 128),Z2430,Z2430⟩,⟨Z3536,(R Z7478 u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R (R Z7756 u98 98) u118 118),(R u65 Z116 65)⟩,⟨Z909,Z5346,Z909,Z909⟩,⟨(R u52 Z1826 52),(R Z6552 u98 98),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2774 u56 56),Z7089,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z483,Z4204,Z483,Z483⟩,⟨(R u88 Z1135 88),Z5671,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2128,(R Z6757 u108 108),Z2128,Z2128⟩,⟨(R u52 Z3072 52),(R Z7245 u118 118),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R Z666 u69 69),Z4552,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),Z5852,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),(R Z6877 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3322,(R Z7367 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z755,Z5014,Z755,Z755⟩,⟨Z1551,Z6112,Z1551,Z1551⟩,⟨(R Z2460 u40 40),(R Z6990 u119 119),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3593,(R (R Z7524 u98 98) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z182,Z3861,(R Z7789 u119 119),Z182⟩,⟨(R u27 Z941 27),Z5401,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),(R (R Z6646 u108 108) u119 119),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2931 121),(R Z7132 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z510,Z4288,Z510,Z510⟩,⟨(R u88 Z1238 88),Z5744,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2175,Z6784,Z2175,Z2175⟩,⟨(R u121 Z3142 121),(R Z7273 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z683,Z4612,Z683,Z683⟩,⟨(R u91 Z1430 91),Z5987,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,Z6901,Z2348,Z2348⟩,⟨Z3382,Z7402,Z3382,Z3382⟩⟩,⟨⟨Z776,Z5063,Z776,Z776⟩,⟨(R u91 Z1592 91),(R Z6196 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2544 52),(R Z7017 u108 108),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3635,(R (R Z7551 u108 108) u128 128),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35672 ok35672)
