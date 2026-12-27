import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s42760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372081034554964132026) (lf 7305631313796454940698) (lf 57349)) (node (lf 123705863938201) (lf 1080962876280012852) (lf 9445804936808404729936) (lf 123705863938201)) (node (lf 9224227824150620029082) (lf 9298276011418640646208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862863) (lf 6051198663690790535176) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 96217938927759) (lf 141304358772929) (lf 8781388857392947822624) (lf 96217938927759)) (node (lf 57727112224777) (lf 8486258964412544385052) (lf 57727112224777) (lf 57727112224777)) (node (lf 70922862469153) (lf 806229005224329230) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443547813) (lf 8191201120230085984264) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268893319) (lf 3326251) (lf 8781496945983028166692) (lf 10268893319)) (node (lf 61026184060971) (lf 7084333443002902364200) (lf 61026184060971) (lf 61026184060971)) (node (lf 14966989007) (lf 936836688792412192) (lf 14966989007) (lf 14966989007)) (node (lf 16980517099) (lf 8117306060842591354894) (lf 16980517099) (lf 16980517099))) (node (node (lf 12684861595) (lf 3457393) (lf 8191246178216592326704) (lf 12684861595)) (node (lf 33538661720085) (lf 8265042159511796252716) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150857) (lf 936852081955274803) (lf 14430150857) (lf 14430150857)) (node (lf 1007733) (lf 7305631310497920057364) (lf 1007733) (lf 1007733)))) (node (node (node (lf 4764803079) (lf 16980549821) (lf 7674611231267590848538) (lf 4764803079)) (node (lf 11476983971) (lf 1117015862554853472) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311917) (lf 8486529217773582450784) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329633) (lf 7305604282303086018568) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 114909770817679) (lf 3227907) (lf 8781442900588476366880) (lf 114909770817679)) (node (lf 8560118005452542083208) (lf 8264979100320919928860) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15302557896) (lf 1112516660839645198) (lf 15302557896) (lf 15302557896)) (node (lf 1908841) (lf 8560280116893024223240) (lf 1908841) (lf 1908841))) (node (node (lf 10330428900450345598984) (lf 3440955) (lf 9445723847825856102436) (lf 10330428900450345598984)) (node (lf 131403384938639) (lf 8855274917277769089064) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353737) (lf 806241101328810020) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574767) (lf 7674638246268285353998) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 18144022454287) (lf 3309953) (lf 8781695110963702595632) (lf 18144022454287)) (node (lf 1515671) (lf 8855301942174068244526) (lf 1515671) (lf 1515671)) (node (lf 1008923978503880856) (lf 1112516664597741638) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1728691) (lf 6494019607249497178132) (lf 1728691) (lf 1728691)))) (node (node (node (lf 40134926082057) (lf 9445881521099734106302) (lf 8560136011600552755226) (lf 40134926082057)) (node (lf 88255274414894044227608580) (lf 7084306412609045069848) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472885) (lf 9372081032898448162936) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101304993) (lf 8781370829800298774536) (lf 15101304993) (lf 15101304993))) (node (node (lf 5570207763) (lf 3293455) (lf 8560226086891635212320) (lf 5570207763)) (node (lf 102815948431523) (lf 6862963501421172195358) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035945575865442438) (lf 1112503467102568468) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731139051561) (lf 7674512145478718750734) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1270031589472165906) (lf 3211601) (lf 8560136020396645777450) (lf 1270031589472165906)) (node (lf 62126769446957) (lf 8855446054063609479208) (lf 62126769446957) (lf 62126769446957)) (node (lf 981902380739747986) (lf 1153019921904435236) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372026984762365821102) (lf 8560181040999756775438) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606352326799) (lf 1008893187614048286) (lf 8781641074365243818044) (lf 122606352326799)) (node (lf 4362543129) (lf 8855274923874838855732) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 1112511168515915868) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 7305757411287486660628) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 900812294115631238) (lf 70926889590881) (lf 8781641055673546145818) (lf 900812294115631238)) (node (lf 11745435815) (lf 9372026936926361485336) (lf 11745435815) (lf 11745435815)) (node (lf 12953575599) (lf 1112492471180820488) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 8117333079141820743688) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237074) (lf 3178785) (lf 8560054952304818077732) (lf 83418980840616371656237074)) (node (lf 11611234469) (lf 9371954882630858309662) (lf 11611234469) (lf 11611234469)) (node (lf 1712329) (lf 1112503467505221658) (lf 1712329) (lf 1712329)) (node (lf 132506789159081) (lf 6051252710184853962766) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 18143888236565) (lf 3293535) (lf 8781641064469639168042) (lf 18143888236565)) (node (lf 106114751766673) (lf 8486285994806401679404) (lf 106114751766673) (lf 106114751766673)) (node (lf 2007253) (lf 936845484885434416) (lf 2007253) (lf 2007253)) (node (lf 17248952559) (lf 9445777878926756741134) (lf 17248952559) (lf 17248952559))) (node (node (lf 53330676293663) (lf 864785696119324716) (lf 9445723866517553774662) (lf 53330676293663)) (node (lf 34638710399003) (lf 8486367067296275890234) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053717661) (lf 5460875831733246869512) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249018041) (lf 8781587009179482718228) (lf 17249018041) (lf 17249018041))))) (node (node (node (node (lf 286727) (lf 14020102025499227619388) (lf 8560009910810986151962) (lf 286727)) (node (lf 106113677861009) (lf 1008908580776837178) (lf 8781695135152958406748) (lf 106113677861009)) (node (lf 35738222026805) (lf 8486529204579442917448) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 7305577260705321746440) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 783713206245908614) (lf 141304224686273) (lf 7674611234566125731872) (lf 783713206245908614)) (node (lf 97318121824393) (lf 6420241642551826022428) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691323553) (lf 806237801317482510) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 7674737322161552801800) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14429708439) (lf 3244337) (lf 8191246171619522560036) (lf 14429708439)) (node (lf 61026049810447) (lf 8412499016312405999656) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040714439) (lf 990890335050367008) (lf 16040714439) (lf 16040714439)) (node (lf 16980517093) (lf 9445471634152094990350) (lf 16980517093) (lf 16980517093))) (node (node (lf 103914654638229) (lf 3252619) (lf 8117504237917893689392) (lf 103914654638229)) (node (lf 103916265447589) (lf 8412724198492798189612) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255833) (lf 990895284127760444) (lf 15101255833) (lf 15101255833)) (node (lf 2056437) (lf 8560009907512451268628) (lf 2056437) (lf 2056437)))) (node (node (node (lf 9597689991) (lf 70927023726687) (lf 6936768489915630878746) (lf 9597689991)) (node (lf 29139809902627) (lf 1135039057157390448) (lf 29139809902627) (lf 29139809902627)) (node (lf 95509714816837451367415836) (lf 9298240000213807661152) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010214945) (lf 8559982879317617229832) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 14026940553) (lf 3547567) (lf 8117414157129253093408) (lf 14026940553)) (node (lf 25841543503907) (lf 8855337961075482624028) (lf 25841543503907) (lf 25841543503907)) (node (lf 1867988) (lf 806229005626982420) (lf 1867988) (lf 1867988)) (node (lf 57731273498665) (lf 8781650052977196253192) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10268893321) (lf 3277117) (lf 9445777891021384646692) (lf 10268893321)) (node (lf 8781442908838841073806) (lf 8855301938875533361192) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080987069898670280) (lf 1112497970618089508) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13503584177088541540398) (lf 8781442890692871716878) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 34636831121423) (lf 837753103238774808) (lf 8117459208518689669180) (lf 34636831121423)) (node (lf 1466519) (lf 9150485876150976970798) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 1153057307581481030) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131109) (lf 8117333085738890510356) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 79791760605869319544422404) (lf 2105473) (lf 8117459189826991996954) (lf 79791760605869319544422404)) (node (lf 125905692598437) (lf 6420241640352802766872) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971885) (lf 1112470480947937288) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101206689) (lf 6936714436824497684488) (lf 15101206689) (lf 15101206689))) (node (node (lf 10403094675) (lf 3227925) (lf 8560280130087163756576) (lf 10403094675)) (node (lf 1053937981860438178) (lf 8855211861385427648542) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729259986953) (lf 1044933529773604884) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 8781316789903305113614) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87421711769747) (lf 3342673) (lf 8117459198623085019178) (lf 87421711769747)) (node (lf 11216124826914795126824) (lf 8855464068462118993960) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1531287651155091538) (lf 936847140192911402) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 70926084202601) (lf 8191291195521168441358) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122606218076303) (lf 864783497096069160) (lf 9445732868219250393148) (lf 122606218076303)) (node (lf 12416622761) (lf 8855301945472603127860) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 1112516666074136668) (lf 8389369941) (lf 8389369941)) (node (lf 991351) (lf 8560136008302017871892) (lf 991351) (lf 991351)))) (node (node (node (lf 11544002704) (lf 70926889394241) (lf 9445732849527552720922) (lf 11544002704)) (node (lf 15503515811) (lf 7084261378811794538524) (lf 15503515811) (lf 15503515811)) (node (lf 12819325087) (lf 936847137911209992) (lf 12819325087) (lf 12819325087)) (node (lf 15638241507) (lf 9445498652451324379144) (lf 15638241507) (lf 15638241507))) (node (node (lf 117108525670547) (lf 3326241) (lf 7305703376888051138596) (lf 117108525670547)) (node (lf 1417387) (lf 7084324435803647606824) (lf 1417387) (lf 1417387)) (node (lf 1646729) (lf 1044933530176258074) (lf 1646729) (lf 1646729)) (node (lf 9150666052579047833768) (lf 7305631307199385174030) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 51129237069845) (lf 3408231) (lf 8781695107665167712298) (lf 51129237069845)) (node (lf 132504104607889) (lf 7379508371979579588652) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832803989) (lf 990890336124108848) (lf 14832803989) (lf 14832803989)) (node (lf 141303419363537) (lf 6272586620770541846548) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 53330676293657) (lf 864786795630952494) (lf 8781695123058330501190) (lf 53330676293657)) (node (lf 67623924883483) (lf 9372026955618059157562) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135028616763703452) (lf 6272532570977943535624) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8523849851) (lf 8781641052375011262484) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335431) (lf 17249050875) (lf 6936714446720102334490) (lf 1335431)) (node (lf 1335331) (lf 1080969473349779520) (lf 9445777922907221852254) (lf 1335331)) (node (lf 33539064504365) (lf 9150620998433449492552) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918370892693662) (lf 8559955857719852957704) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 927837191354310790) (lf 9482770506747171700960) (lf 8781415878990712094752) (lf 927837191354310790)) (node (lf 101716168319113) (lf 7084333436405832597532) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115288670369) (lf 846775145766289422) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 18143619768341) (lf 3424565) (lf 8117504231320823922724) (lf 18143619768341)) (node (lf 131403519221931) (lf 9297942731852075089960) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040714383) (lf 1112516662047604768) (lf 16040714383) (lf 16040714383)) (node (lf 138554573144292) (lf 7674611224670521081870) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 121508719763613) (lf 3187075) (lf 9445669811227397324848) (lf 121508719763613)) (node (lf 9002857885867424759972) (lf 9150666019036560490540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 1153024870713393212) (lf 15101239449) (lf 15101239449)) (node (lf 2056439) (lf 6936714443421567451156) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134610055) (lf 115457138711704186634616894) (lf 8191147086930162090010) (lf 10134610055)) (node (lf 55528357437477) (lf 6198808653873847435288) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665325) (lf 9372081019704308629600) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025212065) (lf 6272613635771236352008) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 97317584773257) (lf 3227913) (lf 9445579730438756728864) (lf 97317584773257)) (node (lf 10994520702001000833058) (lf 6346436652957855711262) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1468220762355195910) (lf 806237801720135700) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 66527500755017) (lf 9445804897225986129928) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12416393365) (lf 3440961) (lf 8117360119431282688042) (lf 12416393365)) (node (lf 1450033) (lf 8265042157312772997160) (lf 1450033) (lf 1450033)) (node (lf 1080987069898621072) (lf 1112510065246175268) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 140203907735759) (lf 8117414147233648443406) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 52231030431759) (lf 810733704497758236) (lf 9445624781828193304636) (lf 52231030431759)) (node (lf 1368215) (lf 8486529190285791756334) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 1112511167710609488) (lf 14832853147) (lf 14832853147)) (node (lf 8389566517) (lf 6936768486617095995412) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 92918464454791) (lf 70927023841345) (lf 9445624763136495632410) (lf 92918464454791)) (node (lf 1026915284316102818) (lf 9297933715856727310360) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9298023808194401632412) (lf 1112477078017802248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 8191093033839028895752) (lf 6913040483) (lf 6913040483))) (node (node (lf 7748434236364146507923) (lf 3408153) (lf 9445732852826087604256) (lf 7748434236364146507923)) (node (lf 1417261) (lf 8264925058224903012382) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1112477079225761818) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 6272586617472006963214) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 120409073885339) (lf 3359063) (lf 9445624771932588654634) (lf 120409073885339)) (node (lf 132503030849709) (lf 9298194933431208296488) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804051) (lf 1112510065648828458) (lf 14832804051) (lf 14832804051)) (node (lf 70926084202545) (lf 8191345238716696985614) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7010483411371519295630) (lf 1035920282936459304) (lf 8117504250012521594950) (lf 7010483411371519295630)) (node (lf 12953526425) (lf 8486403092794760036404) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 1112516666208354398) (lf 139103322218715) (lf 139103322218715)) (node (lf 2040055) (lf 8117459186528457113620) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409180) (lf 70926084087873) (lf 6272631663363885400096) (lf 1409180)) (node (lf 1384489) (lf 6420223628153316507676) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 1112510063367127048) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 8117360100739585015816) (lf 16443580645) (lf 16443580645))) (node (node (lf 954848893111279762) (lf 3260709) (lf 8560081973902582349860) (lf 954848893111279762)) (node (lf 12685025453) (lf 8412490009113151242280) (lf 12685025453) (lf 12685025453)) (node (lf 128107132035209) (lf 1112479278651703328) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056427) (lf 8560009904213916385294) (lf 2056427) (lf 2056427))) (node (node (lf 51131384602653) (lf 3309929) (lf 7674692308155511570480) (lf 51131384602653)) (node (lf 417811) (lf 9297969755648862617644) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 1044933531652653104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175145137) (lf 7674539170375017906196) (lf 16175145137) (lf 16175145137))) (node (node (lf 10625756967207516225560) (lf 1080959577745129518) (lf 8560280156475442823248) (lf 10625756967207516225560)) (node (lf 103916399583387) (lf 8486511185782886891584) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001951) (lf 7674485120582419595272) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 9445732846229017837588) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 2483101701) (lf 17249050869) (lf 8560027925209495666714) (lf 2483101701)) (node (lf 6644129827) (lf 1080973871396290632) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860061) (lf 8855446078252865290324) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 6051225685288554807304) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 14026940559) (lf 9482770504547611443392) (lf 7674638256163890004000) (lf 14026940559)) (node (lf 128105521160329) (lf 7379508363183486566428) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595480224) (lf 1112503466699915278) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 8560226073697495678984) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 31338296188949) (lf 3424567) (lf 9445669804630327558180) (lf 31338296188949)) (node (lf 131403384971431) (lf 8855247895680004816936) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756680) (lf 1112519960582537248) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 138554573095084) (lf 8781415869095107444750) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14832607389) (lf 3441021) (lf 9445723854422925869104) (lf 14832607389)) (node (lf 93696104730989123072213014) (lf 7084360467899201519662) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101141145) (lf 990900781685899334) (lf 15101141145) (lf 15101141145)) (node (lf 2056403) (lf 8191093040436098662420) (lf 2056403) (lf 2056403)))) (node (node (node (lf 13356032135) (lf 141304358887615) (lf 7305757414586021543962) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 7084261376612771282968) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100906021037) (lf 9150666050922397696102) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490641) (lf 7674566185375712411656) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7674638256168252850312) (lf 3162383) (lf 8560181050895361425440) (lf 7674638256168252850312)) (node (lf 1342104577880973346) (lf 8264898036627138740254) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1035945575865450695) (lf 1112492471986126868) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129454227529) (lf 6272559595874242691086) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12416393353) (lf 3227975) (lf 7305757423382114566186) (lf 12416393353)) (node (lf 62125695688745) (lf 9150485872852442087464) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 1044925281490239524) (lf 14295916691) (lf 14295916691)) (node (lf 140203773255855) (lf 9445579720543152078862) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 122606352326811) (lf 774706006990356510) (lf 8781587031169715273788) (lf 122606352326811)) (node (lf 1515577) (lf 9150620984139798331438) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 1112519963803762768) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 8191147083631627206676) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 110511187435657) (lf 70927023743073) (lf 8781587012478017601562) (lf 110511187435657)) (node (lf 3154452519) (lf 7084387477402337886232) (lf 3154452519) (lf 3154452519)) (node (lf 8523358271) (lf 1112482575576023048) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 6494019600652427411464) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801122323) (lf 3277083) (lf 6936741473815424745508) (lf 46732801122323)) (node (lf 33538393350181) (lf 7084387480700872769566) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 1112485875318915098) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404841) (lf 7674539167076483022862) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 981886983952629915) (lf 3342685) (lf 8781587021274110623786) (lf 981886983952629915)) (node (lf 106114751783057) (lf 6641611587432091074604) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916693) (lf 846775148047990832) (lf 14295916693) (lf 14295916693)) (node (lf 62129454063665) (lf 8560289127390813863950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191210140627843072142) (lf 1144006673993547816) (lf 9445669823322025230406) (lf 8191210140627843072142)) (node (lf 16711622809) (lf 8855473082258443518004) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 1153057309192093790) (lf 139103053766813) (lf 139103053766813)) (node (lf 2039929) (lf 9445624759837960749076) (lf 2039929) (lf 2039929)))) (node (node (node (lf 148437157003279) (lf 141304359002337) (lf 7674584212968361459744) (lf 148437157003279)) (node (lf 31339370061861) (lf 7379454319987958022172) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738222010417) (lf 1071955126732570632) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241445) (lf 9445525674049088651272) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080579607) (lf 3195179) (lf 7674692301558441803812) (lf 2080579607)) (node (lf 1417381) (lf 9297933724652820332584) (lf 1417381) (lf 1417381)) (node (lf 1925339) (lf 846775146974248992) (lf 1925339) (lf 1925339)) (node (lf 16040943787) (lf 6493992582353198022670) (lf 16040943787) (lf 16040943787))) (node (node (lf 121506840682651) (lf 3244399) (lf 8781496952580097933360) (lf 121506840682651)) (node (lf 1466515) (lf 8265006130714777223212) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 1153019922709741616) (lf 14967038151) (lf 14967038151)) (node (lf 141303419314385) (lf 9445426601454356086804) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88521357598865) (lf 864790094165835828) (lf 8781650092559614853200) (lf 88521357598865)) (node (lf 138001528610987) (lf 9371954901322555981888) (lf 138001528610987) (lf 138001528610987)) (node (lf 1576312652513853470) (lf 8781289765007005958152) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 17114816731) (lf 6051252716781923729434) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 155653) (lf 2072701) (lf 7674566195271317061658) (lf 155653)) (node (lf 106113677893777) (lf 1135006071808557108) (lf 8560289170271767347292) (lf 106113677893777)) (node (lf 9224218816401005428890) (lf 9372062987713613070400) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025097375) (lf 6272559592575707807752) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 113810124972175) (lf 141304224751857) (lf 9445471644047699640352) (lf 113810124972175)) (node (lf 57727649128457) (lf 8855193845887406506012) (lf 57727649128457) (lf 57727649128457)) (node (lf 96718788228421268288241712) (lf 806232303759261710) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 8560136001704948105224) (lf 1892455) (lf 1892455))) (node (node (lf 10671546515) (lf 3440943) (lf 9445579732637779984420) (lf 10671546515)) (node (lf 61026184060943) (lf 7379481348182792060968) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730831) (lf 936847139521822752) (lf 16040730831) (lf 16040730831)) (node (lf 16980467941) (lf 8191093037137563779086) (lf 16980467941) (lf 16980467941))) (node (node (lf 14832345243) (lf 3482023) (lf 8560181059691454447664) (lf 14832345243)) (node (lf 64325524299797) (lf 8855337969871575646252) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711868629) (lf 936852088599216188) (lf 16711868629) (lf 16711868629)) (node (lf 958547) (lf 7674566191972782178324) (lf 958547) (lf 958547)))) (node (node (node (lf 1543626759) (lf 16980353213) (lf 8117333089037425393690) (lf 1543626759)) (node (lf 15235113123) (lf 1144037460319125600) (lf 15235113123) (lf 15235113123)) (node (lf 68723839311901) (lf 8855464099248444571744) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 7674539163777948139528) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 114910844559503) (lf 3260675) (lf 9445525687243228184608) (lf 114910844559503)) (node (lf 8560118009301034123400) (lf 8855274910680699322396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1736904) (lf 1071955127135223822) (lf 1736904) (lf 1736904)) (node (lf 62129454243941) (lf 8781641045777941495816) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84122774184073) (lf 3522875) (lf 8560289139485441769508) (lf 84122774184073)) (node (lf 131404458745999) (lf 9371783751342576058408) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085524113) (lf 1112485875990003748) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438291503) (lf 8117360104038119899150) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 34636831121435) (lf 756688309945958424) (lf 9445777897618454413360) (lf 34636831121435)) (node (lf 2023609) (lf 9150449847353957941294) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 1071965574978715718) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9224480056518695862450) (lf 6936741465019331723284) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 9740061028098481635332) (lf 9445881521099733975230) (lf 8781496940485470027802) (lf 9740061028098481635332)) (node (lf 125905424130211) (lf 8486258962213521129496) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557073053) (lf 806222407751811080) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474257) (lf 9445453616455050592264) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1812127763) (lf 3326223) (lf 8781587015776552484896) (lf 1812127763)) (node (lf 129205167038635) (lf 7084324430306089467934) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 990890334245060628) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8117234003248553295886) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1270046982769180699) (lf 3244369) (lf 8781496949281563050026) (lf 1270046982769180699)) (node (lf 62126769446953) (lf 9298167911833444024360) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 806241101731463210) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 8781541969884674048014) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122608365609119) (lf 783718703803252776) (lf 9445723861019995635772) (lf 122608365609119)) (node (lf 8120705081) (lf 7896071253637961613364) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 1044956066809086003) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547861) (lf 7674692292762348781588) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 900812294652502150) (lf 70926889590849) (lf 9445723842328297963546) (lf 900812294652502150)) (node (lf 11342766215) (lf 6198817663272125448220) (lf 11342766215) (lf 11342766215)) (node (lf 12953575583) (lf 891811141637423112) (lf 12953575583) (lf 12953575583)) (node (lf 1603345245998456930) (lf 8191120055436793167880) (lf 1603345245998456930) (lf 1603345245998456930))) (node (node (lf 83418980840616371454885892) (lf 3211553) (lf 8781415881189735350308) (lf 83418980840616371454885892)) (node (lf 11611234469) (lf 6420241649148895789096) (lf 11611234469) (lf 11611234469)) (node (lf 15638077641) (lf 990890334647713818) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 6272613639069771235342) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 33537319477275) (lf 3318163) (lf 8560289142783976652842) (lf 33537319477275)) (node (lf 106114751733905) (lf 9150368781461153497132) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745045) (lf 936847140595564592) (lf 1745045) (lf 1745045)) (node (lf 16175194321) (lf 9445804900524521013262) (lf 16175194321) (lf 16175194321))) (node (node (lf 35736342732825) (lf 900814493138354220) (lf 8560289158177139441734) (lf 35736342732825)) (node (lf 33539064422427) (lf 8855301948771138011194) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520916) (lf 5682236760618164142088) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16712016057) (lf 9445669795834234535956) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 286739) (lf 14020102025499227422780) (lf 8781370839695903424538) (lf 286739)) (node (lf 123708011454609) (lf 1135009370343440442) (lf 9445777921807710224476) (lf 123708011454609)) (node (lf 35738222026797) (lf 8855464086054305038408) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265145767599913156766) (lf 7674512142180183867400) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 927828394321764486) (lf 141304224555201) (lf 8117333092335960277024) (lf 927828394321764486)) (node (lf 128104447402121) (lf 6641602571436743295004) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744801) (lf 1112482575978676238) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118798886) (lf 8117459179931387346952) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14429642887) (lf 3260721) (lf 8560181053094384680996) (lf 14429642887)) (node (lf 91277957943850287122169894) (lf 8486285992607378423848) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 1112510064977739808) (lf 13893165199) (lf 13893165199)) (node (lf 16175112365) (lf 6494019603950962294798) (lf 16175112365) (lf 16175112365))) (node (node (lf 121506840682645) (lf 3408249) (lf 8191291214212866113584) (lf 121506840682645)) (node (lf 101716973625493) (lf 8486511174787770613804) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868617) (lf 999902483382517820) (lf 16711868617) (lf 16711868617)) (node (lf 2007267) (lf 8781370836397368541204) (lf 2007267) (lf 2007267)))) (node (node (node (lf 10134560903) (lf 69827243663455) (lf 7305703371390492999706) (lf 10134560903)) (node (lf 29140078338083) (lf 1144046256412147824) (lf 29140078338083) (lf 29140078338083)) (node (lf 95509714830349899516968988) (lf 9372026976508780085344) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321437) (lf 8781343808202534502408) (lf 15101321437) (lf 15101321437))) (node (node (lf 11879587985) (lf 3383707) (lf 8191201133424225517600) (lf 11879587985)) (node (lf 32438747504683) (lf 8412724189696705167388) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630279) (lf 806232304161914900) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 9445732839631948070920) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805780629) (lf 3309885) (lf 6936768498711723900970) (lf 10805780629)) (node (lf 8781505959783715651726) (lf 9150449844055423057960) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1008921229322158224) (lf 936847139790258212) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140203907735787) (lf 9445525677347623534606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 52229017165839) (lf 1008889889079164952) (lf 8191246184813662093372) (lf 52229017165839)) (node (lf 1564839) (lf 8486511175887282241582) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 990906279244038224) (lf 14967087323) (lf 14967087323)) (node (lf 8121131061) (lf 8560054943508725055508) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 9740205152083657170950) (lf 70927023841401) (lf 8191246166121964421146) (lf 9740205152083657170950)) (node (lf 125906229469349) (lf 6641602569237720039448) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 806229004821676040) (lf 139100905971869) (lf 139100905971869)) (node (lf 17248821409) (lf 7305649318299359805448) (lf 17248821409) (lf 17248821409))) (node (node (lf 14161191059) (lf 3277077) (lf 8781641058972081029152) (lf 14161191059)) (node (lf 1053944579064430763) (lf 9150359766565317345310) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729796874249) (lf 1112516661242298388) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 9445399576558056931342) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 102815008792731) (lf 3391829) (lf 8191246174918057443370) (lf 102815008792731)) (node (lf 11216124835161333678124) (lf 9150611973642008690728) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531274456545771540) (lf 936842188968034346) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 62129856913489) (lf 8560226076996030562318) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122608365592731) (lf 900812294115098664) (lf 8781695117560772362300) (lf 122608365592731)) (node (lf 12416622745) (lf 9298023803242437673012) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 1071977669606621276) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 8781496937186935144468) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1278096) (lf 70926621089889) (lf 8781695098869074690074) (lf 1278096)) (node (lf 11745419399) (lf 8264852999531353325596) (lf 11745419399) (lf 11745419399)) (node (lf 17114325179) (lf 936823497270362120) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 6936768480020026228744) (lf 1876195) (lf 1876195))) (node (node (lf 117110136316053) (lf 3178789) (lf 7674638258362913259556) (lf 117110136316053)) (node (lf 11879686309) (lf 7379472340983537303592) (lf 11879686309) (lf 11879686309)) (node (lf 15638012041) (lf 1071955127940530202) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052578913616040) (lf 7674566188674247294990) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 51131384569883) (lf 3178857) (lf 9445777894319919530026) (lf 51131384569883)) (node (lf 8855301943827497320616) (lf 8264952087519248678956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 134705007206549) (lf 1112510066051481648) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507191877809) (lf 6493947549655459119124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10625612834976808796184) (lf 900815592649981998) (lf 9445777909713082318918) (lf 10625612834976808796184)) (node (lf 94905178124558541550665770) (lf 8265042170506912530496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232471708) (lf 6493893499862860808200) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615675) (lf 9445723839029763080212) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335443) (lf 141304224768189) (lf 7305649328194964455450) (lf 1335443)) (node (lf 2617548835) (lf 1116998270368809024) (lf 9445804944504986124382) (lf 2617548835)) (node (lf 33539064504349) (lf 9150666034429723279432) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371950412022486253726) (lf 8781316786604770230280) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9731956873) (lf 9482770506747171700928) (lf 9445498665645463912480) (lf 9731956873)) (node (lf 128104447385737) (lf 8264925057125391384604) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197695649) (lf 891811142040076302) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 9445624753240890982408) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 13745439023113) (lf 3522869) (lf 8191291207615796346916) (lf 13745439023113)) (node (lf 105015240155279) (lf 9371729708147047514152) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125265038) (lf 1071944679626792992) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957100675244) (lf 8117333082440355627022) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 12684861589) (lf 3219847) (lf 8191345257408394657840) (lf 12684861589)) (node (lf 9002857885867424759956) (lf 9298239971626505338924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711852233) (lf 1153057306910392380) (lf 16711852233) (lf 16711852233)) (node (lf 2023635) (lf 7305649324896429572116) (lf 2023635) (lf 2023635)))) (node (node (node (lf 11208351879) (lf 141304358985967) (lf 8560081968405024210970) (lf 11208351879)) (node (lf 55528894308389) (lf 6641530511643681980440) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665309) (lf 8855473108646722584676) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321425) (lf 6493974564656153624584) (lf 15101321425) (lf 15101321425))) (node (node (lf 114909770817673) (lf 3260681) (lf 7674737335355692335136) (lf 114909770817673)) (node (lf 1342097980676988962) (lf 6420223629252828135454) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1468229558448218118) (lf 806241100255068180) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66527500754985) (lf 5682263785514463297550) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 101715631349897) (lf 3547567) (lf 8191147095726255112234) (lf 101715631349897)) (node (lf 26941189365801) (lf 8412616109902717845544) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 999897534573559844) (lf 5839167571) (lf 5839167571)) (node (lf 132507191861423) (lf 8191201123528620867598) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 86441664369572614550798358) (lf 837755302262030364) (lf 8117504244514963456060) (lf 86441664369572614550798358)) (node (lf 2023591) (lf 9150611976940543574062) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 1044949474772582480) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 7305703368091958116372) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 110510650499207) (lf 70927023808625) (lf 8117504225823265783834) (lf 110510650499207)) (node (lf 1026919682362613922) (lf 8264925054926368129048) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9298010295745849426076) (lf 806234502379896840) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 8560027915313891016712) (lf 15504023779) (lf 15504023779))) (node (node (lf 1220629) (lf 3162395) (lf 8781695102167609573408) (lf 1220629)) (node (lf 26941055131685) (lf 8855220868584682405918) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 806234503587856410) (lf 13490512009) (lf 13490512009)) (node (lf 128108608659657) (lf 6493947546356924235790) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 120409073901723) (lf 3539287) (lf 8117504234619358806058) (lf 120409073901723)) (node (lf 106114751783081) (lf 9150666016837537234984) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745107) (lf 1044933531249999914) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 8560280120191559106574) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8191075032088930599054) (lf 1080956279210246184) (lf 8191291226307494019142) (lf 8191075032088930599054)) (node (lf 16711688377) (lf 8855337974269622157364) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 1071978769118249054) (lf 123709890977949) (lf 123709890977949)) (node (lf 2089207) (lf 8191246162823429537812) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1171471) (lf 116061638510497148122693696) (lf 6493992592248802672672) (lf 1171471)) (node (lf 26940786663461) (lf 6641584557038233780252) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 1112511162878771208) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 8191147077034557440008) (lf 1908965) (lf 1908965))) (node (node (lf 954862087250813074) (lf 3309861) (lf 8781442902787499622436) (lf 954862087250813074)) (node (lf 1450157) (lf 8486276985408123666472) (lf 1450157) (lf 1450157)) (node (lf 15638012041) (lf 806237802525442080) (lf 15638012041) (lf 15638012041)) (node (lf 1925291) (lf 8781370833098833657870) (lf 1925291) (lf 1925291))) (node (node (lf 51131384569877) (lf 3342697) (lf 8117414165925346115632) (lf 51131384569877)) (node (lf 1482931) (lf 7084387488397454164012) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 1112516663121346608) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248952529) (lf 8117261028144852451348) (lf 17248952529) (lf 17248952529))) (node (node (lf 10625756967207516209176) (lf 1116988374764159022) (lf 8781641085360360095824) (lf 10625756967207516209176)) (node (lf 138001394393259) (lf 8855446067257749012544) (lf 138001394393259) (lf 138001394393259)) (node (lf 69825498701855) (lf 8117206978352254140424) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 8781695095570539806740) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 2483200005) (lf 17249050845) (lf 8781388854094412939290) (lf 2483200005)) (node (lf 11208532131) (lf 1008923973939626070) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977645) (lf 9372026969911710318676) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051105) (lf 6272586614173472079880) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 88520417992841) (lf 9482761497348356702400) (lf 8117360113933724549152) (lf 88520417992841)) (node (lf 6789194545579406164104) (lf 8264952078723155656732) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933327044768) (lf 990890333842407438) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076843046387410583718) (lf 8781587002582412951560) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 31337759285257) (lf 3473719) (lf 8191345250811324891172) (lf 31337759285257)) (node (lf 105015105904783) (lf 9297969753449839362088) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858284177) (lf 1153057305031344160) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 9445498655749859262478) (lf 1957999) (lf 1957999))) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8560289146082511536176) (lf 8117414157133615939732)) (node (lf 1515699) (lf 8855247898978539700270) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 1112510067527876678) (lf 16711950489) (lf 16711950489)) (node (lf 2056371) (lf 8560027921910960783380) (lf 2056371) (lf 2056371)))) (node (node (node (lf 7305658333200028598407) (lf 140204578824415) (lf 7674692296060883664922) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 6346436649659320827928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021021) (lf 9298276037806919712880) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025113761) (lf 8117288043145546956808) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1204243) (lf 3211535) (lf 8781541979780278698016) (lf 1204243)) (node (lf 96218878664867) (lf 8855193846986918133790) (lf 96218878664867) (lf 96218878664867)) (node (lf 963883583378350214) (lf 936830091722645524) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 62129454227497) (lf 6493920524759159963662) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 6789122479188201341064) (lf 3293511) (lf 7674692304856976687146) (lf 6789122479188201341064)) (node (lf 62126769446959) (lf 8265096200508301541416) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 1112516662316040228) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017742) (lf 7674737325460087685134) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521357582479) (lf 783713206245113886) (lf 9445669817824467091516) (lf 88521357582479)) (node (lf 4362543157) (lf 9372026949020989390894) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 1153035865829670992) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 8560081965106489327636) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 110512261177481) (lf 70927023743041) (lf 9445669799132769419290) (lf 110512261177481)) (node (lf 6912598055) (lf 9297996766251510611992) (lf 6912598055) (lf 6912598055)) (node (lf 8523341883) (lf 806241099449761800) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 6936741458422261956616) (lf 15504007331) (lf 15504007331))) (node (node (lf 46732801155093) (lf 3293467) (lf 7305676355290286866468) (lf 46732801155093)) (node (lf 97318390292645) (lf 8265006123018195828766) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012103) (lf 846775146571595802) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 8117261024846317568014) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 981886983818403986) (lf 3162463) (lf 9445669807928862441514) (lf 981886983818403986)) (node (lf 132504104607919) (lf 7084333445201925619756) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810645) (lf 1112492473865175088) (lf 1810645) (lf 1810645)) (node (lf 70926083956785) (lf 8781650056275731136526) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 8191210140077751713934) (lf 783720902826508332) (lf 8191345269503022563398) (lf 8191210140077751713934)) (node (lf 9150449853405299277976) (lf 9298239976024551850036) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 1071984266676387944) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872528070710259515448) (lf 8117504222524730900500) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1215997190170861574) (lf 141304359002305) (lf 8117306070738196004896) (lf 1215997190170861574)) (node (lf 26940786647049) (lf 7822176177757792567324) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738221944865) (lf 1112519958971924488) (lf 35738221944865) (lf 35738221944865)) (node (lf 2007269) (lf 7305757404690416893960) (lf 2007269) (lf 2007269))) (node (node (lf 5838675991) (lf 3244331) (lf 8117414159328276348964) (lf 5838675991)) (node (lf 1548461) (lf 9371720700947792756776) (lf 1548461) (lf 1548461)) (node (lf 15705260238) (lf 1112492472791433248) (lf 15705260238) (lf 15705260238)) (node (lf 15772442795) (lf 6936714440123032567822) (lf 15772442795) (lf 15772442795))) (node (node (lf 10537361557) (lf 3285391) (lf 9445579739234849751088) (lf 10537361557)) (node (lf 1482805) (lf 9150449846254446313516) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 1153057306105086000) (lf 14430036119) (lf 14430036119)) (node (lf 132506789224625) (lf 6051252713483388846100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 106113677910161) (lf 900818891184865332) (lf 9445732879214366670928) (lf 106113677910161)) (node (lf 138001260044443) (lf 9150666030031676768320) (lf 138001260044443) (lf 138001260044443)) (node (lf 1576329145255452702) (lf 9445372551661757775880) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 17114816699) (lf 6272613645666841002010) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 286725) (lf 68727731888189) (lf 8117288053041151606810) (lf 286725)) (node (lf 123705863938193) (lf 864793392700719162) (lf 8781650099156684619868) (lf 123705863938193)) (node (lf 9224227823600260169882) (lf 9372081002112122585152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612375) (lf 6493920521460625080328) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 113811198713999) (lf 141304224751841) (lf 6936741471616401489952) (lf 113811198713999)) (node (lf 57728185999369) (lf 9150341751067296202780) (lf 57728185999369) (lf 57728185999369)) (node (lf 96718788228421268288241696) (lf 806234502782550030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61029942616135) (lf 8781496930589865377800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14429642899) (lf 3178801) (lf 7674737337554715590692) (lf 14429642899)) (node (lf 25841409253391) (lf 7822203205952626606120) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448463) (lf 936836691409895456) (lf 14027448463) (lf 14027448463)) (node (lf 15772459181) (lf 8560027918612425900046) (lf 15772459181) (lf 15772459181))) (node (node (lf 121508719730843) (lf 3391859) (lf 8781541988576371720240) (lf 121508719730843)) (node (lf 64324987297813) (lf 8265105209906579554348) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150809) (lf 936852084572684348) (lf 14430150809) (lf 14430150809)) (node (lf 111830139851395718072385586) (lf 8117288049742616723476) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 2617368583) (lf 9445872513900345000124) (lf 8560054946807259938842) (lf 2617368583)) (node (lf 8338730055520019054755) (lf 1135032460087623780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 95507501207548606221221916) (lf 8855473106447699329120) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332555735073) (lf 8117261021547782684680) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10805715081) (lf 3293443) (lf 7305757417884556427296) (lf 10805715081)) (node (lf 8560118009301034107016) (lf 8265006121918684200988) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1867976) (lf 1112519959374577678) (lf 1867976) (lf 1867976)) (node (lf 66527500755045) (lf 9445723832432693313544) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10268893333) (lf 3178813) (lf 8781650068370359042084) (lf 10268893333)) (node (lf 7010555477762724118670) (lf 7379562412976084877352) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178546321) (lf 846775147242684452) (lf 132505178546321) (lf 132505178546321)) (node (lf 1648379043718676526) (lf 8191147080333092323342) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 52229017165851) (lf 783709907710230552) (lf 9445804919216218685488) (lf 52229017165851)) (node (lf 1564851) (lf 8412616113201252728878) (lf 1564851) (lf 1564851)) (node (lf 1117010369560772760) (lf 1112519963132674118) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2007157) (lf 7305676346494193844244) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9740205143286557491204) (lf 9445881518900173848766) (lf 9445579727140221845530) (lf 9740205143286557491204)) (node (lf 99517413499043) (lf 9150341748868272947224) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472877) (lf 1112467182413004808) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345474209) (lf 6272631650169745866760) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 5570256915) (lf 3178773) (lf 9445669802431304302624) (lf 5570256915)) (node (lf 102816082649251) (lf 7895981169550786134046) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874311) (lf 1112510064172433428) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 8191020979543525720078) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1270046982634954770) (lf 3260753) (lf 9445579735936314867754) (lf 1270046982634954770)) (node (lf 11215908654132681343016) (lf 9371954888128416448552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51132995624981) (lf 846775147645337642) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372022478413690945710) (lf 9445624756539425865742) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87421577519247) (lf 810740301567524904) (lf 8560289152679581302844) (lf 87421577519247)) (node (lf 3825541145) (lf 8265006135112823734324) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 1044956071842349148) (lf 8389402717) (lf 8389402717)) (node (lf 16443547829) (lf 8117414150532183326740) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 900812294652559497) (lf 70926889525345) (lf 8560289133987883630618) (lf 900812294652559497)) (node (lf 15503532199) (lf 6420178592157042720796) (lf 15503532199) (lf 15503532199)) (node (lf 17114341567) (lf 1112497968739041288) (lf 17114341567) (lf 17114341567)) (node (lf 13134604255219359170596) (lf 8560054936911655288840) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 83418980840616371656237060) (lf 3244321) (lf 9445498667844487168036) (lf 83418980840616371656237060)) (node (lf 12684992683) (lf 6641602578033813061672) (lf 12684992683) (lf 12684992683)) (node (lf 14027399305) (lf 1112510064575086618) (lf 14027399305) (lf 14027399305)) (node (lf 9150666052579048063144) (lf 6493974567954688507918) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 51129505521691) (lf 3342687) (lf 8781650071668893925418) (lf 51129505521691)) (node (lf 132504104607913) (lf 6862999537914772619308) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443416725) (lf 936845487502917680) (lf 16443416725) (lf 16443416725)) (node (lf 16175194289) (lf 5903651739295679725588) (lf 16175194289) (lf 16175194289))) (node (node (lf 53328528777241) (lf 810743600102408238) (lf 8781650087062056714310) (lf 53328528777241)) (node (lf 67624059232299) (lf 8855446063959214129210) (lf 67624059232299) (lf 67624059232299)) (node (lf 1008927827197329564) (lf 5903597689503081414664) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445854497302812360888) (lf 8191345242015231868948) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1161947396767268868) (lf 14020088513050675216444) (lf 9445453626350655242266) (lf 1161947396767268868)) (node (lf 8265006124671624773784) (lf 900825488254632000) (lf 9445804943405474496604) (lf 8265006124671624773784)) (node (lf 35738222026781) (lf 9150611991234194735176) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194654) (lf 8117233999950018412552) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 927837190414786694) (lf 141303956250817) (lf 8191120068630932701216) (lf 927837190414786694)) (node (lf 97318121808009) (lf 6641611578635998052380) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 806241099852414990) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 8191246156226359771144) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 8781541981979301953572) (lf 7895918115861830975622)) (node (lf 97318524510375) (lf 8855220874082240544808) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845519) (lf 1112511164489383968) (lf 16040845519) (lf 16040845519)) (node (lf 16980517037) (lf 6936741461720796839950) (lf 16980517037) (lf 16980517037))) (node (node (lf 12684894365) (lf 3424633) (lf 8560226095687728234544) (lf 12684894365)) (node (lf 134702859460757) (lf 8855446056262632734764) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101239497) (lf 1112511166368432188) (lf 15101239497) (lf 15101239497)) (node (lf 2007251) (lf 9445453623052120358932) (lf 2007251) (lf 2007251)))) (node (node (node (lf 11208302727) (lf 69826438225983) (lf 7674638252865355120666) (lf 11208302727)) (node (lf 55528894275619) (lf 1135043455203901560) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557187741) (lf 9298276029010826690656) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025212113) (lf 9445426594857286320136) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 14027071633) (lf 3178761) (lf 8560136014899087638560) (lf 14027071633)) (node (lf 32438613270563) (lf 8855446047466539712540) (lf 32438613270563) (lf 32438613270563)) (node (lf 56630687899719) (lf 1112477078823108628) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 8781695088973470040072) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 101715094446217) (lf 3350935) (lf 7305703380186586021930) (lf 101715094446217)) (node (lf 8781505959783715618958) (lf 9298023796645367906344) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823360086160) (lf 1112503468176310308) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192058063) (lf 7305757407988951777294) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 34636696870927) (lf 756690508969213980) (lf 8560181066288524214332) (lf 34636696870927)) (node (lf 1564823) (lf 8855446057362144362542) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 1112510068198965328) (lf 14832853203) (lf 14832853203)) (node (lf 8389566565) (lf 8781415872393642328084) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 9740205152083657170948) (lf 70927023841393) (lf 8560181047596826542106) (lf 9740205152083657170948)) (node (lf 125906229502117) (lf 6862963498122637312024) (lf 125906229502117) (lf 125906229502117)) (node (lf 7084401006900703232156) (lf 1112473779482869768) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345375905) (lf 7674584199774221926408) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10403111059) (lf 3293461) (lf 9445723845626832846880) (lf 10403111059)) (node (lf 1053944578930204834) (lf 9297933719155262193694) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027399367) (lf 1153057304226037780) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 5903651735997144842254) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 120407194837147) (lf 3424597) (lf 8560181056392919564330) (lf 120407194837147)) (node (lf 11216124835161333678120) (lf 8855473075661373751336) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1531287650685304852) (lf 1112503468578963498) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 62129856913457) (lf 8781587005880947834894) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122606218043535) (lf 1008898685172187176) (lf 9445777904215524180028) (lf 122606218043535)) (node (lf 16711622837) (lf 9371810779537410097204) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 1112519964609069148) (lf 8389369885) (lf 8389369885)) (node (lf 974951) (lf 9445579723841686962196) (lf 974951) (lf 974951)))) (node (node (node (lf 1409168) (lf 70926621089857) (lf 9445777885523826507802) (lf 1409168)) (node (lf 15503581351) (lf 8855148809891132719132) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 1112503466297262088) (lf 12819226783) (lf 12819226783)) (node (lf 15369789605) (lf 7305703361494888349704) (lf 15369789605) (lf 15369789605))) (node (node (lf 117110136348821) (lf 3195173) (lf 8117360116132747804708) (lf 117110136348821)) (node (lf 11879686309) (lf 7822194198753371848744) (lf 11879686309) (lf 11879686309)) (node (lf 15638077641) (lf 1112519960179884058) (lf 15638077641) (lf 15638077641)) (node (lf 1958123) (lf 8117288046444081840142) (lf 1958123) (lf 1958123))) (node (node (lf 33537319477269) (lf 3211625) (lf 9445804915917683802154) (lf 33537319477269)) (node (lf 434227) (lf 8486313016404165951532) (lf 434227) (lf 434227)) (node (lf 16443416725) (lf 999897535378866224) (lf 16443416725) (lf 16443416725)) (node (lf 17248952553) (lf 6936669407425293664276) (lf 17248952553) (lf 17248952553))) (node (node (lf 10625756950164884652056) (lf 1008901983707070510) (lf 9445804931310846591046) (lf 10625756950164884652056)) (node (lf 94905178124557991190806554) (lf 8855337980866691924032) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 6936615357632695353352) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 8560289130689348747284) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 10872832134) (lf 16980599005) (lf 7674584209669826576410) (lf 10872832134)) (node (lf 2885984291) (lf 1135012668878323776) (lf 9445804950002544263272) (lf 2885984291)) (node (lf 68723570860085) (lf 9298239987019668127816) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 9445399573259522048008) (lf 1843297) (lf 1843297))) (node (node (lf 10805715087) (lf 9482770506747171569856) (lf 6936768493214165762080) (lf 10805715087)) (node (lf 101716705222793) (lf 6862999529118679597084) (lf 101716705222793) (lf 101716705222793)) (node (lf 7121298999747529801888) (lf 1112497969141694478) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 8117504215927661133832) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18143619768329) (lf 3359031) (lf 8560226089090658467876) (lf 18143619768329)) (node (lf 131403519221903) (lf 7084360464600666636328) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1071955128343183392) (lf 1712209) (lf 1712209)) (node (lf 138554573144236) (lf 8191120058735328051214) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 14832345237) (lf 3391869) (lf 8560280138883256778800) (lf 14832345237)) (node (lf 9002839869819446395028) (lf 9372026947921477763116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295834777) (lf 936857586157355078) (lf 14295834777) (lf 14295834777)) (node (lf 2023603) (lf 7674584206371291693076) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13355835527) (lf 141304358985951) (lf 8781442897289941483546) (lf 13355835527)) (node (lf 55528894341157) (lf 7822122132363240767512) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 9150621013826612281444) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 6936696422425988169736) (lf 17248821471) (lf 17248821471))) (node (node (lf 114910844559497) (lf 3293449) (lf 8117459193125526880288) (lf 114910844559497)) (node (lf 1342104577880981547) (lf 6862945487022662680606) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 127007486189767) (lf 1112485874916261908) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273269289) (lf 5903624714399380570126) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10805780617) (lf 3162439) (lf 8560081977201117233194) (lf 10805780617)) (node (lf 35737416622125) (lf 8486403086197690269736) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 1044925280483172388) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 8560136005003482988558) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88521357615255) (lf 864776900026302492) (lf 8191291220809935880252) (lf 88521357615255)) (node (lf 2023575) (lf 9371972905825460846638) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 1112516665268830288) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 7674638249566820237332) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 110512261111943) (lf 70927023808609) (lf 8191291202118238208026) (lf 110512261111943)) (node (lf 1026919682631049378) (lf 9297942723055982067736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9298023808193998979228) (lf 1112479277041090568) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 8781388844198808289288) (lf 15772459235) (lf 15772459235))) (node (node (lf 29138736029715) (lf 3195163) (lf 9445777888822361391136) (lf 29138736029715)) (node (lf 33538393350187) (lf 6862999530218191224862) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027399367) (lf 806237802122788890) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659625) (lf 6936669404126758780942) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 837756402579759250) (lf 3178845) (lf 8191291210914331230250) (lf 837756402579759250)) (node (lf 97318524493969) (lf 9298239969427482083368) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916693) (lf 1071955129014272042) (lf 14295916693) (lf 14295916693)) (node (lf 70926084153425) (lf 8781641049076476379150) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 8191210140627843104918) (lf 1116985076229275688) (lf 8560226107782356140102) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 9150485879449511854132) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 1112519964743286878) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023655) (lf 8560181044298291658772) (lf 2023655) (lf 2023655)))) (node (node (node (lf 148436083138566) (lf 141304359002361) (lf 6936714450018637217824) (lf 148436083138566)) (node (lf 22542605918217) (lf 6862945485923151052828) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260897) (lf 1044933528968298504) (lf 35738356260897) (lf 35738356260897)) (node (lf 15638241445) (lf 8560081958509419560968) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087519248530) (lf 3227943) (lf 9445525689442251440164) (lf 954862087519248530)) (node (lf 12684992677) (lf 8855211866882985787432) (lf 12684992677) (lf 12684992677)) (node (lf 1794255) (lf 806241101060374560) (lf 1794255) (lf 1794255)) (node (lf 16040943843) (lf 9445453619753585475598) (lf 16040943843) (lf 16040943843))) (node (node (lf 88521223397525) (lf 3162479) (lf 8191201142220318539824) (lf 88521223397525)) (node (lf 1532083) (lf 8264979109117012951084) (lf 1532083) (lf 1532083)) (node (lf 14967038163) (lf 1071955129416925232) (lf 14967038163) (lf 14967038163)) (node (lf 17248952497) (lf 8191048004439824875540) (lf 17248952497) (lf 17248952497))) (node (node (lf 88521357631633) (lf 1144009972528431150) (lf 9445723872015111913552) (lf 88521357631633)) (node (lf 138001394393243) (lf 9150593972437638709312) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364418591) (lf 8190993954647226564616) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 9445777882225291624468) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1105927) (lf 17249050813) (lf 6494019610548032061466) (lf 1105927)) (node (lf 11476967587) (lf 1035951069262037088) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977629) (lf 8855446079352376918102) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 6493947543058389352456) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 97316511015049) (lf 3162371) (lf 8191147090228696973344) (lf 97316511015049)) (node (lf 8560118009301034123428) (lf 8486313007608072929308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602263833815416992) (lf 1112510063769780238) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266164902) (lf 9445669789237164769288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330428900450345598996) (lf 3522871) (lf 8560280132286187012132) (lf 10330428900450345598996)) (node (lf 131404458746027) (lf 7084387486198430908456) (lf 131404458746027) (lf 131404458746027)) (node (lf 132506252353743) (lf 806237802793877540) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574823) (lf 6936768483318561112078) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302559) (lf 3441023) (lf 8781650074967428808752) (lf 1302559)) (node (lf 1564857) (lf 8265006131814288850990) (lf 1564857) (lf 1564857)) (node (lf 16711753881) (lf 1112511167039520838) (lf 16711753881) (lf 16711753881)) (node (lf 1859795) (lf 8781388850795878055956) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1122313) (lf 140203773386943) (lf 8117414153830718210074) (lf 1122313)) (node (lf 88255274414891845003001860) (lf 6420223625954293252120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557138605) (lf 9372063014101892137072) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490593) (lf 8191075019440519381000) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1543675923) (lf 3244303) (lf 8117504229121800667168) (lf 1543675923)) (node (lf 102816082665643) (lf 6420241643651337650206) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177416278150) (lf 936847138716516372) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738633) (lf 6936642382528994508814) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1269787) (lf 3342663) (lf 8117414162626811232298) (lf 1269787)) (node (lf 35737416605737) (lf 8486457129393218813992) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1071955128611618852) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 8117459183229922230286) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122606352326807) (lf 810734804009386014) (lf 8191345264005464424508) (lf 122606352326807)) (node (lf 3825639449) (lf 8264979113515059462196) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 1153057308252569680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 8781442893991406600212) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 756688309946753158) (lf 70927023611969) (lf 8191345245313766752282) (lf 756688309946753158)) (node (lf 88859811084653856798556166) (lf 8855337958876459368472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 1112485874110955528) (lf 4228243487) (lf 4228243487)) (node (lf 15772442787) (lf 7305676339897124077576) (lf 15772442787) (lf 15772442787))) (node (node (lf 83417800140907063963435012) (lf 3326235) (lf 7674611236765148987428) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 8855301933377975222302) (lf 11879686315) (lf 11879686315)) (node (lf 13490512009) (lf 1112497969947000858) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899561) (lf 8559982882616152113166) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 981886983952621714) (lf 3211615) (lf 8191345254109859774506) (lf 981886983952621714)) (node (lf 132503030849681) (lf 7379481350381815316524) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443482325) (lf 891811144321777712) (lf 16443482325) (lf 16443482325)) (node (lf 13577380161132323209264) (lf 9445732842930482954254) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1318945) (lf 810742500590780460) (lf 8560280150977884684358) (lf 1318945)) (node (lf 1531963) (lf 9372026952319524274228) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 1112519965414375528) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872496543863466164280) (lf 8191291198819703324692) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 87420906365063) (lf 141304358969585) (lf 8191093047033168429088) (lf 87420906365063)) (node (lf 57727649128485) (lf 8264898035527627112476) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862567473) (lf 1153019920025387016) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547813) (lf 7674692286165279014920) (lf 16443547813) (lf 16443547813))) (node (node (lf 5838725143) (lf 3260715) (lf 8191201135623248773156) (lf 5838725143)) (node (lf 1433647) (lf 6641611585233067819048) (lf 1433647) (lf 1433647)) (node (lf 761937) (lf 891811143248035872) (lf 761937) (lf 761937)) (node (lf 16846250155) (lf 7305649321597894688782) (lf 16846250155) (lf 16846250155))) (node (node (lf 103914386186389) (lf 3309935) (lf 7674737344151785357360) (lf 103914386186389)) (node (lf 33538930286613) (lf 9298023798844391161900) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 891816092325429308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419117745) (lf 6493974571253223391252) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 123705863954577) (lf 1008905282241953844) (lf 8781695128555888640080) (lf 123705863954577)) (node (lf 7010609527555859234970) (lf 9298239982621621616704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140202833862875) (lf 5682263782215928414216) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846250171) (lf 6493974574551758274586) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 155655) (lf 70926889361469) (lf 8191075029336124031002) (lf 155655)) (node (lf 123708011454621) (lf 900822189719748666) (lf 9445732885811436437596) (lf 123708011454621)) (node (lf 1548349) (lf 8855446071655795523656) (lf 1548349) (lf 1548349)) (node (lf 140202699612319) (lf 6936642379230459625480) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 96217938911367) (lf 141304224751809) (lf 7305676353091263610912) (lf 96217938911367)) (node (lf 92919941079177) (lf 9297915703657241051164) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421857) (lf 1112479277443743758) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731273252903) (lf 9445579717244617195528) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10671546503) (lf 3211569) (lf 8117459195324550135844) (lf 10671546503)) (node (lf 34637770743823) (lf 8264925063722461151272) (lf 34637770743823) (lf 34637770743823)) (node (lf 14966972615) (lf 1112503467907874848) (lf 14966972615) (lf 14966972615)) (node (lf 16980467885) (lf 8781388847497343172622) (lf 16980467885) (lf 16980467885))) (node (node (lf 10805813397) (lf 3539315) (lf 9445624775231123537968) (lf 10805813397)) (node (lf 93091568025198314593337364) (lf 9371909854331165917228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950551) (lf 1112503469786923068) (lf 16711950551) (lf 16711950551)) (node (lf 2023669) (lf 8191075026037589147668) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764852231) (lf 2089087) (lf 8781415875692177211418) (lf 4764852231)) (node (lf 1351717) (lf 1117024658647875696) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899919622172) (lf 9150666047623862812768) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010313249) (lf 8191047997842755108872) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 11879456905) (lf 3318163) (lf 7674692299359418548256) (lf 11879456905)) (node (lf 1400875) (lf 8855301932278463594524) (lf 1400875) (lf 1400875)) (node (lf 15302557896) (lf 1153019920428040206) (lf 15302557896) (lf 15302557896)) (node (lf 57731273498697) (lf 8560289124092278980616) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805780631) (lf 3195197) (lf 8781695104366632828964) (lf 10805780631)) (node (lf 8781505959783715651750) (lf 8265006128515753967656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 891811143516471332) (lf 132506252353681) (lf 132506252353681)) (node (lf 1648386740367253550) (lf 8560081961807954444302) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 18144022421519) (lf 810731505474502680) (lf 7674737350748855124028) (lf 18144022421519)) (node (lf 1466535) (lf 8486403089496225153070) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 1153030368271532102) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389599349) (lf 7674611227969055965204) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 9740205152082650513412) (lf 9408965512754617893054) (lf 7674737332057157451802) (lf 9740205152082650513412)) (node (lf 99517413531813) (lf 9371702677753190219800) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 806225706286743560) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821457) (lf 6493992579054663139336) (lf 17248821457) (lf 17248821457))) (node (node (lf 10134659219) (lf 3195157) (lf 8191345248612301635616) (lf 10134659219)) (node (lf 837765199746654370) (lf 8264916051025648255006) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535120453641) (lf 999897533499818004) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 8559955861018387841038) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1270046982769172498) (lf 3293521) (lf 7674737340853250474026) (lf 1270046982769172498)) (node (lf 91882494649641645491191848) (lf 8486529186987256873000) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 64327672045589) (lf 1112497971020742698) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974385) (lf 8117504219226196017166) (lf 1974385) (lf 1974385))) (node (node (lf 105014032031887) (lf 837761899331797032) (lf 8781650081564498575420) (lf 105014032031887)) (node (lf 12953526453) (lf 8486367063997741006900) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 1044956067815817308) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 8191201126827155750932) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11611119761) (lf 70926889525313) (lf 8781650062872800903194) (lf 11611119761)) (node (lf 11745419427) (lf 6641539521041959993372) (lf 11745419427) (lf 11745419427)) (node (lf 12819325103) (lf 936823494652878856) (lf 12819325103) (lf 12819325103)) (node (lf 15638241507) (lf 8781415865796572561416) (lf 15638241507) (lf 15638241507))) (node (node (lf 99516339626131) (lf 3277089) (lf 6936768495413189017636) (lf 99516339626131)) (node (lf 12684992683) (lf 6862963506918730334248) (lf 12684992683) (lf 12684992683)) (node (lf 1908937) (lf 999897533902471194) (lf 1908937) (lf 1908937)) (node (lf 8855486620552901755048) (lf 6936696425724523053070) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 33537051025429) (lf 3391845) (lf 9445732858323645743146) (lf 33537051025429)) (node (lf 132503030800529) (lf 7084360466799689891884) (lf 132503030800529) (lf 132503030800529)) (node (lf 16443482325) (lf 1112503468981616688) (lf 16443482325) (lf 16443482325)) (node (lf 132507192074449) (lf 6051225691885624573972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 53330676293661) (lf 837765197866680366) (lf 9445732873716808532038) (lf 53330676293661)) (node (lf 34638576050203) (lf 9298239979323086733370) (lf 34638576050203) (lf 34638576050203)) (node (lf 1135030266232520860) (lf 6051171642093026263048) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056315) (lf 8560280123490093989908) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204359) (lf 14020102025498824769596) (lf 6493992588950267789338) (lf 1204359)) (node (lf 8265006124671624741008) (lf 1008911879311720512) (lf 8781695136252470034526) (lf 8265006124671624741008)) (node (lf 68723839311931) (lf 8855473093253559795784) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161129118) (lf 8191020976244990836744) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 927837191354318991) (lf 141303419248833) (lf 8560054950105794822176) (lf 927837191354318991)) (node (lf 128104984289445) (lf 6862972507520915324956) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115557105825) (lf 1112485874513608718) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777095) (lf 8560181037701221892104) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1253401) (lf 3391797) (lf 9445624768634053771300) (lf 1253401)) (node (lf 105015240155307) (lf 9150368779262130241576) (lf 105015240155307) (lf 105015240155307)) (node (lf 14966972559) (lf 1044933530578911264) (lf 14966972559) (lf 14966972559)) (node (lf 16980418733) (lf 7305676343195658960910) (lf 16980418733) (lf 16980418733))) (node (node (lf 14832378013) (lf 3449251) (lf 8781587024572645507120) (lf 14832378013)) (node (lf 6936804533563976614036) (lf 9371954890327439704108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950549) (lf 1044938479656304700) (lf 16711950549) (lf 16711950549)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13355786375) (lf 115457138711704186634747966) (lf 8117360110635189665818) (lf 13355786375)) (node (lf 29140078370853) (lf 1144050654458658936) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472891) (lf 9372063005305799114848) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490653) (lf 6051252706886319079432) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 14027202705) (lf 3211529) (lf 8781496943784004911136) (lf 14027202705)) (node (lf 32438747488291) (lf 9150593952646429409308) (lf 32438747488291) (lf 32438747488291)) (node (lf 1468229559387750471) (lf 1112479277846396948) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129454243881) (lf 9445777875628221857800) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10268876937) (lf 3375425) (lf 7674638261661448142890) (lf 10268876937)) (node (lf 8781505959233624260750) (lf 9371810772940340330536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898670224) (lf 990890335318802468) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192058031) (lf 7674692289463813898254) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52228882915343) (lf 783712106733486108) (lf 8781541995173441486908) (lf 52228882915343)) (node (lf 2023615) (lf 9298167915131978907694) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 999913478498795600) (lf 16846135515) (lf 16846135515)) (node (lf 8389566549) (lf 9445498659048394145812) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 84122371432583) (lf 70927023841377) (lf 8781541976481743814682) (lf 84122371432583)) (node (lf 810742502202319010) (lf 7084324427007554584600) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 9298023808194401697964) (lf 806232303356608520) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9445746397716005126304) (lf 8117306057544056471560) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 14161240211) (lf 3375385) (lf 8560289137286418513952) (lf 14161240211)) (node (lf 1053944579064422562) (lf 9371720695450234617886) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1646791) (lf 806232304564568090) (lf 1646791) (lf 1646791)) (node (lf 108807751488355205353373736) (lf 6051225688587089690638) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 102814874558611) (lf 3539285) (lf 8781541985277836836906) (lf 102814874558611)) (node (lf 11216124835161333661736) (lf 9150620980841263448104) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1531287651155091476) (lf 990890335721455658) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 70926084202577) (lf 9445669792535699652622) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122608365592719) (lf 1026913083681701928) (lf 9445804925813288452156) (lf 122608365592719)) (node (lf 12953526441) (lf 8265042163909842763828) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 1044957171353976926) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974935) (lf 7674737328758622568468) (lf 974935) (lf 974935)))) (node (node (node (lf 11544002704) (lf 70926620958785) (lf 9445804907121590779930) (lf 11544002704)) (node (lf 15503515783) (lf 6346436651858344083484) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 990890333439754248) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 7674638242969750470664) (lf 15369789605) (lf 15369789605))) (node (node (lf 810733705035423890) (lf 3227941) (lf 8191147092427720228900) (lf 810733705035423890)) (node (lf 12685025453) (lf 8264916056523206393896) (lf 12685025453) (lf 12685025453)) (node (lf 14027399305) (lf 806234503990509600) (lf 14027399305) (lf 14027399305)) (node (lf 1925347) (lf 8191075022739054264334) (lf 1925347) (lf 1925347))) (node (node (lf 51129505521685) (lf 3228009) (lf 7305757426680649449520) (lf 51129505521685)) (node (lf 483379) (lf 8855247897879028072492) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 1112511165563125808) (lf 1761367) (lf 1761367)) (node (lf 16175145169) (lf 7305604288900155785236) (lf 16175145169) (lf 16175145169))) (node (node (lf 10625756967207516225564) (lf 1035923581471342638) (lf 8191345275000580702288) (lf 10625756967207516225564)) (node (lf 105016045559979) (lf 8412724209487914467392) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 7305550239107557474312) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 8781650059574266019860) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1409359877) (lf 16980598973) (lf 8117306067439661121562) (lf 1409359877)) (node (lf 2886000675) (lf 1008916277358231624) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860077) (lf 9372026963314640552008) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051153) (lf 5903651732698609958920) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11879456911) (lf 9482770506746634698944) (lf 7305703374689027883040) (lf 11879456911)) (node (lf 128104984289417) (lf 7084360458003596869660) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595545776) (lf 936847138313863182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394310) (lf 8191291192222633558024) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 18143619751945) (lf 3408183) (lf 8781587017975575740452) (lf 18143619751945)) (node (lf 96218744414351) (lf 7379508369780556333096) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 1071944680231256096) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554170441900) (lf 8560054940210190172174) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 121508719730837) (lf 3416479) (lf 8781641067768174051376) (lf 121508719730837)) (node (lf 9002857884217955877012) (lf 9372062976718496792620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950537) (lf 1112503470458011718) (lf 16711950537) (lf 16711950537)) (node (lf 2056419) (lf 8117306064141126238228) (lf 2056419) (lf 2056419)))) (node (node (node (lf 13355901063) (lf 141304358887647) (lf 9445525683944693301274) (lf 13355901063)) (node (lf 88253503491431971867082756) (lf 6346391613663047041048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399599773) (lf 9150666049822886068324) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321377) (lf 7305631303900850290696) (lf 15101321377) (lf 15101321377))) (node (node (lf 114910844690577) (lf 3326217) (lf 8191246169420499304480) (lf 114910844690577)) (node (lf 1342104577746755618) (lf 7379454321087469649950) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 127007083520135) (lf 846775146168942612) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642341) (lf 6051198666989325418510) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12416458905) (lf 3211591) (lf 9445525692740786323498) (lf 12416458905)) (node (lf 35737416622121) (lf 8855337967672552390696) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 1044933530847346724) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 8781496933888400261134) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357615247) (lf 756691608480841758) (lf 8560226102284798001212) (lf 88521357615247)) (node (lf 9076653869361316282518) (lf 8855473078959908634670) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 1071971072536854608) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 8117360107336654782484) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 92919001391241) (lf 70927023808577) (lf 8560226083593100328986) (lf 92919001391241)) (node (lf 1026919682631073957) (lf 6862999526919656341528) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362592287) (lf 806237800914829320) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 9445471630853560107016) (lf 15369789603) (lf 15369789603))) (node (node (lf 46730922074131) (lf 3244315) (lf 9445804910420125663264) (lf 46730922074131)) (node (lf 33538124898341) (lf 7084360459103108497438) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035271) (lf 806241100657721370) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 7305604285601620901902) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 981871590655615122) (lf 3195229) (lf 8560226092389193351210) (lf 981871590655615122)) (node (lf 132503030849705) (lf 9372026945722454507560) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804051) (lf 1153019922307088426) (lf 14832804051) (lf 14832804051)) (node (lf 70926084153393) (lf 9445723835731228196878) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 8191210140627843104910) (lf 1134999474738790440) (lf 8781587036667273412678) (lf 8191210140627843104910)) (node (lf 16711622825) (lf 8855446060660679245876) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 1153043562411065438) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023639) (lf 8781541973183208931348) (lf 2023639) (lf 2023639)))) (node (node (node (lf 148437156880390) (lf 141304359002353) (lf 7305649331493499338784) (lf 148437156880390)) (node (lf 57727112241161) (lf 7084306414808068325404) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356162593) (lf 1112516660436992008) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443580645) (lf 8781442887394336833544) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087519273109) (lf 3162411) (lf 7305757420083579682852) (lf 954862087519273109)) (node (lf 12684992677) (lf 9150359772062875484200) (lf 12684992677) (lf 12684992677)) (node (lf 1925327) (lf 1112485875721568288) (lf 1925327) (lf 1925327)) (node (lf 16846282987) (lf 6272631653468280750094) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805813403) (lf 3211631) (lf 8560136023695180660784) (lf 10805813403)) (node (lf 1466531) (lf 9297996777246626889772) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 1112519961656279088) (lf 14430134471) (lf 14430134471)) (node (lf 16174948529) (lf 8781343814799604269076) (lf 16174948529) (lf 16174948529))) (node (node (lf 123705863954589) (lf 837768496401563700) (lf 8560289163674697580624) (lf 123705863954589)) (node (lf 105015911211163) (lf 9298167925027583557696) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576329145255452758) (lf 8559928836122088685576) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17114816747) (lf 9445804903823055896596) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1006706695) (lf 16980549853) (lf 6936741468317866606618) (lf 1006706695)) (node (lf 15235063971) (lf 1080987065535823968) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311925) (lf 9372026971011221946454) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332689952801) (lf 6936669400828223897608) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 114908697059465) (lf 3195139) (lf 8560081971703559094304) (lf 114908697059465)) (node (lf 8560081976655523119240) (lf 8855247889082935050268) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15369674953) (lf 1044933529370951694) (lf 15369674953) (lf 15369674953)) (node (lf 9076870067985174806694) (lf 8191345235418162102280) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10330428896601853558792) (lf 3359035) (lf 8781641061171104284708) (lf 10330428896601853558792)) (node (lf 131403384971407) (lf 8264979106917989695528) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178595473) (lf 1112482577455071268) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856897071) (lf 7305703364793423233038) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18144022454295) (lf 3539327) (lf 9445732861622180626480) (lf 18144022454295)) (node (lf 1515687) (lf 8412580084404233699374) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227720) (lf 1044943977214443590) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1859763) (lf 9445471637450629873684) (lf 1859763) (lf 1859763)))) (node (node (node (lf 22541666164743) (lf 9445881521099734106334) (lf 8191201130125690634266) (lf 22541666164743)) (node (lf 88255274414894044026257412) (lf 6641584554839210524696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138589) (lf 9372081028500401651824) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821469) (lf 8560009900915381501960) (lf 17248821469) (lf 17248821469))) (node (node (lf 1812111379) (lf 3260687) (lf 8191291205416773091360) (lf 1812111379)) (node (lf 129204361732267) (lf 6641602572536254922782) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035945575462789254) (lf 936830094340128788) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500738601) (lf 7305577264003856629774) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 8191201138921783656490) (lf 10404224882845128286226)) (node (lf 62125695672361) (lf 9298113868637915480104) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1112519960850972708) (lf 14698569875) (lf 14698569875)) (node (lf 8855513644349823500462) (lf 8191246159524894654478) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 105014166282383) (lf 837756401773658142) (lf 8560280145480326545468) (lf 105014166282383)) (node (lf 8120639541) (lf 8486340042399976734772) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 999920075568562268) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 9445525680646158417940) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 900803498022609030) (lf 70926889590897) (lf 8560280126788628873242) (lf 900803498022609030)) (node (lf 11342766243) (lf 8855446045267516456984) (lf 11342766243) (lf 11342766243)) (node (lf 12953575611) (lf 846775145363636232) (lf 12953575611) (lf 12953575611)) (node (lf 1053968771944571042) (lf 7674611221371986198536) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 83418980732527781374738436) (lf 3440927) (lf 8117333094534983532580) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 8855446048566051340318) (lf 11879686315) (lf 11879686315)) (node (lf 128106595147913) (lf 936847139119169562) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 8781343811501069385742) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1286173) (lf 3277151) (lf 8560280135584721895466) (lf 1286173)) (node (lf 106114751766697) (lf 8264925065921484406828) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832803989) (lf 1112497971423395888) (lf 14832803989) (lf 14832803989)) (node (lf 16175194345) (lf 8781695092272004923406) (lf 16175194345) (lf 16175194345))) (node (node (lf 35736342749209) (lf 837764098355052588) (lf 8781641079862801956934) (lf 35736342749209)) (node (lf 34638710399019) (lf 8265006138411358617658) (lf 34638710399019) (lf 34638710399019)) (node (lf 139103322218653) (lf 1153049059969204328) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018089) (lf 8560226080294565445652) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 96216999387271) (lf 141304358904001) (lf 8560027928508030550048) (lf 96216999387271)) (node (lf 31338833158153) (lf 8412471988117571960860) (lf 31338833158153) (lf 31338833158153)) (node (lf 70922862567457) (lf 806225706689396750) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876133) (lf 8117414143935113560072) (lf 1876133) (lf 1876133))) (node (node (lf 10671562903) (lf 3309867) (lf 8560136017098110894116) (lf 10671562903)) (node (lf 26941189349391) (lf 6862972514117985091624) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448519) (lf 1112497970349654048) (lf 14027448519) (lf 14027448519)) (node (lf 16175161573) (lf 7674584203072756809742) (lf 16175161573) (lf 16175161573))) (node (node (lf 121506572230805) (lf 3342703) (lf 8117459201921619902512) (lf 121506572230805)) (node (lf 31339638464533) (lf 9371810775139363586092) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255893) (lf 1112497972228702268) (lf 15101255893) (lf 15101255893)) (node (lf 9445818464106941382832) (lf 6936696429023057936404) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 88521223381137) (lf 1035926880006225972) (lf 9445777915210640457808) (lf 88521223381137)) (node (lf 9224227824150620029098) (lf 9372026958916594040896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025162911) (lf 5903624711100845686792) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846119099) (lf 6936696432321592819738) (lf 16846119099) (lf 16846119099)))))))
set_option maxRecDepth 524288 in
private def p42760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22de49688b6a72f0a5c03253958ab6128a9c9c6f906220b229c8c29304a126161cc8785130a245a9c7c033064202329c6c5370b7928de08b8a36a71716b43d148d391a626449c4c8e103dd0a6614c83b6a70f497c46d491d873224cc48e538587c628225f6c7df0b5123564c988d491cf2fb44735383a70605ac0b89002a70742f40b19052a7030f3c24a532b8df64caa9bfc6eb0dd2194c34f537d84920a7a90ec37524394dee2188608a6f300ec00a5377801e022a9bac7f907214dce18d83b6a6e300a402e536f90720c8c3a0536b88c64dac0ec43d187a24d3409d440186ea11a4200536d86ea10029b5c3a109294da61bd80f2a6cf234c06f899111894d96141834ea6c711ec1a553618dfa1e8a9afc2e1043a0b329aec5350f454a0e3159282a6b7010c141827b236e43e433c84a8a6b30a0c93753578df21d029aac17b019203d29a9d05b07c6456a4a5c31f0df2252a5f6c97b116528365f685270a4228325f6ca110a462fb29a8c0df269f22bc463c993118d013648593132661012e026800100954cfe271933ea69b0eb424a534b869e22c6458898912114d1e9a385e2a693159c2ab86f4a68f159c2ab93328ecf1d9c29448c9931223229a2c6fb09f54d0e37e86fb0f454d06014809f01154cfe3bc8528a67b07ac99dc8d31322238299cc02901260232971c5ab25c54cde014809300c14cd64a488e9925a23a2999c4fb0deb1bdc37a87a2a66311ec0f7494b859e004404848d191a2252a997c0bf01b94cb600f80170506011a995c223059d4ca641b8740a64f0b8403853258fea0ffa991c6f926430b8494652e7920e249e4c9892691ef4b9c47b531f87a2125298ec48b041d4c6e4848348a6330b840365317843a0b841275315813201b2494c97b12514c4e4bd88e6a62323dc4c8890492af264c4ab530f8df213ea986c31f0df24a32985c0290126022a984c67909494c1e064928aa60b00a404d808aa6071be41675301812a4a0297fc34f25fb24344a352fb8fae1f4c30952f98fae1f4c30448d9874e1e7c34c449392f62362245c48b09260eda97bc37906ee005297ac4d1097924364b1890c922b124c44d48438ad2128a398c6f309f518460dd81bf076d183630884f50c191cae27b84f90c1510c6398872b09f50ff63e9846b12290e463e98842848b0dd4218839307220ff412280c900294bce27484a6a5c30dd497052f18ab21e8a977c56301e14bb6449858f112d4bae03a92e9808a22e645c92e7932222b2972c3a1073a076a971c6310bcd4b8623483fca5bf2624458487d8b4e168443e92dd8f724b6e36f92d4a5b3119443f849aa5af0e841ce81d0a5ab1f441eb87e4a5a706bc0a052d1875a126a967c20709314b36101849891ff258c47f82b4a5970ec40e852c99272262445e52c780ea4b160038140a58704bc02f4911931e24424cdc0db06d9247e4cd891ea58311b419249838fa20f5c4c152bf8fa21b743f252bd826a017a95dc7d113054ae62a887a2a56f118c24d52b58abe12a2959c799104949d6237873e922719cc25248df8f820e520d9c1b3073249d446f48a98ab6178a1c3c8a912250db61b68386a5631f4c3f7883e931b0dcc22083c70f820e4a498c931131e2632957c7bd10490e5e1b98396a55b0dcc1e38392a5571c2c12952a988e20742953c641254b156c2f241d78abe03d20e9c1d3075a075a951c7c110494a863e887bb079a1f92468c99711a14a7e19588cea53b194c34d529b8ca61292487c997121d24563fd8842915722ac48a8398a4730e6491c88cea53309b4397869c93071ed43f249819306260294bce5f07c639f294ac7c507294a4e2c792918b2e128a4a8c37307210e561b9839487d70dbc1f5432b93362542194c32907560caa947c6f3251b087416448cb92f6232a945c5b102ad0e3e1b9838ea51329dc58a841316394a1e1ba87f508052cbe1ba83fc925f0e6491c892e893b1f54134865b0d31126624e839d09312cae5978b2710aa2caa942cbf9185621b46174c3b97f630ec4288c3ca50715a42f25281831e01aa93fc18700d525c62bc84ba914f229c4b8527d85f201b293dc3cf054649e61d58496a4ef06540355275931e2462939c3cf07aa083a152c2650d390a7e14f839f054949c613686530d3149be26492428bff13fc01a809909760054295806b2446022c081814908da17fc0fb81d4a4db264447b526b86221cfa934c2eb00d9499e0d09265804e01d2931c6ed24c6089434d867f0e7612a438887f90f7e14dc3d1526384d2099c39f526180320a04023525f914e23fa92ec7770a5d23ce4b188f2a4b716cc3d152598ec61bb43895257a44a0aca47cc99311f1495600f8076a4a7009c928c30300ed493e91688eaa49b01dc912d22511f1492e36887630d3149262db84faa48f140c3b3852ca48b0b7403652438042011a920c301056548fe174806ca47b0f5414e4985932e261249ac991126948ee4768993115d48e64cd8914a46f1a3c25e5235822e07b2919c02700ed48c63b1922f8a0614b2916c991117148ae45692299322234a913c8d5244b264c45d48ef931223ba911c5050119488627b852aa43f14cc2b8521d88d61fec200521b8a220242121c24300294866136869ea42f485c61c86bb169d485e35186a916a5308e13286989843485c61086ab1845485e35b86a51849) (q (ReplayFast.packedGroup 6 0x497c46654658a224c2aa31c95d0bf10ab611680a524fa43e403682e9227608541799171030e3f0c00d8177207602fc156802705fe228447d82b2a8bb1294251945d09f551862da87a2a8bf13a4116540f85c6503aa2dc4e900bd515e00484b2a89320643d1542990361c42a11c4d327df19fc2524af1826a4fea116c22d012a2bc491f913a95e308b404a927d21f20ab410a8af1234e142c01a89872892067417e93ef11b6497c1594af1845a025493e90f9042a39f40c38fc3002e05dc81d80bf055a008444e88a1120a22b447588d711f64fbc0ce809524fa43e410a80171b06361ca29943922e21294254827b2482130c02491b9021e144446c808f0116139c2c682fd006246dc107847309160d1c3ab91ba845b3cbca2b91a71cfa05dc81d81871f8602fc156815f28a645c4a1090f904f6516c89d86f305d250a40369413277207d40ff83972372142427d9423003e02fc6c18d8714762ac457293db035e08b406d91b515e22bb4a2ec5b50cd6506aa2dc27b003e08549ed54579cfa007c0c38fc3002e05dc81d815f28ae44ec37982e92799515e73e81871f8605dc81d80bf28ae46e4376801f1f86005ca299171288622ec44f8211042a43e417c867f04a20954a09945987920e4aa2bce7d003e061c7e1801702ee40ec05f945322e24ee445d889f0422085487c82f90cfe094412a84a928ab0f243e38392a8a702aca28c2f300d9513e33f84a8a89b226c44c944b8fde211aa24c08d03ea0242a23c46b0ff6211a9e3c747278d51163298698a8870bfc919544186124952a1fc4f70e25508e14f8673284550f69c584faa877022c01883b6a8731984339823b286f0a048db54358ac612a2a19c4e7236d50c637886ef283550be376942d8eca1c4a156c2d1055a50ae052806c855b39f4156913b030e3f0c00b817720760b440af806d012a3cbc00f86f305a24f32a14c01f002e02fc45d88bd11aa4b7c0a292d3008e0f748da84c3059a00443e742ad855a43e416882d322e2509e055806ca78f198438942ad82ee40ec0c38fc3017e0b440af927d012a3cbc00f82ad22761bcc9e342ada4fa0254797801f015645c40c38fc3002e05dc81d80bf02be0bfc1569421234d509637694238ebe1c4aa10c67f283f133c25242ada46622ec46a889f055a0512a0ec0bb0289503e33f84a90de60874a09825504a20f24a07541b8aa615843d1541988ce4db2a0bc1510b7216ec166941584461e8aa09c67b0e2e50463df84a8a81f03b41c9540d8ac64e7aa05c71728131efc41254078966501649a88aca8071dc43398712a8031c5c2f084a8a7ff1be49af928d09f60c742da936c80d30bac03453fd8a7203429fdc4d3005e017a5f6c64b17d94fe605f8169028110063ff8400a7ef0edc9fac103020e00529f9d22d00e94fc624988bf00e94fbe0af8177030e40ec7e193ed817e05029f5c8bb00e9495e92b807aa7d323b411d53e789864e529f2c00f00bd4f8e10a82b2a7c30b749c953df8a1a49229eec50d23694f6e00c889d115a23ac023823b09864f6633084a4a7af150c9cf53d58036090407186610a8612a29e9c02f00294f46251805f0b0a12ea9e7c57909714f3605f93c905fa01dc45d88d5113e4e3c9e5c21107ba0b329e4c2c9059608441ee88a111ae05129e3d35f251a0bf41ee8077244e05129e2c66104754f0e33c93c189ce12929dfc0f10f8a09341e58950a77b04d403253bb85a201c29dcc01f24a14ede0ba8490a76b0c2415949239246267a4cbc175132d1a0633786810f454ece005823aa76300bc2698060a71f02fc0a2536f8d0a12ca992c4b324c71c944be893a892303240ab448989121242925c68f0e7d487e00f807493430c5404749818a1212ea1ccc9810731265e06480f0932b143428391b924a6469a4c9c1af25a626460038074931f0acc004807a93130a2414a83b6930f142c01a808a92eb13d493149718ca6492a4b7c51126dd2536323933e8f9f141c4b8468b8f9a1a2a1f6c36f07d915c63e785708fb71f3c90f47c98f921f6a3eec7c90fb915ce3e7857290631f2c418482f8f9620ba499c3752649248e499892291eb263c47a492d931e2532480c92d1201237649688dc918724b4461489f9326227a476c99311d9259e4cb899492c7265c4b3495b92c62682495c963125509764c4825c914326244504939931225ba48dc989127122764c8889c923326444ba49179322256a3c2c9870f090e6648d839891eb24641cc48a3922e0e6212ec8f504b90036451800c913f227c00648a5914a0032450c8a10019227644e800ca68305dc03552bf87ae4afa94cc7d525314a763ea929ca4e31f5493842a58faa0a9241fc7d3107d10161ba840488070dd420148478fa6211a420c7d310810ffe1ba83fe8fcb1f443f248458fa62112068c37901a10e4e1b983928d371f5434d52198faa486234fc7d50d3d1a5e3ea869698471f5461146998faa1a6234ec7d50d3908961bb82248afb1f5c2be48d98a224e3a3cac79511b14a3e282934092f70b8c947495f92f6257a160c0130582056a9d7c2db25194eb61fd913aa757159c34084a8a753142427d538b8b5e4e2a9d3c4f50bc925f64b1897c8cef19a433b87a2a74b156c25453a390521c9a9d0c55b273f13a4251449189224e6e015939aa73b0294940539b805a0eda9ccc0ab2501) (ReplayFast.packedGroup 6 0x36046c2903b033602fc9c7806b00e2050406f80dd113e0f7404b82d1033a067c2a38545129645c489d84e7055e085c10c91b707d20a0c1dd8344a8c74f7473e91a71f8608b48538f2f28c654ac8dc952d122646daa96c021002e13249b79405297954ae7e18e7d234e4f747979463094a128c3e1822d214e0084a91903b1b06361ca9584fb0b7616e433587a2aa57128c2528d831b0e195437b941aa8c708b485380212a4640ec00b84c3297a22b4916807729a646d42db84fb0dda46e418486f322754f768d38e7d01b246cc7e193dd0a1e14448da91b928c654a48b884a30a861294330822d214e186c0108117002e4fbc87c827b008622bc45a88b3118e23b44be931301be07cc005823b066a0d0433987250d0a46daa94c09728a1544608b8017017e06949b393f8a8c714448dc84c30042005c11690a7297a22b449a9462a7bb39f48d38fc3002e3cbca8884a527de43e49ee95278ce646da4acc8c312b1549616882dd22760c249da922524654f7611690a700421324a6088ad245a24d4a69936f27b9548e05f94e8aa2339f411690a700423f0c00b84c3297a22b4916893529a646d428691b928c74dbca1954378e4a25f446040d9aa3e03629adc017003e52f4456922d29ad03669d080d8946b2354a3140d9946a360c6c380d92076060c2ad84a328e212a206cce7d045a429c06c9171234e3f0c08b8017146a02fc11690a70042360c6c3855b26b6128c25488af115a130c27388d5126a46dca7e936f236a46e431585ab28de4d1a114c1a1243d03668d38e7d00423f0c114903b030616c403882eb05ba43e406c913a8453469c73e8021045a429c7e18117002e02fc1148f2f012e49a403690f905ba44ec10a889f115e50da114c0bf004208b48538117002e06849f5951100ea43e445d88bd118e4b7c06e8229008528d6a8f8a34aa43537c03c551f8ab6533626784a2946b4e8451a9171299a40ec0c1806b00e2469c27a8fc3045a429c73e80b9002e045c0108083251602eca5b90f904f6010c45788c701be150ca8ec4a92a371c3c2f455198cf2094a51ad4cd2076060c0358071234e13d47e180a705d60b7473e90f92276008406cc215045a429c08b801700e20b442ad9437254a128c25488af0b321984476889f146a036411f54cda34e3f0ca8c94cca7bb4f748dc53eb804e068444f93eaaa3308b48538017022e0084a8d91712a2243e4a8c9436801b124c00654378ab6128c26184e7286e0122a8dc021045a429c08b80172a32156c9ad5519817e08b485388af115a235491694fd29ae46d42878f2eaa2308b48538117002e02fc1759269012e3cbc0d08075117622f4463889f25be0374108804306f609c412742998c56178a096c3b7025a4dc2145c4a5094619aca18951128350276014809d011601840e281c7131104e61458298825304e409483b6aa2f16ac31585e50aba1544a795515843a0b8c128551387ba04fa9b9c31726e554462dd84faaa1f03240ad550d8a1e13eaa85c15b2a131ff41ff466989461294334941aaa0f08b4853819d039207b430d91b4aa0b02ec00580f506f608faa81c22d214e150c2b18fc3022e5352a80c8f9056d53fe10d83b6a9fb06940a054fb8c7e178aa7cc681095153de1768256a9eb032ca6754f3a93e13ea9d6cd831b0e4fbc25284a321f219aca0d8215275953c623587fb07fd53be2b184a2a9db06840a094eba67607b2a74c1a102634fc40a04125826204941db54e7923a254aa72d22500f1538ea6994e183da537e98988bea9bb48b4a6954db823207ac1dd80dca9b300e41db54d7834201d2a6ac0bf01bd534e0d58074a9a3157c09780f0a99f15d42a042db843a0b6c12854cda74239f2a65c30900f115ae40f856b0bd1532637693dea98f141c27d54c58446197aa3dd47b0f45530e33f942ca9830a0493754bf803e0112a5ec117008952e616482cd04c252d6233832c845b08b4a5c94bf098652d291bc509246d52d611694b721f252b48b889851cfa09eca5a84a500e2198416882e92276085411d88eb245a52f2a5fc22d297208b4a5b90f9295a45c44c28e7d04f652d400f8047115a48b403894bd845a52b48b889851cfa007c174913b29770bfc03b54b99e5e02540354985814a01aa1f4c3e707d2261206ac21505a608dc06a88a0a96f0be403854b5845a006403882f921f152ce37693a8a9634a9c9d294af89ea51c2a56c0ab05e601ba9cbc0b1272d52ae1e7829ca9530c3416454a7835e01e2a52c0ef0f8e03c2a51c1c10a1e4c12a50c09b0a22236430893048c8b19142f344af8d0a12baa4fc6f1293b1bbc3d1549b81de03c4a4cc7c712a1525e3e28396a92b06e40ab5493849e094433e8392a9231dd4a47c81b0e29523625982fd0d061cfaa45c5b109f54ed610a93b4a9134e2c3d186f109f5521e376851109f5521618f82cea9071c4c38b881b0efd520694e873ea4971bb4284875f249551fe9dc947d9172010aa3dc0cb0a8151e60098250a8ef156c250547589664b2491954738de60b7c16454718cd619ec24f938b0bd251be38184fa92d316e43d1466592d2258c332546d8e2251ae40f943ca8d319c4333938b0bce179440a92b8a85b1bb4176942ca8bf06bc03a4af18de60b7ca0142ad8cfe4e92116c22d014a0ab457891a6855b08b405282ad1e5e00a4a2f92bca8cf))) (q (ReplayFast.packedGroup 6 0x13d40418490813b469c04e815f2a3a3f0c2b194351b0a54f4116903a8a8f1f146c0422d8cc208b401e809d02be01ac73e80b92a3a3f0ca9291b70a8e158c251802100e20b448538d831b0e05948d98953236a06942cc90f90032530445788ad11aa23b449a950504764dbc0a38211042a46e41ee913b290b1be4a4245998ac64eac337824d271603dc2cc92a4aa3b02740af8071045a429c0b0816f207646cc2ad85b12a3954d604e822d214e548ca8f8fc302de46ca73ec09d02be09de1798070813b09dca9a809d1cfa50e6049806aa2e34e1c0a2409d813a548c13b953500d6025c8b8809d00e2469c01082e9287244eaa9ec4c329dd54d604e95232a6954de3fa936caa6b0274a0691a71cfa54d4a9b82e9227554ee91d823aaa6f008404e82f3287245c2a9ad1a71cfa008404e817b207608b48539535236a069413b95372276503c37990f900324f048db84c9298222bc45688d5126a050c9b783dd237254e618f82caa78319cc9e05537a34e09dc036809722e239f4010809d2873158ca7784a90986139c33f91b721f20a0c00c821505a6011c91d9438839b0734045553584ee143c04e8d831b0e53d62b194f5095154ce32987a2aa6316d437e84faaa5f09ec51d53d191aa23e49e88140a9eb19eca9584fb29ea527aa95c5b50b660fa2a93c5b509f5536e2bd84baa50713cc0324f2f80e20bcc05c49538b56065494142779e5e027413b91b512a64ffea068e7ca77f0ec40ec4953813a158c2548953207605ec6c2c0c926aa4efc0384d81849a25424a9c09d045a429ca9191a70356487c45e92df117623549698003013a549c8db94c10ac6513c87c4277813a503413b43e789d6244a142c8370e7509de11690a71e5e09dc8b8809d1cfa02e400f806b00da05ec168903b0342487ca7488bb00160ba447c94db227509de04e827702f603242db806b00e212440ad80a705a20b74175819d07ba39f489d90f9042a0adc92f88c1243d09de497822d214e40ec0d0809d1cfa007c90f88bb117a235496f891b0282050c00180c3018a09dca9391b684ef09dca9191a684ef40ec2f68d811b0a13249b7926f298212c48dc8277050a43e42b8850d05d64ffc4a9913b07ce2472a93c09d2a4b139ca7755238ac65332a88d30b08da4ce2a84c5f90ade12eaa83c5092665540e1818078a9fb1be49ef54db85fe0acaa31c02f09ba1f3a9e8c00b05654eb63b084989437060c0354a17861248ca098c1a1004e02fc098499d917623540a049958cb213024b3c5790fd21a6426048a38bce17943df87f10f451fa626d87ce8a8f0a0414190f922e211ae04b9268870b02fca7e42af8ff611ac42041c588d2056a06cc309249a4ed204ec22d1b06361c06c82af070a00a4049806b00da066c3f384e9094a018402f824907aa151c28888d92616027414e81c5038e04e22a3c0930052018402f83d5094a01b412491a72372151ca94917112261c2c17491b7053a44ec342874d04c20c045db47e78052134c28593d0895b285c50d84ad1439151e36a82a488b3143c0e4930a870b0e14157854709a6128c25287c3005e3cbc06c91b3045a429c6c18d870a1212ec25e85350ca61bd43d187cf0afe13ec8da85bb0356186c0cd81d314d50e1615785471e5e3f0c06c91b32372134c25184a5005e4f5c11690a71b0636046c28d870f9e154c8da81ab0c364fbc489866b07d243e48db87e700361fa40038025004624bc8b8830304fa1d3403c88bb118222fc4638957121a4c4c4af80e30b9e0d34a6d85fb070a214422c88a312ce2022497c0a728a11fa630d81ab005e534c1dd88bf021e257c03185f9184615bc25f45479e5e469c0138fc301b246cc157822d214e360c6c39523207613a425284a30f861fa41dd91b50a8e4f7c2a986f48fd3128c25287c3045a429c79791a7004e548c81d93d71b0636046c28d87022204642a985470e361bd49ef91b50356186ca6988bb117e23e44ab931312be173c0f785fb05160fa4401845910a2209c3f484f5100220bc1ee83fb275a267489d88f5060a0ae22a3cd831b0e0a2c79791b9234e151c8b883030a262654460897d122646dc342874d0e49151e053926900da549487c4483925e120a157c2af0a8e00d4285822d214e3f0c73e80d92366360c6c39463094a128c25d84bd0a861f0c29a86530f461f3c8da9511207616eca795463899e0aba473c8e703d9151e7e180d91cfa0abc79784cf094608b485391b3022e007c1dd91b50a0e151c81d85b709f6360c6c39430a8670c2492b53dd80721a6425c4547845a429c00b80bf03424d6c0a084c311ae128c4649502877706ac30d94e2855f39f48d393dd28c60abc25284a30a863f0c6c18d87077646e42a386ed134313ec4a5c5bb0b720fa22a3c021045a429c7e18117002e036481d819b017e01ac06f8097119645c445980450086132413d91b70cf243e21ddc22d214e54b4a934313812e49140e485b70116023c27d800f062654240ae42afa34e08b48538fc3055e46e4a969432855f08b485384c31f86005c8d38021297a22cc98988af12ae045c06c91b31b06361c1579507077645c4a6491b50c3607cc24091bb0dda1d8427d85bb0b720fa425487110a86200c2e743e98cd619ec3d143bb812e2682157c22d214e130c7e18017297a22d448688af11aa231c08b80d92366) (q (ReplayFast.packedGroup 6 0x24c601784bb0b12017a242c7c10fea4db4943839d08ce25ec4a844318862210222bc45716722cd43528b3288af115c35f86b31811115e60886a918190f0e22b886307861f2449884849f931bb438a4d5b8fde0e4267dc0af00dd24ee3b78528855316ac098c50d09f502f605e82a91cd6027465c8e7b05ba4e64038806d1c6a057c0c18195012e387c70381311bd90aa605e809d055245bc1bf84c305ba4e64038806d214a060c0ca809720723f049ad8f2c855302f404e82a929ee356c6ac8021274a0ba4379867f282619ac038806d21ce4e2c0af818f0306065405c80190e6240a47d8808506e302fc9e442a98042027405e84c305ba01c403680ab012e24ec15484fd2152503c87d8019298222b4916893519f64dbc0bd837092770b740368097015601c404e93a5030606543308fc9281e24ecaac93e106221be411082cb253a48743b2873c927700843a5936f0d0a24ec45386cb05025524a968f909f9342b479a904126b63f22aacd043215e3cdc9ad8fcaaaaf1a14aaac6cb2aa7229c49d55518fea0b32aa7c2eb00e155362a0949caa9718fc8da5549a73241d2aa3c4f709231cac3048471108107160e28490aa8b11a4499554389f21c4aaa0c5b10bc952f60ca8070a5e3005ca5e456d8ada4bc2a8ec77105e619cca8e553f82f61242a9ac679051e12a4175825701da01c2a8ec0710952178438c550b8b62056a093c137024e0eda9f9d3f3115954160ba81b9092152c6108889ea93b1c6438987f12939525633992b4a7ff16dca4a53eb8ce650929edc50f0382022a05ec4e701794da617e808ea373178c80fc6f10dde3af62b392b88183085444f40bd813a02f4a1a85630cc203048d691771d06450480890ad28a2025c79a8ebd00e2361416882eb208243fc0d08019042a487c9f588bb11da541275ec195055313f48df40c1813a03047358277032a32e2060d435013a3af406082a922de0bcc038819506fd360e4618948855319842b18021055200641408215298222bc45688ed245a08ec11e84fd05a20dec038806d26aa06548b9809719f50aa6154867f21cd0aa613b819509fa0aa267dd03d29ae3cc2060c0c122de514c85240c1a86a030410a8281003219842b1802119f646e484a4cfb813a40441798071032a33ea060c0c10ac6425487381870256360c03840c181824046055927e9d7b44ac89c80211d7a19fc86c8019298222b491684fd227a49dc4a98097227e534c7864ebda10a4da493f40bd8986027405e91ad22ee3a0c7e491410042005ca2990ad297a22bc27e91bf1d7a43fc10a889f017e41047d1c18304ed3af693482eb012e01c479a818326b6410205ec4c3013a02f473d916f1f82514c85282f300e201b404b8f2d26b640e40c1837f89fa46a205ec09d017a381c7358e5b28a638d4179807100da025c6f6837f1c92006c10a8c611c3e060c65cc4fd1cfd318605f93ea86ff317c630809d0cfe530c8d393a509523a141b3835d27fe39fa05ec09d0986008465c801905024044a6088af115a23b4916893526de12cc25887cd1f46085427e80bd047619849d2917323820bcca1740bd842a227c168807100da02f404b8fb122e602fc0c19028817b0b440388371030602f47b694d71d790dc60ee91c11e62066c37694d327be46f205ec215113e02fc1b888ed274a060c3308ed5047a48cca69837f01793e8e010912b1f46450c17986ed00da025c786935b29a6407c9ef913ea02332e404e90112a160854a8e8fb1212a356c6ac8281004202749ed80bf205213f40bb94b122e5547604e80190502530445788ed0ae213f433093a528a642a2a85d12b28a64212a40c8b71291404600c802105a201c403693692a3a530410a88af113e02fc808909502ee40a2808c0ab1ffe060c67dc4fd215132e604e8cfb2a1652048088017196e32e47d88f9124d20bac04b9540a0230274808953f21cd404626180212a6a3e44a9694bd05e64404456806d0dda48b404b90111df554d604e926905d654d404b8cb71972550675e867f2986469c9d284a91f960d747e2858d061218945af548199f6008426182d100da52047c890e7002e54b4a5e8097220222b477d922d0dda40469ad94d320224f7c87e548199f65204a8553ff8b1a1a1418482510c4a4ffaa40c09d290254fe15694f6a9030b44036809d012e54d465b8cb91d7a469c33f942f0eea0d9c1ae93a509523f2c7e682511f8a1634a405535813a54b427e867f285e4e948e0550ba2563e8c86c952d2986450a67dd53519f6439ca29907499f7027467d90952a1652da67dc2eb19f554d689590d926d249a2a8ecfb101563dfaa85c18f29ef13f48b94cfb80da027404b80ab1dce33ec67c80c1234e50bc9d284a90eea0d9c1ae90af21521634858825129031a14184862327ff12745d55369a25602ac84251b9825646dc45794c0a36f23b444f823d01764da28dac81b0bc546ce33f94f6a34f19fc176913b895250c438950f9915e22b4476893504761a8c2594571842a08ea183c6ed0eca0c5428888d929021c4a182c50f0c150aa633f90fa818319fc83a40bd860e0c14154889f018202f4a738570a14f0d2403c903ba45a24127e1c62f0bcd39f60d580789b0f16dc0ec409daa3a3f0c04e93fe9b07093407b4d81aa1613ea2ccc6ed0e8108b6456922d243d0276a9a809c8107) (ReplayFast.packedGroup 6 0x411405f8923040218ec9cb882e9247491c8e7852b0a6214043bd882fa39245ec1818b328fdb00a4947956f24451d0e18182d103565394174914488b7116c3f683eb124620ba39ec74309ee1cf2b4fc0ab24f95a7632680ad0a5d1ce642283fd08ca114239ac7350e7213ea9d7c311275d03f62f880fc83b704240ed569b8c9214ba452c8f311495a661e396978f8225423e4c7ab0f915a562378844ad273ce40d791c8ad2313949f7568f8cfe0952b46c1652c1d5a2e93682b4a9cb53949da56898ec614a2125c3c90f8a092c1ca52398cfe1c4a090d23902415a1e1e68392ad0b11242f44903842a08da185c8f512060c2a076c7c701da4ab2b41c7752d03207438a567f846e48ec021567d90461c52ab7c46d2add59ee054806cacf309b41965677a4a6009cb3ad2c926dd5876b0e85f8ace7230c4b24b33835e4b4c9138b32ace30f8cb089387246d59be1ea83b6acdb110c24c566b80f240ec1a55669812601b29b1c2d926c5599e0cc9642accb060c038566382be01aab30c2152481570631384812b81557e0be955eacbf15ec34a83b6acbb085415b565b82f601aab2cc2d92be14dee28185b70af218cc9bd5657a7720c0cb285655ab8e011ab27c167034211ec08b964eaca70bfca5d9651a0760d22b27c1eb2c9b537c90f564b85fe0d22b24c0ad00d5591e056927eac8b0bd4036536987c658440059368ac870bd4038523582de48d2213c47d084d5906342830124c5051605f88d5028958fe1d8829aac7b18ec29553ed82c24fb2b1dc3cb071d58e60c98070a79f141c9e75627ac4e01dab1bc5792b954ef605893bcac6b0f8c15b5633804e4dbab18c0bf118e235449380dd027e077c212562f821e07cab16c2ef00e158ae16e95f4ac53008c0d38074862b0c54ab05627918225f439356258022127425e562380325302931d263096525fe3928901920225fa26cc4ff09b200bc25e56218ca61a5ab0fc6490a5558764b288c300e9578627f95e0809301249a780dca80b5014024561b8342050a911c0292445586645f895f0bf5585e01a9222ac2b0084264926f280a4dba213c807084d584e46d925f056d55ae0c6956aac230f8c0b58144ac1f0684a9081ee836b03340da8156ac1b0f241c7560b82e24cc2af2c2f70de65792b04c50f011507de10281f7130d581e18492e8ac0b06ac5be5603a4fa0814a5b56018eb21462affc3f1059557f63b7852c8cfb19f4336938aabf702cc3248135041d57e637682a926ea13eaafbc67505f25092a46c027245a24d4a468076abeb025c03655f385f601baaf8c47b069d57560579268ab7b18ccade493189de02a427f89312ba957be0b28140a6d348a49368143056206749b455ed8dfe1c1457a55eb8052024c99c95112add51de2739476abd313ac25255e7899a1282a84c917245a186ca6981ab003a5422abcc935245a009cab380750ade55e2af2c21d07e20b32af1c4f90e0217a2af0c4d50a5512ce01084b2abbf18b429555dd8cd619ec9c585e288631fdc21855db8cea1c62aecc6d124e1575e26684a2abab1364054852aaba7033c2a051b58c721dcc29447db899e1f3a3c1c81d0e3118be2d5862f2369153e2d587308a97153c3c1854a81fb03f43ed47c9877e1f22a6cc03729b155060c19540aba3015c1ea813aab9f13fc280857cab9b0e0416c8a8aab9716ac2838608ab9313542bc859eab8f520428c55c58eb61462ae1c117070228caae0c11703e556fea40804a92c700d428584ba8fbb1f744b1898aab7b140429555bb857e13eaadcc361093156de0d0813eab2f045c0f553f3881627e297ac1af243d30460cc80709673304459c86ab16692df600f93f3008d075e1b9837903ad2dde347873f064a00d497a4b7199660e046904b6596ca2df45b8840916ed2d965b28b73082a2d9a5b2c40f083e2d92075c0eb2b2d56d67a081af209956ce0c581d6ab0b0e9cac252e9803e4ba403b55b186e60de407a55af86320c741db4993a45248b44c955ad89262512ad5c27d07020902ad4c7611f91569e47788d6ab4b09f413d8e10ab47243413e875906915686333938aab3f1f5c3e885a2ab3b041400a559b86ee088c9c5559989f213d43ea87d30e89565e3e38394ab2b088414e4b33804e01ea35dcb330d75564e27c87610e21304636286af18211ab635686c30d8e2d3aac8c7df09e6169aac7c4f909ea56363ea87d30e75562e013801f1cd9562600c9587803e011aac2c3a900764bdaac1c55b0bd5560605f8167181955fe1a5903b24653036a538c0ba44e4b4a599cb3318161b1c35c8b4a98172ccc5a986c1186d2cce36186c90d7a2d2235dcb330d76302c35f8c128d771aec3628c0c96672cdc59c86b7166555f628187690a5155ee0e48f04aaf306743055577806a1f3aabac0a500bd55ce01384b2aae3017c0308261247955be02f806104c204a2aa2c15b2a8a055aab6c8290bf555ae177806eaad30bf447fc8ff11b5559e01384b0aacb1bcc1665563804212c221cc11702c202fc06f88c5245a08a2161c00f0b62060c27d815b251601c42f38469058610e449955618a220232aafc0c907e2056aaaec51126711b7636e829caab71fc43f984faaab3004412a41bf864606fc047523786020ad226fc4df005e48daaa4c18f0bc94ebe37c93aea9ef00d4285808c98131ebc1e0841f1335)))) (q (q (ReplayFast.packedGroup 6 0x4b563b98714a57b232447251cf814e49a28e6c11701b9470e0bf9306a377134c25251b18b5e0fa28bdc4c709650a662d58298a28b16c40c285e8a2071bcc1f782ca9f9b0bec0364f39832601aa3f6c09f0fd93a1e2a9857c9b231ddc296476788da0c9a100c02901364af2051c201014613a4743420184025a9c04e42018ece028c74380a90402364c2519395281a15842a9819b026a1924032805f0a564b5401595cf0b4d1d9e0518e871b2246c43b3893123751d9e3b391ce9b23473c0c191c32816364479c8027239e028c743892f22f605ec7e6967b04020b4417482f9239a4514881827d2976085400d88bb11da08eca9fc6612673139425251cf9b223ce40518e871b26027427e91c30b6201ac03880a705a245eca9f91cf296e0ba4a599339220645148d888bb042a0bfc01388f905620f740ad80bb0192227c00d8fccaa7f028c743806b014e45ec03883032a3e46c491988bb11f20b44a5b82e922064ed48a2533985d252cc8a294432361364e054806a9b23028c743809300d6028c743953f2616024c0148d911b264ce4ab7818323861394a05553f81463a1c049850500d602743b3c1832d4917fe47788fa86a3007ca6942bb8a061d9a133c09900da141426a80352c2e17fc4c3852d097a099c236835105761cbc19340f1a97a065406485b12a7e4d540ad80f10bd21f04234893307960b844a8438582c20e12b60c2f90e2d5afe37c82caa9ab0584a6a56bd89fe133429656bb89c21292b5bd48d1159541602194c1801208eaa3bc3010ae20d249a2c8ef121148be01a87daa39313ec9a286fd283542c627193088ed71dac917504589c2128a051d6b7013a028cb5241f78b6e5412051c1f7014646c48228fcd002e156ca27910329825aea822c1f7014646c42b492b5289e19cc8819623239907de05191b103ee00844568935208a473c9b791cd0ce642c4a3b91c2a1635adca055045ad6e0274b5286ed014646c401081f72d6e0274456893509661a0c8e490b11b2636448228f390a2213ecaf4c5af0b5a0fa49d25045a45a5af4af49045254f16c40bc92a6ad7b16ac318850d2af1472696f8943115a245c91684fd23865af48e786ed2d7e41148e494d71e71472627e91c30a220aa48e4861f034a14642fd8747104e1ceab5fc5b127be13ec8e4851129a63ce2b5ec4fd238622b449a936f2d775ad48e656b7814646c401096b922f65adc056809921623ce4b5d88ad245a08a4a6994bb277241148e4914529fa473ab5dd6b7015a42c40fb80a32362008497896b11f995ade93e96b92bce00f414f91cd22f60a0c0fb96b6ad7302bca2856b789c2272ab5ac67328ed5ac627094eeabcf138c48941f7814646c426184c912264732051c1f72386028ca05c4fd013908b6251943128b9028e0fb84ff099a4fbc881822d281614b4b5896b5228a579c10a80190e323f243308673239e4734140857111d649b492093b522f6028c79c55e789fe556c41294090f7a579ab58d6b1228a5ad637987130e2a19ecb59d55b10495ac616980af22f5502e11684cd27de440c27f81f71b2636443bb876f0ec645ecb1296b105a6451437982cd09f6502c16456b1845a1ddc8bd8763239e13343b784ff2c4a5ac49f7910304f600f414f874703ee364c6c88ae32d661bcc166940b09f55ace8e7917b228a0ca410a9241006a23e425e89770d061c92a05c4670ffe4db42dc83e928161282b58c2fd06024514b2ac6f3059108b6266822d29c71c2c252422d899a4fbc88181f709fe0bcc8bd827b05a200648e18d931b2214b425282e9013202b43308705228a3ce4858857128ba23aca8491c883ef156c254944f22065abc8e68281003207dc6c98d910cf619ac1f4949f271620542f186152bae027426594b309f6473c285874b1e72007cb2a41f78aae07dcaeb91ba83ef155ca2791032d5e473414085ad099608b479c850b296613ec8e7874b09521c1438185e90bc618540fb90b10a32250c96f804b022e538ab57c4d12d5b19cc250422d8996007c2d682810032011c96f8943045a1d2ca5991ce845b16b42ab85190c2a08b4254870f0bc55aae26984a288031334294415382a61002b54d23b046d5a9e9ca96a589fa470ab51c27b003e0064b50d28f008d5a4e1748070ac3b06ac30d961cac7b057c1dd55fd8af21682af4c0732d2601d2116d397045a42c29cbc18f00e108b6a5e8fcd003e4e5c11692f0a9c752f47e6539783425994822528f915a495e91694baa48f14042974b33815a4a02491c4e50a5920be262936e8ef713249b747438356538a14bc5012c79080605484f104020194491805e840302a42789247239e36446c9806b0fda3ce403682d10e860a5c92295d50ef601848a291030a6214b400e8215061208042809257216206ac8e447439b22364c054806b09e21fb479c9247239e01b48bd8b33239220bc030928f052614c488182010e8642c2417cb332392043c6c88d93015201ac27887ed1e72057c00e802f236220bc85894d3077622ec8e1812f11aa060c7e6838520894a3e27880a900c21b6caf44b33815213c428095fc924700bc8d8882f216200746c88d93015213c43f68f39248e473c03682d104e20a5c149917b22060c0c3a1925123922304280890d0a5a1d1c1a4482f9b22364c054806b09e21fb479c9247239e057cb2381771f9a) (q (ReplayFast.packedGroup 6 0x5f862a192f2afbf006c0b6838101b95f761f19613842a0b5cb09938eafb70e0411f57d991da238abebd387027d073628781ccafab23544ae85faafa7232c478424b8496113abe8d63b00c95f3e07f949aaf9b1c1c27d52b38f1a4aca9b8c5d90e2d04b69b8812caf972544b4b8718af934a5422757c78abe552abe2c8230309481e3129206af87189c8f757c18e06178a607c6ad1826303c3598b3683130624411977caf7f1a8cab957bd803e4bc2bddc5510a8157be2d5860a932306844c895eea397472c3a780a2a433486437457b987022dba01fc237000e00fc06e57b7a99e1e8aaa8d55128312e063278b80880313fc20057b583425d02197c36b073a0cbab78d6f11d3e1874752547b814618a430e90aa8ad715ac2f4881528f55ece4768236ac6b0854b1a45e58b56062c2f2493b89da1404319893aabfb18dcafe57b1834a3b623c1c2f10f055ebe27c85e88dcb1a7c37257ad8c6614a20bac0c902ea03baaa6d5432a995eaeaa185b90ced5ea640887a2af4f208c38b57a58ee250faab6c1af2ad95e8e5a08b4510b62c9ab76c7712dd9578e41195e2af4306ac93257518d065d42bcfc4650e815e7691282b4af371f543e886e8a94313cca50579986e60ddc12757978a1e0724045526b8df249aabcac2810ae11de62768778af27200c21557918c2a14c2bc7c3112605135e26b8528a6af0c449ab578d8622397abc5c0ff02750b3e1ba8377059d5e262de84fa91bf114446f844caf0f004402f5785805e12fabc1cc7718ea0eda975c01f25d55d7e3e9873cacbf04ac0c5855f2ebe5df231dc63b248d4c1e276930690731f443e988988fc34994885477d8a12226c44b87e11072536425d965f097902de3be80b6aeff0bf460640b7816e5dfabc0d6cf02b95dfe3268530a89b1f7ca26460b8af2141c30554a18fbe1baa3bcc77926c3191c29841858b6206142f3532b859e4cac9b0413387c65a2a04dc029013604cca50577d8c825dee2af85ea841b04ac320818b0bd60834a6280f6aef30a0cb0a5777890207cabbac21f00295dce310848103e15dc618f921a832306442f5576f8dfa0b22bb6c6290a311f8e3f185a6aed700d428584bd29ee09b43b3576987c648da98ec64b26395d9eb828e58aecb46548bf8685232d5d8e3eb87d30c195b5634286ca826704ccb6a57618fa2169abafd69701ed4cbe0b1811707024cbabaec47d21895d6e0b196dd26765caabacc1932c85543e92093112a1d4cf60d2933d07095d5e31f85e692174c4c485575588ca2112ba4c5552e915d4e27e909aaea30bf439e574f89f61ff4201574d8d2a1302ba5c1632dbb0f8cb6e57498196533aba3c2e52c715d161c29018ae87087c32f574187c6050ab9fc47b2a1d5cf64038bfc9f8716ac7e1573b890220a4439550f86020b541a5468b82f6543a332c6510cca1a2ab9cc5110fa61f5418f86f90e8923fe1f188ff027d03360668014ae6f0dcc1bb8252ae6b18948c957338d0a5c02148c2d52be10a1e1488287076d5cc6288831f01195cbe0be815aae5b0cf419a8b0682471a1460740c7802a031c9b9410d8246031c086572b834a5c92b94c467064d5c0e16a9702ae170a44b8557278026093ab92c16326615bce28596f2ae470c7caae5721870210929bbc50f03924ddc0ae571f8c3617e2b42d25f11e615c419c93e2aa0b06641728070a6ab045c1c288db11ae23cc96f950481e34d540bd85b1297a5a14078571d86f6038ab8dc00b01c54a2e0078183251601f40355719906e18d43075717890218840f7571586f60392b89c38108555c4603f8014ae1f13f4745570d830616c42f4570b8716093a9b3c117070a058405f9366ae130b540b183e3246e4e1cb6e5707834a17e2b82c2e5030201c2b81c47b07c60d2cb45890482b3060c2d881588ecf261c3b394f6ae030c0439256ff88c61252b7ec481069d5bee31396f988fe07bab7bc02925ed073601881ccadeb13e438a56f38faa1f5c01a84c0abc71c64af18716ade3185c3118eaaaddf0bc4b76c8230e315bae37982df0e255ba630b862321a15b9e3ea84c0adcb0bc4b3e56e38e2213e42f156e1a126187484656df9c16388c1c28e96abb71dc4aed56dd834a050ab6dc37306ea114ab6cc37906ea056a903c61f0c52481ab6bc21d28315b56148805cada7191c29456d18c66183ab67c5bb12d15066166941905915b3612a84850e2d50ee27c87168383143c0e0808e87130e2412b49518f8a2542308c61128755b2e3eb8109076d59c640e8d5a913b2274456561b90460644971537182464dc2ad5c01b2b5519a62738668a9d30594a74541789f2505aa76c16529d91ce69588738a9cb0c24a7247a785aa59c21e1c7a7078536166c284a892cf141c4b343138a1e0c4a4b8c7d512e157260b2961a967318ccae44439802e10e2356c6ad1671440e1739102a68302549a0556b815655aab64c0a7248946d628091b4890b10d424241bf8a2206faa67c5b3299d5a660b4938ea447027c91140ed887e03b2a62c4412d314d7e379935e8df71beca6240eb879603aa95fc7b7257d5b1ea5396c5a44e051ab61c89d115a011ab53c5b12751497618481ab29c93646280925c82f316c40bc85e6816b02d46c856a588c20cb2b0bc8a1117955be30c956ca60f19242985275a4ea1cea611c6530daa308a2f2c6310bc9) (ReplayFast.packedGroup 6 0x268c6848cef1a1e27f44d9827d19f1268e1d3839b008a0cc41d2849509fa08ac51f937707ce0a7423d89a3274234bc13e8dc4947f08ac27e8045066214541d3839b06e64ddc14d8a3f18be34246278cef13fa26cc13d8cf9999e32ac1c0816714e62b9403389c498bf1454022822b26ee28fc1cd83a706620a6c27e83a5092a0ea423d89a32a3209f413d97832d6a31ba51fc33105a20b6416a95b11a39268e1ba837327a62c542088b1c845713f497b801d008a0cc41d3839b07520dcc67c8d8926ee27f44d98d2519b632dc00d8161017e4e8462f829b02764a2c13d8a3f1462010c4d188af00ce227c1158a3aad1f27e45028415142956c697b837706ea01b4163807f01715466022847b26ee0cc41d3839b0536314c9e98283278234da9e9c37506e62ba49448067139148ee91d8570a54b0ddc1ba92a4a70b107c2078bc0a6ef0be44d552a585d20b32945cc5f022e32da6c3c2151adb006cbed4ce785de066a625d35b0872130cc064bdf842a2ef600d8c6095ab0ddc1ba978e937f0e941d4837506f205546c396d882631bb4098428d85da0a324d5c37706e65a3a022c9bf15aa26ac0224b6b87c62b024d5c92f074e0ea45b589ab09fa2ef25e5c3e32b912ef626584c3125e0e9c1d484a525ee19cc01d951f1b8926ae49789ab074e0ea45b5d2f7007613f4a8f8c6e93570e9c1d4892f25ee00ec4d584fd2a3e326a4d5c3a7075224bc97b803b003a0bcc0388aa116d6487c11494d300ee067427e89ab0306339c66a85ab061252cc67549ab86ea0de467189ab1b7d2dae1d383a925ee00ec00e88bd25be4bc427e951f2a46330a56ac9bf008a0e9c1d4892f25ee00ec27e951f1a112a861bb837505be559252bc37706e65462146c28d2f3128ce1ba83731896315c6298c5f141f0e041f189f6937f54a4022404f806a4bda022c04f008a5bdc62d404f99ea011462d8a091aba26fc659804f1ada0e941d48375191a07640d59265117623541c28cd702b2295a504c37706f24f4a022c9bf1966013c6b68cf506ee0de408b80450986131c6ae9395002a35a400e803502de0eec6464045822e005c1bb8379002a007402288af115a2354916838529a613f466b8c8d251635a24fec183146526fe27e8d691367157c0ca95b0809f013c52b49b18b6e4dda4d5c5b702b9013e315804e935311fc4d3c8071795013e0278cf506ea26ac6ac89a724ee35a4312806b00da05ec1748cd7270a350a4d3c9ab1ab20e941cd8495009e33d41ba8373134e35a43128a0913fa102450749a7809e0e941cd89ab092a356467a8cb302da26c41bb83a906ea0de40c189a7141228140f081e9137e26a400a81d1005204ea4d3c04f074a0e6c4d584951ab233d4659816d1362060c66b83a906e60f8c6a189b313fa27e40f081e9137a269c0e896f7027526ce2088b7108120b844f049b186ea0dcc4d989b1081226d24d5c04f13562a560cc806a9357013c79c8cf51ad218940278cb3135633d41bb837900d600540c0801d19ae02fc01494e9191926ae659804f19ea0e6c1d48c5b0276045c4d54a5b85f601c252cc0bf29d1013e0278a5789fa35a2027c1e7009d28ce2d896d883cf066441182fb2db5013e67a839b07520dcc6ac8aa10c52189430f8d791ad235b452c81e703c207a4027840908164e844a9813b1466019c525404f9ab20dd41b9804f15aa295c54a83a507360ea44a981830276024c0e8404f8b56107c1cd837707520dd41bc881b2f8e296c09d804f0029296667a8aa10c4a35a430f8d6d074a0e6c24a8b6b06ea33d41cd83a912a632cc9d08c5b0276045c52c4b6b99ea2a8430f8d6d0c4a35a43148d791ab22dac2d583a5073612541b9881b0bce2f2c20b8b7580ce2d9a5b5cd59082233d455086251ad2187c6b685ab074a0e6c24a83a92742316c4a9813b19664a9408b8067149d2a866ac83a5073612541ba837315422f145ef841308222a940338b7895430dd41b98b6b177a107420d8aa100ce2dd25b5c373081210342058b6b00ce2a6ac12c2f1051e19d4aed98238896095ac10c2810095239e473804aae5f23840f643f581920fd4b974699afe6238a32cc6590d31607e8fa861b23f55eee2bb97bab03b10240f54873900e11fc43955a18ce25682c0dc2a52c4212741285819a93e1c52c0bc2d727c5605627a85e8b02719fca1a58118986210a189c2ef0625603e168806caf730b5cbdc48a1842a2282c06c54309455c56a27971523655eee06797ba892313dc31585750921602e26193eeae2b150cb8a43058b6e072418257ff8eea5ffac04c0cf299d601e31f881b2dc6407c3885805ad5a50c4a0158038ab618fc3ba881b2a965b8c8d8c5ad236160062ad954aafff206c38c477b80421deabeac1a52faa0e122a7c50f0a9d5ff627e8e3aaff70e0473f56ad89ce5ab2b76c2f10ce65bb2b2ec6290e9e1462450c0bf07c6228447d965cac6b0b5cb1a57f780325fdabfcc0c92e5d5fde1409614aaab002c15c44b3aaaa12cabfac2ef030233eaa02c4c900420a04a02936ea8af1f041cb49798e4a25dc4bc88f91236515c15957f391aa4fb2bf8c4e904015fbe27484a4ae0f5c1c1c257eda70e4e3abf5c8f927c55fa63ba96eaae0f5c1c46ec8dd12c925fe4bf93e2a92313dca4857e78d721b1c2b857e589ca1fb2b6ac4c52da95f8e9f1868512fd))) (q (ReplayFast.packedGroup 6 0x23618483e300f2489c09f408780da073c287819d203202fc87f966325024d241688087011a0bf434c88ff21c11a66287808d0b5656ea043c19d203241fc87f8029010e394c08b89e721c258ac878847b0d3207aa4f3d01921fe449c15383e3165e279c180952921e10afe7cd928120fe16ac03682d12bbe3c142878987011e4c2cb04910b05fa394c00e84fb057e43841f1968b115a4bc426184c72b664452aefd28120fe4f9c9ad93a11ca556ce28095deaa6716cc2da84f90a1a20dc3b095a90e261cec40c9532a6934d2427089fd2b6244729a4cd3b1a6e56cc88e84a326920aa2ad9d2312b6313f488a556585f62074ad4476b815e1daa297c7630a5d54bea9584faa6d35f342f35237aa5e141404c8fcd21fe559447188e111aa23e4036945105a20ba487890e107c64da4b6e9237223a448c893862d0ec6491aab2c09900da43fc04c813d0a0a077417982e921e2438423d83e32aca126450295a388061ffcba755658ee614bc30a86392e56448aa97c15f02c643fc04c95f2aa332a1c03389d6a7fb0604b2151cb87c65a2c49284249ad309a432d869a818f087406348719ad221c45fa885b185d35f616c8b6490e321644388c029ad321b4435885317f1040607f81010115040e2c18593097503a6081814901d24ff252eca5d0b22301a6a7c3e9237534be05187552395349e6c185188c030234236808a8bfb18042fe84fa850f19fc12840cd84a20f24143939b0199349640d95a899f3061c4c24ce980da01c466dc1870171335628697188a7b189cbbb41058a7a04140684cd3806a142c25e4cc9831604ac2af80f6996f0dcc62b89aa801b08541f1801b017e0034b4c4cb1a44a4f8a5f6c27b17d9311e1d3839b04a6311c33a82a299530634a5b4c9182ee52b2640c50d2651315e176828f0cea095a623c37706e60be412a4bed803e5a820c8c82303212dc6140827d18b528ce04a927e941f0634af94a078612350a4fec6ed0551113609a84f317d9017614e805c83cf0dd41b982ef089901560228a0700aa514c5198a3f141e007c0398045074e0ea41b9837925ee00ec2478b711a86354c13d9485115e13f446388ed1a9e27f40f395b319aa35141158cb102ce0e0405f93d496e30e9c1d4807325ee00ec247839b1466089c14d8a3f074a0c945078019003e01146238d71290a0a0445788d511da2dc4038818f02ee061c0c68d6919ae32cc6ac80bf2c212dc610a822705a20bec11b8d592a462dc2623c01f06ea0dcc16982ff04f652ec9478ae315fe2bf4460948505f624346c78409068928ce51f8a0f003e01cc02283a7074a0e6c1d4837506e6514c19293771a3a0a6c69092f705fe52ec01d88c1091e243469b82830eb22bfc57e8349082213f41688d25182234ba4d5c3a7073626ac12982ed0545283e51f804528a6315c62d92f705fe4ddc62982d300e60e9c1d2839b0752007401d94bb091e2304ad1978280ab281c5078a33147e0114052805507ce0114a298d1d00e61e7c3c783a7074a0e6c14e8d21064a1d6417f89c313e2282434d8d2713de1314b3b86b31a7a27cc3b087e494670f9c02a8d36941f011451983e7014a28fc0358fcd24fe33e40bb8d8f1992283c6744a3389d254bc252822707ce01141d3839b053a28cc13e8759014a2ef6036870b13a528ce0528a3f00d63f3493f817719b5281e022952f140e28cc5de8c4280ab4fbc129805525ed2ef60529377147e01ac7e6927f190a32240bb8c9118fe283c6404a33991a0e9c1d4803d25ee4ddc51f803b190a3224a8c827b00320b4c45788ed0ae21984a0f425386ee0dcc33f8252940f0ddc1bc8015006a5bdc02283a707360dd45198c4726824ddc5de8a3f19a6314c693829b1a4234741f184c7138e281c14184e71a6d311e04a80449467011404a96f706ee0de400a8035003a0e6c1d38227053601141ba8373268228fc7e6927f19b628cc13d8c47138a271c6548d7c988f131c65b4a339466311a66dcd591a8632cc5078cd6996f00641ba8373138a271c02388af195232dc6a28cdb017e0302654c38119620f8c654552fa8a60112a8ccc43074e0ea400e803b290a327c247c67309a21292226c48f089900fe004803ea90b132c93053d38de60b3a99ac38115c94bf69208301254b4c441a44a0f86ea0dcc507528b86ee0dd4a424cf399e60c041818c88a0774cd40f74d998d361d126aad2fd0a313426339871099fb40ec1a24cf399460bfc6aa4ce3803e52ea655c2e719370ddc1ba9564977b49f47e68d2480fb0dd41bc815500fa4bda115c2d905a63512022c04506620e9c1cd837706e64bdc1158bbd2c8a0bd412a824f0cf201441514a6594ca019c4dd4c5f830226fa5dec22b05f64a2c022833104560e9c1cd80711822317c0c98bbd053613f41d4839b027634246618c6f022e54ba5dec22b00e2064c0c08c110a2a011419892a525ee0074504802919e6085465584fd19c6330c6cc8bbd193532ae10a8cfd1906333c6559443017e006cb0b4cf399e632c46a78cd514b23222952d2f705ca56c40148d88a51708ac02282d11822317c16984fd147e353a6c4c3a7074a0ddc1ba82c7059a1be41964cf987ce354a62fc22b182213f469749a3898e4bc2115c04504564ddc4d182d905aa347451fc6f32549268e1d3839b008a0cc427e822b147e4ddc1f3829d06e6) (q (ReplayFast.packedGroup 6 0x448e28e80a30ee644542968f9b2bce471493e90fd04fa0cc44e984e5053d44763a692fca22b01b4174913f0a3a028c3b995e7238a3e6c19885050a063ccc19491c706121d344f849cb894a4df44e5451d8a3a442e03684e1141b538c298451d80da0ba489f82d11f36579c8e2927d21fa09f43ab8849066236346c586492156126424089c9141a28441a7829f09861d8c28e89072bd6471c47c93b51e6543c639d927526e9438624080a2a0ff1d5cb7e50198ee65b4a7cdd6b922e919be25284a30cde506a782d7310df20c7c00884fb011e054c9814e53afe622ea397c72f2bb134ee26693ee9a6f13849ca4d358afe12e2620d5b523c53006230846d041d26c619484670599237e3168c3b0fc318b43f0478591be30ec316878491bf214c42d884d18011f864338c408c5b21b442b862c8f0b214c4258bfc8c5b218c61f4487873a121c23388de8a3714d4ae7852a895b594403b426785fe33f4a5d40878c5a4454043907f2c8e3e6c056826709fe442c28289b11e09021e316911504ce141478284ff2216009c2819127010e448c0d594d3117e4c4c4af851b223a186cb0e85fb0ade20a4894864721c23e6c91a8e5309c202a499c96210959146e133862d222a1e147cd92770a36210a3c2c62d222a021c89182670a0a3c1427f910b004e534c45d88d50f0a364c72988bd25be190e9f392f084cf18b488a8087224634ec69b8d3520fe43847cd87e1203246d47298117246e442caeb84cd094a099c78281ab243e007c45f9313248e02bc878977322524d2488e81830b62155c32184fb0caa228a9a4c16f0775491e8da8e53010e18b488a92372216099c782801f21c23e6c69a907f022e1f8480c9123143601acb1e911ca46f43847cd91b51ca634d483f81170c5a44540439123004213849ca84a5223a05bc1dd8f050132023403651b58c5a4454054967b09ca023499c47e1a1c23e6c69a907f0c5a445404391231a7634dc1c281a5092622fc8da8e532fca24c43f08f04a36b021c89190e11f3634d483f862d222a005c9b390ff89c26032870c62d2d6244526a7c56901e134e60d592ea9a6b18b488a8bcb815a279e270961e9363021c891928100d644740bb9019133f06bc9fc922724c9252633d866b28790fd62dd83f4928b024c93b456ba71615aa322c81b0c89247640d975691ff05dc4c2462d8c5a394c27e93a1223920c633084a88f0b021c891818f032a060c83f97451f3518b62f2894911d224fc9168087224634ec69b862d21e213f488e855b06fa12a487f867b0cd64e2caa591290c3a1a640c7818320fe5cac80c46998952546c038462d85e6021c891945300da41fc04b83511e09179604391231a7634dc27e911d0ab64e54a8f84a90986442c33d866b00424e2caa591290c3a14643ad90f127325144179907f012e52f40388f051f36057c2a2c1170e850f961f484a48707156c1c1980687bf5bd42f343838cf619ac9c5954a86270c0c1a542bf8de213dc01796ab1a9e14d425d42b58b6e140427d42178b6e531a0acd52f0e2d021e0438217222a0afc88e8159012a02ac0c7939d25c63c148788e531036208c89490ff13fa1d6c23e912706064ee4460890d27760d2a0acd11520fe27f4893837d21fe0c4c16882e905e64384878830108f61d4cb81834b2032241c48288f9245a0ad415983dd00120564a5d957a86270df487f89fd224e021ca5e80711f36057c0c190190706156c31784a32252130cb2e89450c524c4c18943839a7634dc23f847b225243c4317881b0eea159c2ab981886fb0bec608431383de07cc0d081171e0a024c72942bf842e56c210cc1a12e4a238c47088d5245a264210bd6b10432447404380ad20fe3e6c0b782168433021c0548e53015a41fc04c8f050a0234ec69b85ab0c5a08647cd8c4b2032060ca8b4219a97a06549b44217810e02a472980991e0a007c056907f0a023e6c10b84c3099a148c9ad92f12216406445685b72af1085e04380991e0a02b483f80a91ca63e6c08b801f015e43c42808d3b1a6e12948da952b225213ec29e86ed11c2449c9169250839f24341a541b98ad2179208cc7db279e044601c944509490236385852c810f01b417d9349224e43fc043927724fe01ac0bd911d20fe01b480c808d1e0a068408c82e91176438446a8bca811b021c93b911d00d605ec80c927f20fe48dcad84087a1fe021c0468f050a1e4d24036806b05a248fc870811106265e5c0e489b100665ca40474111a23a3e6c87f9019033602fc1f181c12ad25842046c06d011a0ba4870408d837201b4168806b11f2231c0888f9b223a05cc9a491271a6a34e418482b3056a0014004800b0432085c1ee83e307ca0f7c03b9019117e16dc0bb815d262641fc00781cf1ca602348e68117034e0e0c1be80df123a15143c241cf9f364f5c06f810f28b506e69a49127117648fc8708309142e01dc885801f28c6394a08cc07900ea0c0c184801f21e24384b648e528223073c0ce8f9b223a05cc9a491270bda34d469c830900f222ec45f88c711aa23e498993f9203206e483f96fb225201b416882b505660f941ef80050012002c10b82bf0232044448e8635133e20c4b138747248e44543a982f321e10afec0e80dc811b045cc0e91cc810f286c7cd90ff2cc64d248939019017e0afc0ce80871e0a02340e7d23f21c1) (ReplayFast.packedGroup 6 0x196e134865b0449468e1cf9378a33f064c52d519987560e7414d519188120ac2658c2ff29760b4c6585187835e2df2855c019215544de3a696409f7f54aca794d7b82d60f8c53a4d79aa56550a3f3c0930fcd29760db9304824729740918fbf1af235ec8c884fd233243d64218569256a0654a578698a14713949184a5d82465ac47df41238246466452e9394978716dc305412382462f0c52e8649024602b481bca0d00d928d651a93f894bb13848c88a5d27b13cae10a936894bb048c6bc8d7b0c82156c0c784a9274e51c24a4c4e12b79048e4a480d300d6048c69b8a5d1cf33f340cd4a5d8246252427095bd233e428c25286610946150c035815f00da0b446bc8d7b0302028c93e90f500360e0452e810f022e39e4bf2805f00ca3cac00e8271048253744754a5d85a2006c1c080e5119a23cc89b823e82474f8c81b877f232225248518a5d1cf24e7c27484a5279a468c8d2874b230e58840915037a32225248519387143640dc9d08e7917d627f48cf53e3ad6a4e1e9ec91909293428c9c393e31292024c52e8e78a7af407c2544a5da34a464452e86252332547cb5a91872a5a468a52ed3c1022e46948c891a30efe132c3a5952d230e133c52e84a292934f5c8cc93e30a2235e46bd855b09521bb44a453e3a70e464405c93a127b313f48cc4123898a048a9ebcbc3270f138404c90a31a6e02a473c8117233235e46bd8f2b003e128c9a48543233e10e428090370b6e50c427d532b8a0214a289bc21505d244da983c76f260d486e2ae829898771bccb6b4bcd802605725e1c4fd23212e3ea938668970f0c8c90d480f82864e1c158480b87925a5a3c0c80b0f02203a5c2c37307920eda237c46f28952b5e42d8c30959f2f345e185f515ad2b161fd932a8be713d427b88008bdf17bc5c28ac70bea2e3a2f7c5f3158a17bc56745f38be217cc5c3462d8f0a30ec3168bfea79b00bc26993fb00c2161487ccc232f09179601394d3245a24fc45e92df098612ac03981dd0a2a187c28c84e909ce02f4198875901723a0c93e90f90bc94eee3359488a6d3008426396c2a6cb49f49b294b6a6cf0ba4b49806d26cb063c05c5243803209ec9215247a48e4bf613d92c38506021a923ce8304fa39225f5c1a517d53c162888f048f0b209c3c2452f8a0614ba106c55f041948de00b93669b1b1894b744d8582f63612318c6311b1918ee056863aa38f0b4cb3041e7831a079a0e2c0c9038947162dc97ba8f071dd43c1418b83165df2086c02b02190bb617695da9a07011468151bd82d24f325bbc50916ed46d61699476a35705b4b184049802e0122451c4f9114545d6270809ca27f1fdc27d51298c8e55f2893c0b32bc1448e08b9348a1fb05dcb2450aba886493c891503f817e05a4606472f89fe0264a7b8cd30e5e14b27e3c2ff27c53cce00c94049d03045c69c4cd585a65a120e4c5b7039233524cbc12b0ac6265a6c6c5ab2a91362e26e92c29a6b009c41b850d0e821cec17e868328e91846288809511b206fc3084beb870a187c0b0811729d529ae00094ba939713a49f7451d842a09f488e44eb8342394ca81445d89d64c221e2c7610e25077e28e809d03be4e845f54315834229aa12cc01904f6011a0efc51d013a2fac0ef96b52389077e69a91ab03be3ccc7408d8d1b160ab42ad90fd09525fdc33d866b238e06ce9c59486822711741e28259022606ca0efc3151d02147404e81df05e602ac4e590ab224e3f1c9ad903f09fa59948de5127862a0bcc28e809d297a2faa18ac0731d02147418a8019002e43f47e3911585f233a218ad1750a3a3a0400f81df222a44fca5d88bd25be22ec47688c700e602e489190fd05f219fca2794b7062a33a42a1815f02ee011c7e3903f04e202fcb8e8256a2472fb413d82d309864f642b8511580e6077c28e80b91d02007c17486f32d2633a40af81771f8e40fc00b93cca1f309ecac44f9b89ce02f269ac51d013a547c5f543158a3a027426184cb26124712183c315006a0c1a4e5c51d013a36346c584cb300a47120efc1df28a245d2126c0192a76561a0efce8103be09ec93e90fc83bf4f040ef801d001e34d4855806d0a3a027474091c509961d644e5894325be4bc402594851f8e043c87e8563286a093407949cb8a3a02746c68d8b1f35077e69a90ab00da0b4428e809d1d020cc46c68d8b2782471426587591396133c8d581df1f37146427e947b237a0e0c2ad870b0951077e28e809d00421d642658947127e250c486922d126a4b7c9b2834926de012c0ef82fd238e487cab08f329a6b147404e928117d713f48de476985f21c4a28ed0f90a3a02647998f9b0ed244fc0548e81003e579c8e28283015a42ac00b8117251e010a3b4c4e10946150c252851d01323ccc0548e812bce471405690ab1b1a362c3b484c9235613fcb58855323923f1c21c903f0b760fa23b4c4e10a3a02a474080991e6602b48558f9b066234dc8de9115115a48b49dc91c71a6a1da429380a3093212043138bea9a6b445445684e1094a128c3e1851d01323ccc6c68d8b0a061be498785290a6e52348d58d350d221e8caad82e91f91445628e80991e6602a4740801f015a42ac97890f9ad623f1a28ed5e7238a3e6c03682d10a3a028c93e82e90ee643f489f827d042a445429684c322465af427291ab1d020084b11801921f1))))) (q (q (q (ReplayFast.packedGroup 6 0x105458e4347a63636dc1a3876d1b66125c51f8d48892f4c6c3b6879510920e9c1d2837506e60a9c180832715fa2bfc5718b0b0e1a1c2c5888b090f5a10543f586a70d4a20245818b0f133222342ce859312222c0451e8c0916090d1e98d879b074e0e941cd884100aa36dc6b18dbb28660c9c6a48301068e2b8c69582f7092e558404e543380aa36ec6b183a507360dd41b98cab1936125c04e870d08fa2c5458e841516590d1e98d8747074e0e941538301238e0c9c5718b1324da1c344828b1110a20d1a98dc7470f3e1e3c1d3839b0ebe53743b287630ec228fc02a9433188e0a8c6b187e51b7635246d98c531a56006498d869b1b2a1324b118bed115e22d464b88ed121a4e9c1a786610902274404a8d02a6371d8c02a94dd0eca311c695875f1ac6314c6d98a3f1a9250cc3a395690cc24e9c02788ef14164c6aab4c76300aa53743b28c471a561d7c6b18c531b661d841cd878f0fca0e9c1519433147e013c00c8d491ac60e9c1d28c9714160c945f68b090d7a2c3aab0c47d1601552693482eb06ce5e62a79c4cd094953763b194dd14121d7c3a394f300e61d8c02a8db31b2a282c9558027095954be256801d25ed546e13e84aca9e701543b196f7192d53ae02a8c96a9c7015466f54dd8eca531e02a8d62a55701541bb837304e209f469592ab049d27464ea89d10d4a273a945d28b1b1150ce02a876318d1314e97e83a7074a0e6c1d4978304fa314a505c37706ea0bf49818c9705fe3522501ca030812282a7dfc67b1f7d01860168060955f4274557909aa81717cc304537986ca1b6c24d933f87560a72941d7af2cf94a06230835b0935485e770830921012e5e2328390967f44fc3044b3b90021a0218ac165062929ee4258afa8b8f485c110826b058d170e2e18b3b0b8e170453d45c3967e2d0c2e18a86909f21844278b9692d35fe41fa8968a42f088400a4b3b967629f2591cb2305562c4a8bcc5b10b5a0342512d55b25451afe5128a2d0d7e54628bbc4fd24052abe30d861721312aae5578aab0d7e29f28bac0b900d545ce10f87a2a2df431c0b68fe4a1cf02740b9816b1ee12cee59d85cb1685425605181df0c3a0272820c46303a92a3e1848a8e987300e4284974c986f059476a4c359c460f8c72f4c0faf0a12ec284849c969f1f443e98890969719d437546c18d8242b48208165237d1b06360900902d64322360c17102c6417a356c6c1181e1ab435886c916992d1e10d82508d83303c3568c390d6a2d4a22bc457168e1a9c36086bd169d2d1e5a386b10d6a2d2a5a3cb470d9230d25a4cb49242e30dc9bc8c348ccb0b74038408980660222131c71f0cc9097e131825e88730f54ae880572c7d10c6873809d087210c484a8a0d80da13843248a0c8dd31f7c37450e78862425421c84fd250245ca814d57911593ec609a84e900c93c7609a9282914b085445285708dbb0f5c36e44dd826a00bc26e957488633c74218917327423ec427384e101793ec6218939522e53c76218951f22e539ae0d089932e5d10c68ba84fd013a10c40ef84392b7910c67d88e6b20523c7427e809d086245bc21c90e728653ec68148f1d0356186c27e809d06a222fc98992352d623ec28bac4fd22e940a627e809d0a0a10e4046c06d09c2023425246f78dee13ea7cdc0132f0110e621c917922e602a4a0546398c724cfa21cd17922e6502c04c80ad212a10e4218916e887339ac21c84c92bce45da21cce6b01323c7400f80ad212a3e6c251854322f245cca778fb125e205bc21c8117115a0eec81481df0b6e140431995789f3713842678f9aa2f334dca8f9179272a5ad405e5179aa3e45bc8bc9394a6f700641409186a2f345e40ef8d37013a029404990950bca3c728bcd51f22de4e94a63909513fa45e49bd89531f614dee9bd952d0ce645daa63c18f00e21c3c97154afa03e5f0425454a1832a15a434c54898ade1a0cbc25433a46245e2218cd37086245ca9bdd3a11cd510c678e84d509fe10c40ef81ab0c364dec2b784bb005e39aca8488e129114dee89594a08863135427f86330af24f3c3e7852904de50cc10b8bc326f616dc32c81cb0c12253421854339e3a40a426a87cf003a53a405f9432a94324c47355489a46a50cea918fb0a257007cb0e50e7804e5a4487384e5267259ec1688a0d05d21c2c895852d042a1404a1981df0356192484a5477a4ea356a3f1c1270fc551d60d59502a8e3144401488d900be018430081012cdd51761fe873ca8970c44b5f425f84be0052a1ec1f311c6255c2e747f78fee20faa02c76d29414ef63b98400a553141c3ed84cf28ba00e432c93ce93131db4120460b82be5a4a2f5c2610659122610e82e1094a5dbc3404295903617aa144c62b0b5615e43e7860b2b9600dc95441bd826a4ef414a82890912070c0de96cb2ec22622244c13501625d8c107848900bd19c637982ca84830904a4f88190ce21c62120c7130e2a19c433397a88473006402140058482001411c53e38ffe5062961d3d921da4b0c72753d9a7b2465413d8ea0a7b309f41408e708caf191caf042258cae08923cec79d0f2e16f29d3c0192f291976112879d0f2e1974bc453878356069476853798d5e2d2a619c1ab034241925a4d37918662d243528b4c98671afc3598c32a6f31b1435586b7168d4c1627f84faa34b028c83683e322d5) (q (ReplayFast.packedGroup 6 0x316c04f879b074a0ea4a9186470c6619246598123072233d424d813b022e1e14523435b8f1e0e6c80c87e4858f1a8404f879f0f1e0e9c1cd869b1aba1ab426487e5166a44a436c42938d420e9c113839b0536316c04f878f00aa358c27086bb0fca191c89493bd1aea5fdc6ae40a180aa358c1cd8227074e028414e8d712cf62dc4149806d19ae01546b18c9b1a860e9c1d283a906ea02b404c8cf5191a0c940e881a115662ac41558ab4852701546b1967b18b602846b88b711936350c1cd8227074e0a741d4807121fa06040bd8cf502763564659811705ae28ea0f3c4e30ce61b9a050c0552bce358a04fc0a103ce027c6b8876f298d027e0f3809f05a2326c02a829305a6354c3b78d488527015414981e7010e1dbc695429385260b1c04f82d106ee0dcc37086db04a90b1e050809f05a20e9c1cd82a32f310a4e04f82d12f320a4c0f3809f05a20154b3d8db283cf079c163845706b6027c1688c9b01420de468e44578142027c1688d2106f359ec623435b8d420e6c3c787730fca0e943cd87631082028404f82d119360e9c19383752cf60a8c6238d3d1a82314c1808b23161e20a442a8d330c662c1a163c05504574ddc69541e78142027c1688c9b00aa08ac0f38d6305a63522115c0a1013e08ac6ac82d71a85079e0f38231815a283a0f3c6a107361dcc1d2879b0ec62104050809f05a2326c1d383270f2a089c14e837506e6126c22787090462079c35e423186e60b1c118823515f9079e35087630f2a02841cd83a7044e0a743c787730fca115c29283a5013e0b4464d832724462dc44e840a18142027c16880af00d9028604f879b0f1e0e9c1d2839b075255243b887650eea2a8402a87951b6e21043f28dbb1a9236cc69582d7013a24bc0f3919f18d20a846818cbd02760a0408b8a43148e29143918857147a0d6c520409f813e54a405042c787361e3c3f28b09173e2ecc5da8bb110ae1acc6ef40a1813e1ddc04f954900aa34ac0508055192e4bdc00e809f058e0b741bc42c781424bdc00e809f06ee0dd4036835d058e0de606c8d48868f009c41740a1a6360284121c0551b6d02863bb809f84865bdc050931b013e368c1a3876f1bb61dcc1cd878f0fca1e5425983a718f20a8c14184c909c2115c3858aea81434c6c1a3876f0f2a1b44121409f874a1e6c98d83470ee621043b784b304860e9c1cd80a109361364293809f05460de436b825318a50de61cd83a7068e1dbc12184d9013e0a8c29283a50ee6028424d878f0fca4c6c3ca84b306ea0dcc22b870b0e12326c2278b65064e3514180837889b3090cb7b839b074a0d1c3b980a109361dbc3c787e50f364c6c420879509660e9c15186e118a61ac429084d913a21b5e1cd878f0fca343c6ef848116551ac625983470ede0e6c1d382a30dc2314c1d287730142126c3c787e526361e541ba8373094a1c2c3848af315ee2bac2278b650d62363a26cc39b074e0d1c3b782a30a42130c3c787730fca0e943cd931b108212cc385870919362bbc57c884f09b102861a38243014214144f344d99aae377c6d3913718f912ce12196f7068e090c98d80990e8e0e9c62d84d90ede28fc6238d710ece34845b884b289b31e3c1d3839b0ede1dcc3ca8d7105461f9426c44b39aba1b6426484b28da3133466944d98cc2138422b424384864c6c1d383a5065a0d1c3cd878f07361dbc3b993d30f2a35c442081230fca1af436b42438e8e4c6c1a386d1101227cc12184d9074e0e9419680a913de54bc35a84e513d527be05489ee89b30e9c1d2832d14ad090e1a386d113e613644048243074e0e9498d832d1926295c98d8ca30d0a2c2c5b0827d190a1c2cb9b49f38da220243508243074e0e9498d832d068e1e6c3c7839b13e6310c3b993d3050621043f28ca70d7a2c4c1bc8b0f0a42215458349f38da220243508243074e0e9498d832d068e1e3c1cd89f305061dcc9e987e50d7a0de429289c293e71b4440486a1074e0e9498d832d068e1e6c3c7839b18f20c0c3b988410fca31f436bc3790a4214944f689f310aa27d2368d31b0f2a1b4436b84a490130d1c3b9880926360d1c50385210a4a0e9c1d2832d0e8e1e3c1cd83a90ede4f4c6ed8c9f2f061f946ef86bd003e27b44f988552c4d281e1a38a070ede327a52bd3d319e5281e4048347140e1dbc63a4a0790120d1c3b7801f26361d1c6ed859d27de314a404c34709b22024503876f068d281e1d383a526360cb46ed8c9f1b3e021c9e98d53238e497c46092529013090c370d7370e165e6236ccd750d0a357235eccf31aea281c646437986f21af45ae8ba90e161a945d246bd8d4e1ac45b1870b17650de65d38b6117721c2c35e8bb084871b8498d83470db20e6c1d382a309b20a7413883a5065a1d1c4048a57049236241218d75191a35746a1868506122d82121c24926360de4679824300a2276a52bc3470dc20e6c1d39339054520266b88ddb193e1eb46cf46e1868e1b6c85883a707364ce414d4347868e295c37088088db31b643ca46e1874e0e6c37096f70545295e02a8d63263636dc1a382710e8e325c18184ad003e009c6348a091b2920261a383a707365bdc15186db09490d1e02a94c7068e295c4048c6894af531c1a383e7255636ca404c28304f636cc52b8d2a868f531c02a83468f5b009c2cec3030959125e1ba8373162a) (ReplayFast.packedGroup 6 0x6f25b8c01b114b02fc45241bd8c6e06f22a2c61b0a892d8e3a6859c96bb0b7ca48873096571d64497843096475204ac346058a7618142de4b1daaa21c52589c17b2d252c460d796c525e92c3e60592f49617098439782a2960b16d441a85f30c1d2ace149899da5ea06bc05f899c954302e40364a578ade12e2503c027237927d627480b893570b24165822307e6506a4b8c55309450436085810c92d34e2ca7d48df917622e646a8142909f14042d984fa8f7713849f7479f87e20b3411189688deb57943ca451fa8b20952149c293109e4022149c51f1c2e1bd47fc829305a259ec50346f58f763ff428f8e1705260b44b3d88de8cdf1384337451f8f763ff4141803d0d421bd47fd829305a2334466786f30f2a3fe414f82d91ffe01b40388c11200a22e44b887150f3e0fcc1f489ab0a4a147c251853709f51e7e14982d10dea3fec37987bb1ffa0a0c01e86a10f2a0a7c7fc82d91ffe01b403888b912e21c5416689f50a4a1d8c28f900b2c4a1e7a4fac6f51ff60a4c16887bb1ffa1e547fc88df85b23ffc60888de935713f480149718cd60a4c3dd8ffd05a21bd47fd87951ff20b647ff8c11200a01c43798cd1199e1c2440b881d08760fa480682cd0eae004ca0d84a3299e1384803864f2006185c5a048b98de6129438987170a4a207421d80b92a721dfa3cac6f326be087433f96cc8deb0a4c3dd8ffd05a63fe450387950f763ff414982d51ffe467c7b282d12cf6385c00b82d31ff249f404c8ecd050622e437a8d3b200122e63dd8ffd05260b4cc058ff88fdb1d3414196568f1f0c0c41487288c0318040ea46f5ab0e22e44fa469591da4f122abc55727750a4e3c7900309c21e3c80184a505261a5476680990e1601b234ac6f520021fb470b80210d2a0a4c3a3878f20061eec7fe859d0ec6402a3f6c293094a1e3c801870b2cf51a5642790090f763ff413e93ef1ff10a4e25286f520021e3c801884f20121eec7fe8cd1199e1a54141827d1c2e3fe43f680a905264c64766900b2c420ca43a6868506062eda34ac4a50dea40043c79003109e40243dd8ffd19a2333c34a87ed2cf60a4c766900b2c421d343428303169a2edc1248261053a1cbe1ce832c8d2b129437a90010f1e400c42790090f763ff470b84c900421a543a6900b27de48c437685031ff2026493096b71d991a565c1937d166d12f601c869509791bd63c790031262385c26684a50e5e3b34aeb87c30aa625c4a8f9005135600e437a49718f1e400c42790090f763ff43a387570802191c80646f58f763ff400f884f20120a0c3c7900309fe13346688ccf0b3a402c37a950714ae0ea44b893ce94af16fc3c790030f763ff42de87f9095a0bf43b1874093571e3c8019523099a1294aeb84ff093612ec2bf81050802005413489708f1f213c80489ab0996385c9d0878e935726ac7fc87bb1ffa145452b8ecd09fa40149d08e1700322fb49b38ffa94af1e3c4d5884f0f764e8414f8a571ff61eec7fe884f201226ac7fc827d05d20df43799413297a3ffc1cb93351ec9295e4d587bb1ffa213c8048ff904fa33446678215223a402c523d5e9290d2916342897f860225fa521c2fd146f0ba4b2a4979860225e22ebc5110bad281e4d5900293eb1eec7fe94432466494c7fd82fd2646402a4f9c76d291d27be95291c693d70ba4b3447ad8ea61eb24f3c01f2b0e22e4928492389f6556c2de484fabce248c801482f814e20ba3ddc7bb2d72400c42789ab99a2333c290878e92475ad43c7484f9ff2213c491951d20125fdca8f900092475ae446fc78f2005213eb5c90030f1e09dca28900b1ff25ae4801819900ce06547ff8f650702547437687651f9227f469290092826177c803900d072e1d5430e8bd68baf17742eb85e1268d20be036880999ce01aa3ddc92f1c2d1e7ebfb90008f2b579c804478f89fa40123b3c8170f451bae286876126511b9e1e987e48dc311b49fb46098b6a182236dc44b25451b662ee864e8daf1eecb43414b82964b82085c10b2b3903ee07d811e8da303ec29980db0ae64a7c08f46bd887654da358c7f725621c52290d4b70cfe513c80f85e12d810f7e17d819910460f7a271c0bf29d913661409604896702bc296449b89aa12f222bd22d06a10ea628097ac86f359340f642c783ce0282150c05518d1079e02a81e6845720a4bea41e7aa52079c97b83a7075224bc01d41e79542514c02781e705a201b40578d490542317c04e82d704550a86681804f192e28246348cdf1896548c65e41e7a8a6013c50482f300da01c40578d4905424ddc0f342a19a06325c63483a507360ea40c0819319be074465e813b034228da0f3cd2b141231a403883a707360dd41b9809d091e0a846d9828115ca2b9c1f1838119be05ec65e40a1a98e028469090b103ce26aa15dc4e10a59079e05096911a4102860f38a09014222ec15d8d5d03ce5bdc6ba83a7074a32341968a17058d02860f380a12dee3232050c8f9057635d405082d1074e0e9403993b5065a0b1e9e98d428577079c04f94c70527140c054892283cf531c1498d71074e089c1cd829b013e1e7c163867303ce5ab4375858f08020aec34f43778f0a237c60242c78526138c6b84293844e02845b882930e1e01546b184e10d4201546b183a707360a6c62d809f058e13fc294835b00aa358c1d3839b0536))) (q (ReplayFast.packedGroup 6 0x164c7c28b4913a21d8405c90cd0c3a431ca648d570526506c05f94b10cbd4cbe98e803d09fa1bb402285151a1641ec93e82f9296e19fca2780b924725b04288948702621d842a9955b0b7a0604a04531d886a4c749e084fd2653432cbfb90c8a63b10d427e803d0a2a41ec865909b24fa19fc05c843b2116216c9e190c8a16f434c3a9909e99ff13f483d443589fa42d421a9077265242e414084cb263a33fc00c8fa305e627f414995f5216e461c7744cd78dda144466b946ca65333fca8e8602a63b4c7467f90bb2a523ba400f843520ee006417993c12172498427e88ad00e242d4916966502be52f403b82931f020bf418480bf210e1bcc9e44cff99fe4c7626593c121714b863c685bc99ff4b8484b843520ee33fc01e80450a2a180c2ad84a90cf619ac9c594871dd24d9cb519086a6371444376831f02a65afc51b89ab220632141f98d6909521d1463e8390a5c310d483b909704f600f485d87530792421c37982e927820a7ca0984fd216a0df4a5e90a51f024b761cb92db85b24cd24f7c81128911a2e2d4817f0b4d04c6a5b82f9289e19fc29086ed0262355cb60953328361b6c10f8254886b10d4301c4fd216910d667f852087930c0413d82d313dd09963e383c907290916224969683b3099436a929c830b1d54bb6417f8f864d720abc195297a16c407f410787025c6c6b640ff81921a2c0ab81c503b20f5c07f93f5020e529407782c104890396a85843503090386072800301c1020e0bf85b1019255140e291c324ee36042f380830c0607f41eb97cf03b109be6d196a484d309a41378014a5a30d8c62d46bb8d5a49c435d52ada6ea44fc1c85243898e490a3dbc4cb2c01129e3db8561094d4aae35d929d0d594a96756827d1ca944a62709128822313fc26684bb022212e25c5d2fd23360a0c14090ee97132e2c5c486a915dd4a8e0cd8067089d4a7e27e9204906b20d433b528d87424d32945c4fd223d4a0e22295b8a50301546955279a7060272939c18114b5488e16a914c9a1f0f3c6878249267d488627e9106a39b40b41f1912ea3630e8c1d78494a34f46348be8685231d466622f83fea26f44dc18183011e2144de7908309225d449e1d083b105454066194846726bd098613096a4a01b09848cc832c892316b4248500b89f2551a146c28d234d402616a976897db0bec5f6500785e25a0a4cdc3bd133514869bb8520981f00bc607485b899244da3f0c85b0fc118e628086388deb0bdc37a449b89fe126a802c62b2bdd32de2819688852f02b414b428d851a32da487c7b5121d400e27284a2897b142425e4ad595aa4a2a066c373019925d6ac789748efb20e43be5001802e4d5206ac8ef01a900fe000803e91430b5c45044918f3212427ffc4e905153ff6bcd937e8fc31d1c3f04ffb8e965b527fcc01723993d9600c932e9e5f058499e4ecd82e25bea70bc2d92b55377e0d782929bb71184bcf4dbb88c20c9a6d1c39f24f10d961b283cf25021d126cfc7b70e21366634293249017202c1e485478a8e1c426c8c7c7072d363e3ea83af07661f4c19287449b1313f48f04d75801608da6b8c13509e655d26b1c2151abb09ec9b44d598eb21d4c90a4d578a1e1bde2da86f6836f0e84968408f8a2206fc46c808f038206dc9ba879d1b31354e2ad84cf094135162d894b2979b2f341664d43804e06ac03a8d41a9be4cc225ac4b50d2d34f63aa81229a771a5c690c5031a3b14c494e873a93171f543e886ac921f221c37348d19d7a533a3e4cc7d09491b4e27484a3051615842a984a509ea0fa41fd8bcd158915362f0940886cb0f3c1b292d88413082498f42638da6588207dc53301f623442a6425b84b6098a21fc43f255910de487898b0f91052e21b814a848f091cb064d0f879e0d7c24a443d878e10f424a42bda57e1c620a5c2bd0295222644492cc99e716ac2f34b3b89d2018a447c20b111e56e2441d4d9098121f600f96528f731ee437346dfa5ae5bfa298c73b04da1d02295c6ed0ebe1cea28dc7730e2511a623e82d52a1d0eb617f903e841f06ac85340b789de02a4ade40b389de04d4059864919ce0194298809f016e49cc1d6820f0a350eb63249126816f0eb427781350c9202cc032853119e602dc2d388830dbe21f41ea85a1013e488429593e519ce4ce4a2d855304be4e6c14e84691675146e9cd945a875b13bc1d6858309450eb627786490166042409a851b0b51083e324852b0a620eac1d283af075a083c98e846519e633d43c6853525b616a267ac57d2b9e183a679c5a125ba169a234c45f08d257ea673c7d72ec114ae27a852a99af5684a434cd1984e30a44318bf2999f1dbc2984cb387d21282653c7d70faa12e23cac2e30f29327e8d8943a89af1dbc27f84d699271d947e443d787420e740ec43d587aa0f5c2d34c8d90464a0a642c81d05ce56a263ed52b0261147e170821d0a3e545263ac2e500dd0c5e11083172ca9316e8cc938082a70ba43798511063e595416580110122054c398443b85d21bcc38b94b712f64d7c10e9515063610ec35e825502f60f24629c7c1072525fe169897e981309ec00c89e6980b02545074bed8332578a5dcc4cb30412ed60bd8f2f2cb52ec60c0962c97530eac1ce82a2974f1884ab647e9a51a5654164446388c60762144c62b05121fa428382c2974b18cc6c841bd89d2) (q (ReplayFast.packedGroup 6 0x16c57253298eb2009c17f944305aa12b445d827104fa23e4159907b04224b2e17c8286a4c7040428a8eef0171434608090b989fa3bb269ac1010a2a02e4ba984fd0526040485a8eed215242dc8459693281a066a5c1c6ed0ec234d2554c5b30ced1b865c18067155104364bd821d2e160c64ad786e1021942de17f82d507c65e74a21507180160ac2777c60307ce040427e8eed219643242629676901f11b4965832c88774f8c166430ba7e2050a080d529008a10ec0808eef00ba0c2a15bd7d7056d0c2e0808fcd08763bbc0808d57020210ec777830b00da0b44035815f28ca0674aae82fd052649f427e90a920f61b961f18215101d0c2e21d810100da0c2c3724f0598fa12a2777c43b01f201146288a471a21040621d80f9008a024c6288a4701f2024cbfe405d94361444a88802928ca236493e89fd03aa0e841da8101036601726abd465290e0534035451d8ffe100a21dc43b247e147268bc3811401147621d806b02be147493b8a1b03320a4c9d08cfe9a27231c47693d499ff03e47198e411c6237fc71a900907c65fb228ec43b00da0b443728d1119fe425c85d83e724fa42e428e907699ff344421d86e51a265d4c93e875300da0b441f38cff148a33da689c4fd2195344607c97fc8dcb13f4845443b81f2024c7198e410ea638dc21d8e2f0dca38c41698a45278238fa66bc76d28511b9607c80931c66390471b843b1c5e0ba43798071282613f471d94bd06fa37fc1cb8e3507020b64a0086732c4238fc340c68516d910ee0498c510a425ff221ac97b26be087421d808500fe1cc400a87ff0a7e1a02185c2e51e09084e3798b1c83671bb4a43875f0a2227f466b95a10d1a1c44a1494770a5506b63ea975e82370bbc60840f99aae498c28a803d274a1b9400c822703660cc421a8021098e0bcc7d1827706fa19ecafa94bd0526057c1cb8eef01f2324c376876513fa34942f08735094602f408d8519035a0e0405f8b6f05ae5b8418893c8835b3e3430e8f868237011408d80bf161e42dc3aa90d082373e243aa8f8c81f310d40d986e505e609dc1be95f5297a089c9d2867b072e3bbc0af8fa3052619aca28801906620084022907101f25fdc68890ad1f124e2c1c080bf1142423c3798b5d27921c5486a82fd06b2177c3a79627179221745eb40f98032008426390d31a26345c7c590af2c460a041c080bf115a2df49b48049245a06b407c82150426046c1859232a0e3089c1cb801900420d741b483670dfe1c2483897f7215a3e2405f88a12792423a838d0d31f1642bc140838115ca2c6c2108b149ddf3bc477390711d6a324c3b289fd1a4a0e042ef8ef51dde1d545eb5263ad6a355a915c16713393bbe777861d1de9485e16b80d89aaf1b940d984350042131c02293c109fa4ca48648d0b05e6324ca1786ed0eca588cafa866b18fa22b477690c7245a24d46ab948d28be558c3f784f5052615bc1f4941b2ba542de6888c7d219d033e3358715200e20441f4941b299e5d24067819aa0e33bc4bfb8ef295670b5c6c347358042131c49f8943291a355c96f84f50a1a1cd43f7804704e22aca5cbc2f327d52ace1b5887b172d1b960d98ab329861b940d98ab3086a19fc9d290710e8e0a3427e8d0aa0e3513c2359269098e011427e8d0b2192432c776828d28621a141ae932124c60c248454ab38dca021c0d9843520e242dc5598ee0995b12942c684a8956733c402282f3285e31f483e8cff04ee057c7d18ab3195942dea9481b2a0e300842638045210254a43a5868509fa498c83d82fd242e3e8c65682f304ee41c4149801702be1bcc1b84d57804248b449a80772ea245ea372c1b305e61dc4a8e867304ee4faca0186ef19fe54d41478c57304a1b5c5a386e499ef13f48644cd5802e4e3c91593588367355c21a932f036633dc02293c1213e5fdc8508cd507071d1c3aa83830245335667b84c7008a27f484e8cd50a321874091876107053356010894325be52149e0909e836710d49979243116a00646ab803d008a14540d98759216e4e9433086730cf619ac66a8d112716423ca439366a16f4e9433990b68367355c1be8435098e4cbc92188ad126a558c96f8943245a22d4486827b008a146430a933d13fa4d1c0d9876110364d365a78382836727f468d90d10ab617c4254921f0cf619ac0d98ef4a68f2124a3d82d9267f11f41a7533da65e10d49218d5706fa22d448688af11f223b413d8227007a4cf4bfb91c7267e4e943308673053e42b486a908f05b2206c174834f000a107c57c533f86fa1454424849927820a7c856877f08fa2ca299ec37d044e42bc16c834f08fa435c40d93a50cc219cc002829f083e1074a8c8af8a65f355c9978cf70a4241ca997cd57086a0ab40228cad002e4cbc83e89fd21025de4998d3c1010d4cbe6788045195a005c9e0855b010e12a49ac867b0cd64b7c9c589432a961edc30e9082a63b19fc38c4cada63a0be429094bd19594c7667890f51ef5355e27e932f044e00f421a931d27820a7c26380451a16426c86492c324861d6445692df245a24d44a1917b2ac61edc3419331218e31f46ab53318dda18742f890cd243e1d8477689d315761444040873e9aaf10d4997909b248622b449a917b0d064c749e090c925be250c3db8019115e00f411392c31a160a7c3768021008a145425284a9286a) (ReplayFast.packedGroup 6 0x287438f89eca9db46e4a2f825925be250ca76861f2782483aa76c63f103614643a3934ca37318fc40d82f30eea5bd438a8b4f2371459e07c9167125e52c4a9494ddad6a37daa58c2f3297a131c01094b12a52531c97892df128659749e08f60a98f4f0476354b1abea5ad47af51678c5e03e4022916728e218a430f93a11d5551c69e99471294b4e84a48d6b51ce951c63a9947127ce1462a40c01b114151ee99b966904e20b441a754778602471c48093a2a8e3250447c91c727424f0473253d3ad6a4e847565167898e008490a93d30c52187c091944922cd4f4e2638021242a4f4c091945984b21d4cae353d3898e008490a965d27a615ae49f8943126a4b7cab192f10ade4f049d2855b1f7635cc335867b032a15aa90ad45f28b24f4cb5a9214a8bf4f048d053d3a7a60962a2cc6290c3e484a317d4590c5e486c022945f0a1e5ad4a36d3a11bed486e40f921aa8bf18ac2d592f909f61246248949ea8b3517ca2c462f8ab618baa2fc019004218ac8b789532a524f047d18f171e6a3b1c4508edca8b300f428a9432a8931d4c1e454338b564e942ad82990e1e51bc036850f0171500e457821507025eca9fad6b5010d4c0ea948ecea2df208c0cc8cf2906b18ac40d862f0eda1f7c5a788910aa220d4c034dc7a4ca48cc0ce82fd02ba004c9814dc3878e0e3a658d4fd03bd04e609c812c953f077c1cb916f1fca0e045008b6f00ce2a7a083c01b05b2041a582c0271961204e0058d6c8ebb1bf4b8282e513560fcc409880f160911d628984fa87332ec40c09174838b378c6f697051bd105660e28d80820f05b40834115870a3892067c4fd02b224bc0ac833101f2011417980cf0e361bb43b28c93285e54a49e080871b86371c6e48ea11ea600640388c7d098e4fd439a815f240646fc30f960506a234e40d5851904fe09d445f8115262607bc23f847507321d729f8c50d2ab646d2067c2f301f2011428a95f52782021c9048dc91d423d4c03884c700424fd48df921722be1bcc9fb965d24161dd4bf480cf27e2480a9fbcea100423d4c49f8943245a4b7c93392f120be2ed47f353f5a33e2ec47f38c4b20bd4fc630f83510356146445e88bf1236257c2fd871d2ae54f262a194cea67b1bcc1748712a1c311ec870415982b24f0407c804527924cf417d956514b659a40af818109d213f46e4919524163d4c82f87c91866499c90194df2e2d4cf602284e9281a13f499e53e3812600a4ab8955ca67b37248ca91bf1fce4cf43e4816d1ea6480c30f8d42a79303e49e4956509fa021c75092c3232a482c26380210032011c31493d3a90257129e4c515279202e491f93c4a793054c9e2c4fd2777021c75092c3232a46fc8af801924860b6410a88af11da15c411b8661070250d47f3539b863e0b229bfd2670342496ea6f8ecca36b1434ac6925b09f5056607c80452782056404380f9008a13f48da537d84425a928dad2091b924654274939f281a12943a9855328623f9c33083e9003646d48af82e913d63d4c9298303118224349b191bf2e0a0fcc82f82cd042231828dad1c7236a497c13888c1266e494c7a9415989fa021c75092091b924b0c8ca84c70ea6490c60483c9116a4b7c7a9915f121a250c37982e92cb21464b2e91bf0c3e482c901881d0a1e05629aec2d90702201c215535587ba5c829a3c81d0eda1c5261bc171186d4cf60499470a65f0b6423d816d2e254ca675187531ce1440e16f8714a1a31d948684d11804e3442868c2f1102e3f2285cc3f305990fbe1f982ca86370fbc18d82ca94330b9c64286ed0a22521c18f91032d7e59541f982231ad21e8c3a285b32559278e27484a513c61c2c50c50858c0e4ab283ac0272ca541c6424847d09321dfc59446e989e61ba26c8cd8d21993446184932492f30b544bc4d0b85ae4ed267fd60d2fa1180e3a583092fc503e61b8945101f24e8430140f98c060dc450d829300d6066403682d1020203e428a8e3519fe38cc6f2936713fa38c467b8e3c99ff0404301837114360a4c035819902be49dc28a936719fd302e605945e99ef0bfc0a3460386e2514430149fb89d24e7c6c889fa8c07180c6888cf71a165d4a67bd0d1004e0dc4688927d247e0f9cba9907109fa422c99490c886e333dc842811b210a03e467b80a71c6e04046f2802720ea42e416e8665275e0c4437c94bd2cca057c7178dff0526006c1b850b999ee029c07c908520ea38c471a82f31f465474a6186ed0eca324c69294bd052638fc7179413250e390c6ff83e30eaa0e041cb8bc0a0eb421407c8cf7014e38dc0808de5004e390485c8e3105ba52f46ff9665052602fc332815f27ce547437987951c7e38bc3a58685003641d285cca17117a246ca8e83471c7d421667b80a71a2141d699282fd279141c683a9085215a0b4c17f87592a3533de67b81010a2a3bbe9d080b8828f0f8c0d794a71176235447c9071028d33deba98cf70202145405c8d0ba33e0bec52d815f03020a4c777956509fa0f9c0808045216a342c7768f85219a43243ad84c52172146430e90c724c713a43e450b9928224fc46a922d271e510c91983dd21160bf4b5f4d35803646f267bd7531a6a040428a80b924c6180c1f390b9098a33da85cc10121721bb427e83e721524324994908b05d22c4cb4994131f0a503c83d839705b209f41c08b6996d2)))) (q (q (ReplayFast.packedGroup 6 0x596401088b12909384627e87ab06e2503428a98131e023c8c8cf8f3105b250d46f98e110cc20084a428f131d0722bc6e4c8ed274d1eae1b895250956211c5198f52886f1d6413e95f1000a1b3c1a787ab077e0db4240843686e33a0c27e84ab233e372413b9451125e0bcc808815f02f60dc4c098055004e50d49dd81a124ce4d3c45d88bd11aa4b7c48d834702860f74a2593f6a777389480b97f727754d3e01392672cea4d3a9fbcea3290a447a9e9c3112896487439e53bb9c4a418480b8ce5003231f4140960520b94d3e0d09267117622f446a92df269e43ecb118e7ea69f4d3c698911f21be31f4ba5911aa69f588cba08e60a69b006497dc1a124370a045be4dc9b02650346e451679ba21c5a6e4ce8309fa01cca928515053e384496194350cc237240c380b900da0b4438591670eb2274a6e4d5250a2a50d433084fd258601cc708829f00aa467c74180271b9201c4168870b0e1e459c3ac8b37095a2d54541849f05fe04ac9778d851cc259dc8b0913d1aa202ec8118c7d08322c448ae5167a1da39c4898821504993a0e27e84ab108e4044a928cf9286a061c8cf867f2d264eea708d69319b648fa6e8cb830dee20926e4c27722e931de26189128d1b393c5828e60850b143437b93f1104a1a3414246f78a1a1bda5a3c4fd21d927d627e8f22912313f4780467989fa458222ec4fd232d0c9e0108017022e2d1c4d14091a756599c33c92b50a3e011428a852105f211741da83a3075e0eccb32896911220e4c19381d509ee5564048433386662e72423c0cf108e31dc039851524fa4fbca6189f498ef011427e8c772bee3d4a63bc51127863724376948705f252dc33f944f02625b0491c85372ab61d842de93fd0a992d1e9a794d4908f211c06784fd2786482493e82f90cfe4fbc27484c31b9203e4022851501724fdc89d965d0eea482a22ec45d0cf249f417c94b701722bc4a9a877105da315c1479825065f26346298b47065d211e067884709fa03e463b95292786480c8ca927d0c3e1d4c0498ea1098e008428c89430cfe50d496f89a31fcd31de9e19208908f211c06749459c564ff47424847808a4f0c28784fd1b920be4a27867f3036154ca1885612e86518427d45e5876a0ebc0e892fa892318fc3b694588483486c41a8490819f033c2f282408d3f1bb4a1445e581f2211c4a2804513fa4fd42f296b50d3e5e8445d922d11aa24fc6e88c77125e3e8c70883851c5137463b0881b0c7e4d3263bd4a50c3e4e849ca8eaf098657122f2c9fd0dda011426380192d6a31dc30f81ab2f4234e4b0288bf022e09ec9898fbb272a46e43b296e504ee17947fa815f2df131de7f68dd10ab612a43358c4b0cf64e2c83281830d31251642380730a2a065493b82771ddd211e42389452a52459a4a2c0452d6a51b402e8c77148d211e07c8945108e27f4a9494c71f464f047ac8beb1db9211e9fa8945007a03e4022851513fa5ad442380b91eb2531c0358beb03063b72423c9fd0dda14449e9861f108e1d1cac68a46928b03e4a38945f2d6a157c0788953032a51b44a28e82a8e3065413b545f807a157c93b80450a2a02e4a5e9487148e12a4385958ea7a73744523405d81260172741ce291d4e467cb4982770c3e3a0c732975b1ce9360e376875f03661444ac64ccb88f63cba54cc8c72fbd18be0338a988483033c12080f9008a18bc9fa93d3199624bc8dc96b51d5e4e547d184c31c5259746c1926699974f4c03985152d6a529492988bb11f2471c6658faba7424d9a665d3a11cc918be120807301f2011428a84c727ea0064a2f82f3297a51c47d586f32782156c7d180712802504c317866b0a2630cc39892eb2716045c6654fab85e652f4198803d004e14549e093951f460df405e92171f56312c812547185e652f49e08fa31fe6312c835545f898e00f401380730a2a02e454a945f181210c490b936728d34f0489a545fa8be5a8c91f93c122d1516640d8b4f300d51264638f64908f131cae38846a3970c048e553d78c3e5d6a997c75304f6596290ad0e1024611fc21847058e0a4e928b3c92f2a3a37da7aec3e71ebd224664f850f0b56224264fc5ab2a1928764288a2a92d319cca008070912319cc03884a9203e177497c456b8ce64f5a120c0f9008a090437982e927ea15ac40d89f312d251b44f58c77112125a637982e910361c543a389f3008a46e4a5e84c712d2211c96f89430a32187c6e888918ab6327ca7d48478042131c92192f11f7515ae07c856b143a224407c856b27ce4e8450e93d3108e58aca6e484785d252f4379851529221d4c28c8941128e249c4ad837d108e200c38a87170ce61dfa50ec04512d115ae07c8045098e00844b494b1242a15aca2c86290c3e5ad4908456b8042131c091856b2cb925a62ad862e912318a430f8f5d13d63aaa423c8472e76028c9978e14908f383c0ef8eab08fe0e040b682d9085518be315916f2436153c17486f30532550440a95510026088ca6787a308cb0ed41d781d12ec5090607c93f50c5e459c12084650c3e5ad434fd3a11d4d119602291b928e1090602291b901f2131c01094ed0482187c9e0919b2892458a120c0452372206c12094591ae64e942ad866b0cf625a2120d1b90c7e206c3ef876d113622445a7980708ca199ca34884703321e6424a8241073e019c34f8327143e) (q (ReplayFast.packedGroup 6 0x1bcc9e5431b89560c7c37c851127360c6c27d80111ad25dc439f87450ec2421298dc6a100b212ac6628e0d2fee4c6c7f44d6380b2066cb4949398956051442386a1066213f4961829f0eb2011407c893926d2006c05f8d5105a629146b18ea305f6559475281850c52250447691729aa339846a88beb064e54b48ae85431e0a45829b4c0591c1a3ea442d96231fd24b7cab28943227b06147f549398956051442386a1066213f4961829f008a03e402c8515033601ac05c89390952150c2b083971162058419397fb14e522c63508331258638347e2962311620a420a2c145014a13f489e892f26d24e9e93e90eca6d3029403682d124fa0f9c4f18086a2e356b4b00513d828a24bc113913d028a26140c680a500b245c496ec9fb086145c689e8145014a01b41688985031a13f41f3917113c646fa8b8c145044e02944c2818d00b227ea8b3c0a5247d27ee1c089faa27b0514052806d05a200f427e8059036a0f9c7db8fe713c71d644f14145a8a60512811c021274d051627e8059028a3dcc8178e251a7e005c81e87ad2046347c80b927d012a3b6ca2188bd25be4d649e0905e9a3f0b5400b82151a3d1eb681e902f1ee61e5437982e92782405ca09829f25864b723d5c39715c9051602a84fd0f5644f43d684fd00b234fc8b39171238605148768f232653025493e41459a7e470c0a294b724fa057c04a8f3107c63354987d3c11ea5051687d816707c64c3c0a288aea61f005c9ac9330a387005c01080bf1ac6470a8b8c0bf1ce239fc6f9816707c6025493e8e4f25963a8c8b891c6a5970e0400d83e3290e06fc59788a113ee00741cb93db0f1a1e242de51679a7e02fc28a9167261e4b2c8768d6b086252dc93e944f27de19fcb0182f902ce07d40fc9193278250c42b0858122765b043068dd110ee1dfa965c017004e510c45d88bd113e4b7c1089359008e09c49659330a61f005c01390ab2387228421851679ce242dc73f47ad80b23edc7068d3f1f8a0f8c16a90b71d86025493e8f97042a490ca8088ae8f5701543d587ac9d07143498786f908751eae05f84fd1a7e1e5491f9693012a080c0af87ab1e463c046f98c591e611eae02c93c125860ba43799413072e5a4c0af80bf03f21eac8768e4f223634c4043801722ce5de488f47ab85d2006c741958726d21eac45651678a1a4c3c63e8dd128753a0e7388e7f1d3e0b641c08b6708fa3a945c193291d462dbcb3b876d1d411eb627e80591f6e383469f87950de60ba491f96931f8a3e5ca09809502be09ec92182d91d861eb445689931d063fa47f2866122cd44f602a80591f5244c473080bf1a7e44f40b38c5921be49f48e180951e25470e02c8fa91cc202fc89e816718b2437c33f944f002e35440fc915d2782457cbbc94310ac2470c8b04c5984f6490c16c8c58a7ab0f74a254809812e2024afa51c39ba25b028d1c0171a4545ce169857115de19846564d73803605cc16c83811aea0b641c093d49a7f063452d4d238de60ba48de4d1f84f6490c664c3812d511f163e284a898b30e0468988ae8673085400d80bf07c658441c088db11e6497c11b83390561030600d80c09817025407c4b1daa5237ca421c6ed0dee143438b84fb089620842d98705a2e609522b4d22d24ce3b0a224c0931f9a0dc60cd806a85c3029493e42c18de60ba458e41fda5fa40ca0fcc027181506d64978e0c81e3569c11b405986e2604402c40e5a602470c07880c90b6252f40ca9277273a06d40fc81fd01de179c072954505c20b048d19498831733240c58449037110de92188af116a23b448688a7086d13d60d083e302c6050a106d4d30c3e48b449f960080b30dc40ca8277296e015427a80591a4643d202cc37100aa083427a856900b21c140ca8277297a5fdc9d294a121ea1c2cac78d768ad3065413b8d7321e901661b88055032a52dc1be9277108615a495a90f500b203dc1d189508e0b065413b8c5d21e913d61068371032a52dc1be8055297a0b4425593f701f2033c62c92fd2852588c68f885b274a528487a87050e1613d4ac68d3e9a3f0654a5b96931a3e43d2a14c759116a4b7c48689432be20614b0080a30c2a206cbbd4c5986e20654a5b84ab27ee033c02a94292872316462a90f498b3015462c8759297a0b4452293a5294243d4382870b09ea563463d4c59832a5a4c62c90f4a8530dc40ca93f704ee49dc28a93ffa81a02e29fbc371032a5a4ca5b837d01064c040dc420da92a0dc20dcc1b9041a4b94b2f53a7802e22829a7ce0302a6384a8bdc17727fd3a0e921827b05b222b412687aba45a0844521923286e354f43d5892f0f5654a43d582ef06e23a0c27e8f311be63274255901101f21454a1a81e730260bcc5da8f011db6588cbfb88af115a3d5446a89350eca31f48bd8f510d065d2c9e98f1285df0bbcb1c4e838f5612ac80888468f57604ca0687aa9c23008474194848f57549425594350cc213f49618e111466011407c87ab233e24e48768e7108620084a4297f7115e465c476815322620b5c9d349398cc21d6449c934f02a64fdcb2c8e7f2fee47029fbce4f223e1decaa98ffaa69f0a4487d8e7f227a0854010948500320b4ca9d42918eb20a449a749398cc2242448692df1272251c7fd96010c3e4fdc01094851a62447c63e911aa7ef31c47518c7d1d3d4d3e3ac90df1cc2) (ReplayFast.packedGroup 6 0x12acb10866b0cf6145462e8e471cee4e2c1c0874b0d0a2f645e8877f093e552a1dfc9fd148e31745f58d6e8347145405c980f0345036605f80fd028a0df4218816303ba024428a8073004e4d6c0fc936701b23962193c0fd028a067c0ee8091044a015402c8f8f274232d470296232fee22b47de922d148e499c75d4225833e07740a284ab055a033a0cfc0fd028a12ac07c818f044a52dc9ce818f00e20b4498093990346067c19341a38a2a4e943308deb1df24d9c7088f0a833f067c9d280bf02ce07e40c7807126024e649ce851526ce068c38792e32265067e28a939d274a19840c7807105a24c049cc8059033e3e3c70893671f4108960a284ab01f2063ca5b84ab01f205149cc80fd044a0c9e1be8430844b051425580f926024e649ce80fd00b2145420382251d7637ac77c936723863c2a112c4ab01f2051407e822526024e640c7939d0a2a4d9c0d19468844b051425580f9273203f402c96b51f75068e1f18167017e07e40138073080e03648e190ef25c627f49438329151e43ca06cce471ce60b5c06c89fd1ced067e9ce93991c0903f64a08331028a024428a84ab028a15a401e8941019e1a849d2866106620a7c14187590042011407c805906fa19ec3358bbd0172089421b89a32a5a22bc45a88ed114e1b2c36787cd0d0e03f480d8e17208503f601089a325be250cb0088ad126a558c45788d5022e0a0c05f8161064e3354024836f27da068c0cf80fd077e539a21bc4371f225fdc7e54437866200f4350829f095603e41418759008a14548388437195e3e7c9c59800886f0b6421b45dd80ce1c2c541422586fa291c0a99487076a0eccacc9179044a5c422b4c941066205140488569128212ac06780f9028a01641be93a10eb24e946fe8e191c3e198413e8e17268a59622b4c941028a15a41988091acce1454a5b944f0cfe0be429085dd0bc250043e887d323621c64376889501221dfa2b4c4ab128203e40a28569128212ac06786a101f2051402c837d189232145ef8c730de627ac174854f062e054c9d294131ca23aa40ef929d072e1a02639c4ab01f2033c64293a106fa1d640228c731aa2396c7248ce51d09354628a804518e61d6419894331cc6394475482d5148931ce52389fd18e52f7e255894101f2033c02c814518920df419885151f562f7a340c2d907021a025efd3a117bd3396342897e97bf1d646f38de917be37b2624c37d0d4212ac198851519ca312415386f313d60ba418b81532906380414f934f1c0e4a7413e868505b22bca624cce5008a4e843ac8e011892380c1698a45148e384a672d3a11bc115a638280730662016428a837d1f5601cc9d08568993b1bb49b89486990b187c8b8838497bf09f43d64941828a24e60c78071274a1d7638786412b0515a66f08e03216e381a18dc6f32cfa084a0a2c4fd028a0c6c2b48059105e40bc25580f91f6e11243828f228ad30c6c2558145108e011407c84fd00b215a467284491db6009c106967720ba498c83045698636272c18d814500b224e42b494392cd20b940cd4569927212ac0a280f9108e15a43828059063620bc350804509fa145478086f305d25a4c13e819b12823d543ae88a71ff61984389896b8e2e20743bf475d808a250417486f3193a236c4a38385030a58047a88f570c2a20749cf85530e2e1d741f44941993a32147ab8185128223541c292631ea124e62b484ab028a211c18d80f909fa016422487050eb23c04789827d05a629147aa87ad1e6255947ab818509024bfa3d6c2d3003657c41c083e32356241a382d2670342394a2b4c31b0956051442380f909fa01647b984491d86009c933820d2cee48b47f28fe9127e2e0c89e431b863612ac0a28847008a03e427e80590ad23dcc712902f05e654b440490611db6530c9dd942e8ad30c6c2558145108e011407c84fd00b215a449c870505d62024aa7819b12d61eb43c08d5092d72fac9ad952d1ea232747aa8c7d10851e061758c71163a19fca61913b0f023a8a49cccc51f6e0bcc3ca867f1012530c7d4913b1d863fa43c0c7470df31a146884569863612ac0a28847008a03e427e80590ad21be46a88705101219940cd87810f5b12ac42380f9163a1bcc80392671d4a48b449f81848e0b39c46b58beb064e54b48c985431e0a465a37cc05909fa051425580f9108e0c6c2b480bf0d42011437c88090e0a1e065f5832726b654b47a88543193a3c147aa47059c9e2f7c58e46f99ce243b496180171e5515a67068f971f6e588c4048569115912be6628fe90a224cca18dc3310956051442380f909fa016418d8f731c4a0084a9682831346418445a92df121a250c0c290632aca066c3d6903d296e0a4218dc14509fa0c6c3ca84ab108e0cc402280f900b21454257964501721be4b2182f5289e19fc2a185530ac20c9c63894312d82205c22587048df3590c17a8cc51c1a3ea442d944f0cfe3fa42a988432862521c2de88172d8112be02c819b296d0c6e2558145108e011407c84fd00b20c6c7278d311f2e2fac193952d2236150c782911e863712ac0a288470d420cc427e92c3053e1d6402285151272358c20382e500da01c405c815f26360c6c37c86850de60c5c34e8b35169a1dfc424881d0e2e2d44330849f0f023fec59e899912d61ebc49689350a9214cc25746f9817e006c7518cd51aba))) (q (ReplayFast.packedGroup 6 0x6d407e934101f21a8402c92c3039239c47068759003649cc1488e7e839302f427e81a3036a12ac06c80fd268203e435092c32c465fdc00c88af116a4b7c46388ed121a250c21b811724e607248cb843102a60e04bef913100160c9a0e4c1850eb25804b2c861f2382028c0e481de886f12ac9a080f900b23edc7f4927302a622c207ec05909563b0c791801b0eb209f407e8df311fe03e49398f3105230b641c0965902da241c4768d751a2503f602c8ec324e63cc416c8d1f01fa182c78941b581b202f42558847268213f498741a389fa0364780952909fa43b425580bd01b213f47809341108e1d6407c80591f2e068c72784592872446c0c0861f21f6580423d8947121a13a4a3d41a3802e54b49ac911f25be53244a1911b0c3e580206cc4ab01b2211c35080f9004e02f402c84fd086e068c1488bb1125e0bcc13b815f036a17c47518e7f0e9658cc3428381242e246c9928e6112860bf43799473030a504c6b48ea5072e1dd45ec45f18036009ca9697bd022e0a048e088af0702012646388ed00921176070800b0a8620c411e41b59fd25fdc0da42918956036442384fd034610dc3508045004e02f402c845d052217c48cb97651ad639c43a59633264a344449e82fd2262230c932819d0da517c6b3b827d160a3a8c8b0970505d21bcc91f91c128260b641c0839716d10a4602c84ab01b2211c27e81a308ba03e421b8073017a145401e952d2f7a0a041cc80b9232e22d48e0923f121a0a4222ecfb72cee3fa20d1c43709fa12ac06c884701f2009c05e805908ba068c5d894c9125e0bcc13b942f1fca077c74f815f0cc2006c1c08569af7a045c14088af009223b41c141a38956211c07c805929921bb47f291930eb22c148ae970505d2068ca09847b05b20e041cb8b67275a2a7a22ec43709fa12ac06c884701f2009c05e805903565e8430f820d117622f445f922d11f24b7c48d895f127e5214ab985fb030a146434188270e8e1aac39e82fd08ba2ec4188892f1cfe605c730445d9f6e39c4091939f09d255942b08431072e0e045e7858f17a910de27e84ab01b2211c07c80bd00b23e5c21b911b2992447cb3b952d21da24bc727443780b23e5c25580d9108e03e401397a1041a22f487692df125e268c72741a3ae0a32c206cc0bd02ee52b406c419f87f6371a06cc0bd02ee068c06c819f086e1174bfb8b46886f59dc141875900e20b4483a96930cf10d1e27e9208834702f40bb80d9033e01c416881a3007a1a8405e8177004e0164b498d3f086213f487691311f6e4b0c00c94032909068e141875920ea0a0c05e805929925a4c27e8fa921be457400b924316fa22b496f89351286559c2f89600833f02f40bb88ff2d26033c27e868c81fb005c921827b07023164457800b2f65036605e81772d2602f447f8d3f27824f12067c4fd1ce102f60a282ad034603f406c80bd028a033c179819f26065fdcafa8ede864f0b5c11b419f8d4212ac17983270eca1bb4a1795291da25b943308ecf033e3b52067c0fd028a12ac9cc80ce8347068c1568144834712ac4a080f901fa036401080bd028a016406781a3068e005c4d181172a5a22bc80d88c711da4e94140811b0cc2410c1dfc3812fbe0e0e005823c868f3d9cbfb8f768347250425580cf0d4203e407e80d9017a051402c82f3064e1d944fe86ed285e59f46498d250cc2068c00b81170e6a34e40c2906883473d9c7b68f69033f0b5c70840fd817a03f40a28cd90a4212ac0d180f9017a03f40cf8ed300b23dac66c80d900aa0514067952d148e40d20d1c0bd01fa067c76993010289067e06c805901fa02f47b58017007a051428a84ab00e6067c07c80b9022e49f469c80cf206254b44fe9034833f01cc07e80bd01b2008401e81450a2a063ca5b900f033e40c4b0d89fd086240d490b93672039067e05e80fd028a063ca5b900f01b201647b5801719b201549e090330502588c5be88ad25be24d44a195670be20e0c28c40d9817a067c06c892f2a52378a06cc19f028a02f406c9269014e313429040d9828a4e840a280fd017a036425580cf0d42009c0cf80f900aa016462682f30346386c1938e2b26de246c9d2867b0cd6250c9c5818516ba38b2193c6f305e61d949f0967d044b35a49e941a3834638ac0fcc74b0df1068e70c8dfd0eca50bc3768c931a4a1ef4b3e8e2d072e387c3aa97b8833f03f405e8e1d2742051206cd39d031e52b470e40bd81b208940cf8055028a016449782f3064e0ab49d295f5023619ec1cb81f9017a068c01089a32a5a22bc78394491e6d068e35084ab2c4237e46f38ded0e961a141c081a317b22f446fa8709093e0a6205ec14500aa067c11280d9064e07e408d82f300e257d42558515055a02fc49786a101fa27f46498d250bc2128c05e83470042268c5f58117115e2a6478143479bea37ec3aa81a283f3058405f82f3125e499c9ad81f9117a48b448d893f068e06141df91b91d610efe4fe8d251d550c9e06c82f3125e08940cf8055028a016415695f5064e3adc6f097f72c463b2496f8d25128606147654327855a24bc02c9267117a48b496f893f030a46e470a96231f3d03660a293a101b1068e30f83852b5a146206cc32701fa05141be8431033e0774048822500aa01649d2867b072e03640d183bf086e00844d1952d115e512487944378d42) (q (ReplayFast.packedGroup 6 0x2bdc53d8dbc8e6b0a7c02c87351c163a5472f8e4d1d3a38e413e801b0902189c1a7934522e506ee28880292aba4c2ca1c8321029a066ca5181bb01a3197400a853f01a120c62708a78838f53241c881c7170e003c0aa410d950e29d420a8a7280a7014c086883105a20164376876503ce530ca09942f192619acb58942700e224bc17793f11e963bfc6f88eeb176a057c04e8f492c463b6416b88af034a3c4446a93d5028520c616895f4821b014c02c88312d62043244fc9411bcd20c616880590956604c0368607233e026404e8781225e0b5c875478185aa0b6486e410d85a2325c7908c99233e01c40368847013a061c05c82d9021a3bfa3a2d2fd231a0a0487546f9a2a60b548c4405385a2014ca6195f5077f079c02c86ed0eca50bc64986610cf619aca138071125e5ae49f88eeb02be3d2c7a38ec11be23bfc7a48117002e1324b1182810c3622bc47388c711da069476c8bb1077e0272029c0590956014c3a2803d0df20b443768781058e3c8464785030ec64964038806d09f63f2469088890cf619ac63e80ad0fe620c23c0c6ed05a201c403694130f02140c3b19259015a13ecac68fc91a42222433587f32b0a4fc4418c7a32ce220c23c0ceff01720b6469f809c8df30084168805909561be40368607013243ac8c68fb5225e0a0400c926f042a0b5c457889f013a02fc939902c8df30b4402c84ab00e201b4303815f012a026410d80170f020b64169809d22a6455c844956526b2045c37c915a8f03005c02c90dd2222021c83c82d526b2045c04e88b32aca4c4c29e91188e8b014c168805909561d143c082d100b212ac376893f0a061d8c92c967b09f656347e48d211112379c621952b2ce2250616c8dec927f0b44038815f00da3d1c64b8ec11be2326477f80a505b20b4c775809d1e225c14ab28ed91e9e189c24092631e920e140d288d28e8b0b443a293150e691d16168806d0c0e59a404c8e5f05a63932303d4870dda144418f8ad502a65ce49cd8a192bfe00446b4878d0f1216f4bb886070e89086e7ca82d31f4d014e168805900a600f410d876705a201c403680b91952503c423421b85a200f4098c0710a224ddc33f944f0dda504c91c84fb2d8214dc3b0955b104a1b6c9fe825704aa16f410d813107460a8a458cb8504a922261d5929d24e920c62dc819a8df322cc989853c80a70b4402c84ab0df24c343b38f4b1be2014c3ca46f985a2016437c876705a237c4423807100da4fbc33f86ed00b6608cb6046f985a24c5437c47678cfe496237cc2d10df220c4b348c6d026219fca2786ed282649cca4396c10aa61e743b348479e423c4416a809c90630b4439a809d05aa59a472f47819e4259ec6f54735acd239ba37cd6f7188d1bae37682f724711b3e3788ebc8d571d6c905469f9ce21d64750468d819603ca04dc09b0f22026c288948729461e4c52e85bc8d0f1bb43b0873a819b033412a458da7de1634a274681a83620ec30446798ec21a7a305d579115a4d622f8d3ab09525d0c95c4519802e22f4262d2df26b10436171810c895f1bc4a9344598dde5d0a21bc775051905163aa814487f31bcc17395fe879b1984bf743278dda1d9418882df2dd659546498d250f7a35a4111832687070fa437d42958c7e0a52193c31128964fc4a2e40b1816204d4a2d4305817e059c07142eb85be0fe4338429184e20d0cb17806284031bb4375419f8b76067a05ec75b1a2d016605e84c3272a01620fcc1830b62179c3838070817b01640e480bc839f534c30f8d268393060c2d8855b0d31051630e851881bf230417f81ce81b308744bd935f029e0fdc034c015005a0cb2029d273296e49f417c86a1043a4c8c9af8319029e054400a873100a6014439992ab262e0f34a49405980b2272c06c4059895603640e4814501be01a407c829109fa016423581f9163a3b0ca61952d1ea907e606c80df05d601c40e48145176212ac03480f90522015427e8059004e530ca0781f904021e047304201a98619fc175807102be49a4a96801725e2045c6e688af2276231c1b3971483f33ea40fc8fe881bf072402a814509fa036428a84ab27fa080407c83270cfe513c17c927d27de52dc65680b90b020c1406f8c711ce239fc7308e9f286244ec23d82d50c3e5b044448b7881bf016406c84fd0392051402a82910a2a4ff410084ab01f20c9c93e80b90d420e0ca5b815f289e150c17c867f004254b400b92f1022e22bc96f88c71286038406f818506f602ecaac82572eea097c15183a32862506cb6085bb1022521c9064383a89e154c2b082f90cfe4ff47068fb7198a3ea442d943122763fa425796c10ec216ec4124327a81e4c9a148c1c9028a03642558847040305dca5b41c989fa036425584c5108e0b8426284c709864c247504069815605dc03440d989560364262884728a612ac06c84c5108e131c27e81c9014a130c1488087232a080491f8f53160a457a148c0d9098a131c27e83e703934f0475041b5803a22820d1c09500d903f63398e7481b303f449780fd036a068c27e80d9017a54a402c84ab1d8637ccb1197f7050222bc7aa82f3118e23b4a17866100362ec4a1380711e6203e40af838107063fe207ec0bd01b213f40d181b501fa01640e480932872060414892dd1f6d0a46b3482d10126278c0da41c9895602f406c84fd0346) (ReplayFast.packedGroup 6 0x37ca5d462fa2b641fc84445a3840a2bba2b6d127175222c229fc2ff05a612b224bc6b30d522eca21ec61b1a850fde2de865d0a7e00521e5c7bb010d0f163759409289d0e36ac28c7c82fb0a7495540f58f1a0e342de80c902fa03d21dfc8c711da35ca1c8c27d02e601fc23e92e726b9033633f879505c60874066935e860f09f401394bb05fe22ec45e88ed123615c425686b92f7d03361fb80cc81971abcab940538e7e49d419240338066014c02c86ed01961d9449782f31f921c4c3de866103ce530ca2996b900e219ac1df8f4b1be23bac77f815f02f64fc400c962305023b647a488af034a235447693b30281032e376803300a612ac06585030ec613ec18380ad141e18ecb4e85fd1a4222249ba430781960e44b5881e9010e05446fb801900421bb428184ab2b0a1d8cac6830707963b1c17d82e91dba3cd44508f168723032cb5880cb02a207a414f86ed0a0612acac287632b1a0c1c17d82e90796066c1e283911d763be46f584311da6408c78543c59e0237cc7618f311e26408c76d439183d21bb428184ab02a256143b1958d072213246f28de704fa0f121c8c1e902a20e4413e843d1d6a3b9c7718de520460a4a21ecc3710610f2e4d096ba878b37846f68de9003605bc1c0847b042a08dc47889290856109440183e30e2226846f143919d6e379c7708efb00420a0c97888b5121a01fc8948f08860f140c37687632b1a49640388fc91a4231f44d088892ce2066a0f4c2f90ecd054605490a281e3556c9708824819701647a58f210196604c77f827d01e2061c67c96931be250d478880192c46198491d40f180b2032cc098eff1e9650346f880b9286a588c91f8661115e372478840cb80b23c847a38f4b0dda3b040658df1002e0a0c9ac88af116a231c476890d01e202e469f809d1ae601fc77f8f4f05f219fc1e240f1a4fa3f3477f8d730139032e02c8ec11e8e3d2c0658d3f11fe029404e8ed924fa48fc05f8eff1e22006c13e8381042a03c4b0840cb80b23d2c7a38ec11932325c37684ab1dd605bc06584c3094a4fbc25187c90cc219ac77f941b04fa05440f495651066204404e8d1d08f60e0470b85f311e20f74494842483d33bac7a38f490c363b040b78f4f0c9e1d5c5568b8d00ce287a0a8ceeb1e8e3d2430d87610e163d3c3278aef09022de407bc3cf26f1032e7608f471dd605bc64c8c97139613a49cf97ef1dfe1f242b085531e920fa430d80cb01ee3f344fd809c81ef3bfc76086e10eae3d3cab28811013a0e5c7e483810c5d032e3b0870b1701023e91d962280ff1d5c99f403380a6023ca9496b1006501f692384308067467c0a994871466604c376851100b212ac04e940d053e06fca1a866b02a21d844b7958d1a3a1fe441b94f103d21c3c07b803302f601f4b2d40338e1e467c0a984ab0a221bb468e94f1290e1fe43358059013a28cc93c85bd2a321e840658975002a00cc94e873f00fe272420789c681ef10f498f84950e6a03dc1cd856c83d320dc3fc8761233e01c4ad48ae702f621e443d88750b7a2ba42ac853b08122b94be583cb0b45054604e86ed0a2212640868ae90e161c3c4448b2d092e0542086c10d013906fe3a286bf1d310546a4386ed0a2256342fe8d1d18fa4dd2086d2152eba4262047c08f012e0bcc183408f80a6023c04c84e12461023ea438059095607a40a9809d072206ec0478151021a02549a081bf165e1efc04391571fbe4b2c82b47bf80d60a7c04e86bf0d6e12a4252859311cd1ade33d870f072e1cd2086c08f290e054c0dd8059013a0434043918d1d32455c7ef90c104f6006401082150702045cb3f410d89560544a43815303760a7c02c809d0dda1afc08684a9094a1c443df84c3072e164c5a48683113a008447380670d6e24fca039622927f44440b98f948d6f2a0c53f86b71509239e4e989cf0d6e275244ec09d1c163a54726838102e627140338a72821b12ac0a885110dda563402c809d02a6521c33d870f1a3a0e5ca78873500d601f493c810c80fb01f44a5473582be019c44e95188d7f1d14737827d1c9917f625487110f7e5aca0a8c5110dda5634a43807100da1c4c04a819b12960e9c97b929d00fe1cfa047d48702a606ec14f8059013a1bb425587470ec217f4386870b0952129465685930ac20e5c2118151012a01ac047815f25321afc4e892c30e8a201c74e4423853e021c8c691f11d323f7c8ff827b02e6201ca8c415189320a7c02c809d0e6a1d1421181510335108e24c8059013a239cb1188b5121a24fc1c08b1514e6108c58d493f9f6a3e0c90a834e91cf444483c8f95223205cc3138aaa82a3057c03381510d7e22764e28415138d1cd67378e0b1c9a3a741c0827d08fa2c522fed41300e201b41cb92cd012a066c2dd8151104a2d921c8c2f92cd204c20f4c6ed0a22016425582fb2aca301493986072cd204c42ca81e92b1a1c4c7e486611a3a2224aad839118fa352497b9281197a0b1c66f801d04fa2dc22cac059010e463474c91571fbe430482b827b0036008410a8117017e227411c41e9813e1d1c17d9669095604c414f860724e6296c6029565290e016439a80210e8a132457585fd0e12111c2548cad15d2164c2ca8aef15ee28ec43781e9218917f6a1d8af90cc2127c57685fd15de170488891531fb62dc482945fd8dda193c2cb8c7d0bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34e48f7438d87ba512c8a9421b81ae0164002892f2311035e06b8005058e00cc01380590956086cc09838d0eca0fd424b856520ae47dc8cf82f328a606bc04e86c106160f741f1944b22ad1596a9e94530ac915a600c921a8acb009c02c84d90aca01642b48e3926f60a4a2b4c765004e0164a6981ab117a4b7c48d96232ae6388c341919f05e6059418593d3252d159683c9015233e0bcc0d08165013a0c2c1ee83e32896437226cc0591d2e415488990bf0032132497d4497a86a1bb4286958d1a3a20ecba483e887eb514c0398bb4871b035c10d9813286a0014163803300b2359c8c68e6f037e43ac00c84c92b0e2df463e88ad033a462c9168351035e4264816894b276d086ea0680d7800a0b1c019802700b2035c8c68db51fbe24bc17994531d3250bc860811718fa4d248fb40d7800a0b1c019821b125e514ca61802700b2035c1fa82f300e250bc649819b0cd60e3440b84c30992128c636941a871b01641c68f831a0e0a4c4cf8c7d217d0e36013805909560e3400d8a591c46338408b8c7d1a7241521c6c07319820e3424b43f58aca3e5206bd4c30eca009c02c94c905e62ec413b942f192602740af866110060fd406b84c30992128c74b85430c36534c4ac85ce87eb016471c8f8320f2005cb118281070222bc476823d042208549f0908881af009c02c83f5092e0e0426c8e970c364d240d594d3117622f445f89571236257c2e795730bf6035c341882701825e3439e44d9803615a224bce0b1fba006426c43f59c9a3e548919112843700141638033004e01646b38fb5043602741fa8e6f0992005c24b90990c5e05dc816899f1a46462c897850d18fa228403f82f921d518be02c8e6f002e52dc038969321d606fc168912f2806588a24bc0171896045c8168d392992462a1fac059004e086c04e83f5213223fc052902d24fa48fc8758421a90244ba1fac059004e086c04e817314b240b4a64918b0c3606aca6988bb117e255c46388ed2626272cbf7939f03de43ac330854300360e042e780e30842204a1d6c1af06150c1e013805929a6499c82a421b9a7e49cc84c8a59205901fe37694130e261c5c3b096b2800b0cc40198073060e5a4c91f821b00b201fc8f88307033e444413e86ed05d2504c91f8dad1b5600cc01383311fb60eb404e839705b20e04572829f00b6029493184a5217a47bc33094d3249e00121d6c07300b234fc93983ad217a414c24988bf24cd0c1e02c807f23e200cc0139153060e467cc09809d22221e0413e90ab04ce3a5423d8cf921790c1e013805922a652ec45e92df1176235403983311fb60eb404e86f9060e0fd4888430780360c1a1fad3ef1396130c9968e94875b3f6c6d68dab1a7e49cc28c90bd20a6498c1c291ee833f1bb433f944f0dea4d7c17187130e2e1fd43b0940880ff01fc019802700e60cc437680590d5202740cf8087075a455c1749693247e0fd482b8d3504363f7a1fac15f299205dc8fb843d21810eb602c80270d52027485586b91d31067e02c8033004e01fc354807306621bb49f7867f289e604c4e594b724fa130cb6085611fbe02e4a078dd102ee455c8fb83ad20ad01fe0198073066201fcb49923f033e086ea068cda833f1bb403f82e9282648fcb4984970066009c039833100b2067c14f81bf0a3202e404e839702ee07d4101821b05b22b945588ae9070211f47058f711fc613240d78b831fb9086e7268f95234640520cfc07f2d26057c91f8a3f092e00cc013805909565fbc9cf80a50aa6086c13e83f5013a066ca64819f11760efc7c1843d1fb9067ea64802700b2067c1f48d0729a636c21fad7ef0cd648fc052939f09d25a4c51f82e90dda559493983f5283626ac40b83f3063a0c6438a82cd0d3604a4399801100c60d9413292a287eb330469a8ce084375a4c0af8a3f004e01646968f9520f231f42b2911324e6186c6a1809c80ff125c01980270662016410d919f281a53bc2b19435013a06fc2618d850f020fd431788c1117a243496f807f24c23a7472f8e2317060bfc0a38e968c5f01cc02c92332886282c6a68e5f204231f497a915487eb1e049408d2d21ba405463e82ff028e444a10dc497006601cc1988059043606fc1fa8519013a0b6431790ab060e006c705462f80b23e9c72f83bf115e588a28ccd3f01723f321fac02700b243747268f950a3252ea10dc02700b25fbc330821b0d6609f4317809d07ea22ec47688f9077e00147d382ff042a464413343f5804e0164a2183f511fe532484494d322a918be13e802700b2559469f927307ea2304486862f0a7e0c1c3ab801b1fc50fd603980592466510c5058d4d07e91ace9408d2d21ba3e5493194bb05fe444c45f903f2626405447f927320f21acc04e421b804e01641688781043601b4038809d014a06042b282d31a9a35241fad26307e9159683c8a592029125e019807306624fbca27927d3026164c24b851f939602e224bc6ed05f248e43b08747282619fcb6094b727de130ca27802700b232a40bb809d0a3e15346e8955b0e661cb41fa82ff05aa12b424b8b6087eb01647d39021133e455207ad55f0f3e0fd42db856501e91ae616c94bb05fe085445d88bf11f24c4c15883e320ae532447f91f721821ace0d5861b2c151abe4768e168d53467c69f92731fbe430452c90568c7712043138bf281bf) (q (ReplayFast.packedGroup 6 0x1d6417f847b2cd65c0c0d5901327be4422015c005125e003407c802b1e3e3d04796875904fa596448388c711da13a49cf97ef29de150c33081071d7d00ae002892f089a003407c86ed0056460c8d6914d05fe11ec22491dd13fa478c9eb81ab209a59ac2d881830eb624748f5444988f61894b46904d27be478c0d595212c1502f61cf849480570034002892f089a13a49cf97ef29de4e842a185610cd61fcc33080f900aa1bb426e819b00e21c2c22480bd0d0e23ac4779229121200ac27a84fd2091137637693df017a006c34388eb11e223bc91688cb121200ac1c0816d01c613f400394d309b91a1e00d85711b0e09f421844dda992476a226c44d21d243dc16a90da889b113489c82d30861113616b82d92259083e17f81ab2cd502f67d98fa51fa61d6413e82ff041d00ae89c8431165609f43c3400d800a1bb449788ff273a33e469f80a5247e01b416884dd001a1d7c6b88f1d003a00ac138880b089a02f48748efd21ee443c86d847d04cd02f634391d1017a45fa343c833017a02748238fcf2902451a05ec687017a3cb476b94811e1d02f641d9139017a454241dc53f0eb6028ca4090508d0f3afc7ec8fa50eb614fa226c135089a192cac886871d0d0f561c891d8801b0f5426e8135014a48fc69f8cf9273a23fc49780051f62516c138801d1076441404e904723a23f3c00691469077488427e8f3d22fe47748a4878d0a7d20ce218902b1f66003489643d589ba04d4052923f125e192c343813509d21cb47d8945b005a00ac14e857d07a90fde1fb85bd0a7630e2418c4fd23b9204e27e8f3c8fe713f48a447bf89fa45fa3cfc2fd07ba19c23c6c7591a791df62848ca7097a1d84325848b13de1df21fec76505be512c1fe93568f0f0b4cb25474589a64fec9d884bd247904ce09990488e5b13a44b8442785fe0f8c21346878c7a14343768761190220dc343826d18020c92213c2d502d6109c09989248dc30f8c57346d58dda1434a9984fa8d830e5c3e3867b25e519f60439033290244d210dcfb70436006c9d34421a1d63ed4210902c8c87006c1c08e172fa6038a2cac6612fc1136617390b8898b097c14e440382d64b4a1c4c2f707110c1e29d85bc827300a409c42a98b62521a10dd02f274e228489840d78b765eaa002c6ed00b2035c1988765058e24bca9482f3285e324c3de82a9275e57dcb4f866d000a046c9f894bd1a4a3e8c04e821b1be23d247758ec11e9e3b6408b847f1e5d0aa606b82f306620b1ca94892f0eca016425586ed098a001419393992dca52f41548fa3013a086c77f8df11e223b048118ed884370164013821b060e22ec45e88d525be5b7c3218402898b2e5c06b4253a3de454c7ed825320a5100e7ee8f712e963e9a183c2931c72422485f8f8304a70f8c05f8b10843749943598059060e42fa0ebc6212df107560d088df24cd035e02c86ed01ae52dcafb82f902be0014b328c11031e0aa4692809d00a20754670902d20aa0a4c82d81d70c42350c76c41d581ae52dcafb8005031e0be46088d250932016408694bd0dda0aa4b3281d50a41014693e8253188e014497b41d5813a1f5c1da83a3075e1e1c3c887d31a0e36c40ea839326da06945678ac308222b620ebd4870cfa327206bc0d7043504e697b813883131d7c37684fb07ee1fcc3fc87110daa1cea07fc6f70cee509206bc05909b206242d894c9290e060c06b86c1254e247417d80ff1dd602e40868499013a1b8476040d78b62521c0c194c91dfe3c8447f8a1b00e2055c775927301ae02741c0847b02da06e454b891d2b7106e61cb87c7103e17a20c4c4d900b206240508d67148e3c820c4c4d900b206246958d2d148e3bfa0c4c72d0dda13649d082a900b206240dc837d03ae36bc6d88a4683af016426c93a10e5a06240dc94870b5e0274201874504f613140ca81d71b060a7c2ca8ce1148d16563c683e314ea058c6838a46898b01649d084d90e5a06e42628ce119be291a262c0592742136439681b9013a1d14010879f003222847c18cbd19825d2c0d988d7098a16523cfcd490f1b3534523474598da31a452341b99be23b6478880b90042006454a92770e8a02720c4c72d0dda13649d08059260237c476c8f110042006413d82d30372062417d97a71d82198445241b99db202740dc874591423b02396c6ed09b24e84154805905d23494a5e87671e921cb43a24767aa0a054a3a2cdf11dd63b647a78ec1022e1204797472d85d24e5a02ed39d00524bdc02e46e182da26d2360c18300de4a9c05c44d980e613649d08183254e45d226cc6ed05520164b5a93a1037e0a7c039893903a602e44db86b309b247da35fc2fb2cf91ae600c80d48d6706ac6ef46a99a26241a317d6730bf1159624c89c8892f330465e87a281ab09eca5d928f01aa22f2224c6f723690fd617493ea81ab0354021438d8902189c0f741bb80665c8ca438449180a06ea10dd3c10009035e76080338126355a002c0d700b20fd47ed91f104363a542648005231200cc039919f05e6404413b809d285e324c85e8bb502be1ef46e89053060e47bc0d088bb11aa050cba5838c87eb016406b821b1d2a005c8f884c9000a46243b286ed00660fd488882812c462df4456948d0a1a47bc0d7960520a6324485e43f585e6324ca1787bd002e1d946d586ed2d3e19b485e93f1022e) (ReplayFast.packedGroup 6 0x5bcc01a94b30a120254519861111b20e840684081a96616e42dd81532de61424376924b0ebe1a3c33b83232a861c4429583ff029a071ca59814d0ec2054c376870f10320202029c3d52966015400686ed09ea1d1402986f70b660b1416082e91d0601b41e182232d2608140fa976328261e8a160c3d50e8a014c28480550dda0b021e1c0b9033601ba18ec1c3107a1832162c3d50e8a014c2848055001a1bb467482e90583363c01942018daa1a52078c5090dda5634a5985b30dee080441b873b0a621a4419287a308c220646cf8892807f23cc464803e80a752cc27a879d0e8a0f54284800d00a61d84078952306e201542678ca709460b043ff941a8583123c14f8055099e128c252856128361c2c1cb87f900da01c4101820509ba0b04162861d0c46077c6be9192858b0c7459342c1814635f409141fda966133c09cc509097a260432e82c080a700341ea848f053e52cc27a87450a121bb4a91941f06e2014c174923f2d265bd421d8203040a556c95780110b7a14ec26081fd0e82226417e87d902724bf414083c2827352cc37682e90876142400896f52ab616f429d84c103fa1d04162898109861a0ca0f92af10920844153866100321c6c09c86cd12da25cc47688b7047608f4ac384df0eb20b64590845b16ad137e21883811d7504e6a5986ed05d210ec108848f09fa04e4300824c87873c9c81991951f7640fc8cd41fd8e6e48743384053801a0f5427a87452a460dc40ee86ed00aa52cc3ce8509283e19ec1cb848f053e1f9c01b803900a612dc25185370b7a1fe43ff874105fa0c94960839d08c2556c3be87150fca0b440fe84df02be019c39a9519136e27241e189d483fb4bf414081fd171601f479381472269137e26f84cb0f1a2cda26fc7fb09be202c3ad862c90173d847fa921120da40fc90547fb94ea2a1c53b8a8510c646921b8c0b906e11f9e28483f70ff2133c39d85311302196c160c10b01a109ae347860504d6004416080528e8b48bc39fc4f52a461cfca0f870b00da01c404a819a8e7f52cc27a803502a60fdc28487f90dda14c432e80d102161b96267896287ef14241fb46058a121a3c29584c10ff2181234ac713255e5bd227ac00d07aa13d434a86ab8d561b66036807102ee02e2355c70b283d1a5628480550dda5bcc4d0941e8d0f05ec0384601a37e0b648ca44f580aa092a26fd195086205cc7dd44dd89fa4b0a0aac78d0d564652040c5092b1a16ec41296cf12de1a4432f89330e7e004c0aa808100d50536033814d130d0f56a5980550a121bb43b2958d05e65bd4aad87130f7a209436a83d5089316f429b94cc87ab1bb4ac6805513410f36261804a864327744ef840913c106ee6a28cdf19c206ea18ecb4310a22d1218ac409081e2714a2b89d68497133c28486ed2b1a268425241cd9aaa0d3a0ddc3e91aa50626376875f2b1a13ecafc95a10cf1052e27e8e4e8273123c7a9413385ce26ac251412d87d212a202ec6ed0eca56349ab82df28965bac4d0921c8067133c3e4400d800a003402e8033287259a44f582d105f6027409687e7220904b6aae82fd28ca06740af87e7208e1b948a3405d801a24bc0028055026600cc02e94392cd255744f58093025a06ec0c382fb05fa021c12580f921d2404c86d90f70eb25c0a099c00d000a24bc02a812d012601740dd927f2cd250e4a32955d02960c8417d82d10a2254444f58033062a0c7409987e7079904b6aae8321125e01740dd80930a2254444f5803300521bb43af958d025a04e40e68188879b24bc6d091ad209a4534096847b07c60a741e78a048267557417e875904fa0d2448284fd0fce452409991a8863b24bc18e87e707ce460a18ec6a1125e13a49f143158fce03e2045c601011503de26f8744801b4e84006402b83420c540338ac6801b00ac0068a0901ed0c460b281a10c360c4218cc8e311c2235491692c68623264c470972481ef1bb49d4850906220c7418c919f0dda4ea4284802f09a6260425e8ca70af603dc068431d8a12134c65387c886331bb49d48509005e134c4c084bd29de15ec0cd969301a10c468dd84d3194e252a125c02f1b1500ae1f3802a835b019c534412982da2a5a015c00d000a00ac0948d951b2e03dc015812905d224bc04e8005220a45f416c91d51b2a5fbc9d084e90e5a50348e8844907aa3f3a094c00502524e844094129801a00ac00283cd035a541402a831101ef55948cf82e90dda4e7cbf7872d13560fa418e831909b2205c1f9812900221c5459d80f704950f369d09220835b0014006802b035a0f3417480f909ba46b416c847b09fa47744fe96651a4a30cc0e984991585137600283cd2d260ba407c80550dda4e7cbf793a109d21cb4a06819b27be112424c92150db2481c5bc82d906fd11263b095a910220fa41d183b3053a262a1e6d3a10f7d0c4627e8d9a835b0154015876506220b7ca2581ad28e635a4935873d287e1fec39683e880570034002892f0056441479d917d228e4754859827d05a60bfc1e6907f068a476423d956501390f36169827d120e2414476922d14d60f342b8402b925e0014015844906fa204a224c44906fa20c2224c44906fa4882224d56506fa1e343df87f305a609f410a87870a7e5fbc48380010d29041e00093e88057003407c892f000a1bb4226802b010e43a477e90f721b6))) (q (ReplayFast.packedGroup 6 0x3d048c182d926ce33dc8a64083800a034402989fd0202006400680ff053e16c40c180830502132c06a8759274a1b6434c870b093e2cda06ac4cb23023c7cb02958701f24b7c3228943028a048a041c0191e82460c00f93670106453406a8fd482030034002805301a203fc02a87670202052c0e39301148e03e46bf93d71a8d071e02982a901a201540028cdd148d052e02980d100aa00146af8a468203014c06889fd00aa00146ce8a4681ff27f402a93992a523e8c1798c93064e03e40e994bd01fe3a347108def035e040207fc019058a0a0407f814b099658120a5cebf17d63b5a07fcfd32096312c79f40d1aa3e014a040d4b30a1227f4376876505e6324cac68d2528d61a448784053800a014c91080812aca0bec02a94b301a203fc11240d18102015400680d101e3146417d831f019d0346029800d02960204602952900a6021cab2919f001a132c27e90ed25863e5c890907b0c520804ae24081800a014c910805501a253240e080f10102071a078d4b301a216cc02a81c10dee1424029800d0e8a0b047278c551c9203c417481cc81e3379c72394c91c3203c472284271cad0b063a28053010e52cc06885b300aa070437b8509001a13f469890ed25863c043ac801f039a0b4417484ad05fe437a0e6c3e900fd03460688053001a052a068c48f01a10206a59803501021812068c50900a6015400686ed010e132c0e6807f00e2057c27e90fb1a62446c4d0901701a23c0400f92f513262c3c0d788bb115a000c46a804702864b0c1f1805d21bd034688d90fb00aa54a40a980d121da437c9eb907a839b014c04384cb00aa003416882e905e613f487d90ed2586446c86f875902aa41ec068887d1e01055623d861f039903469a080d080a7003400283c32e1e0f0c02a805305f60b0407f9565001a00141ea8d3f0a3203e430383fd09fa47840aa93d922fe452431483f687fb015426184cb1b421f221fbc48105a607321eac05500a60bec18f82c08787014c1608055064503fe376850d09f616cc3af958d01fd0c8e17d800d063e48bc28c431f8dda143427d85b30eca50bcac68fbe85830034002831f05825c3a18fc0532aca0bec00282c109fa476c8f0831f27d6477218fd19f1fa200642658281028a250c96f8bb92b0e045c79e8c0501f10c1e08b801f26910b168f1904d17d63f52160c05300aa00340678519050b133cb79803524e61bb4a59919f02720c7c09942258a121bb43af868f21e1080608b95be819f52cc284956505f61bb43b290d119260ff4ac690f110421a44b6787a30a6e0fdc25b84a280a7014c0068005019e5c3a080ce211cf6397416b928716d5033e067805300aa001437681010a1a1bdc27d85b3038213f46cd917f1e7a0fa4252822500fd0706376850d09f61bdc3b282f32b1a0802080c0cf00a600340028101038213f48bf8f3d27d6244c112c2e909865a8c8a441c1803213f49ec917f23b63cf48ee84cb2d462df4b029149035e03e4b498177209104060028053019e13f48ed8f3d02022e5c8ee41018032132c1408b7d2c0a06bc07c8c91209103b61129392819f521c0a980cf299214742d986f7000a014c02a9529089a003437680ed1d1639b46328e7b1cba38841f1816b02021d7c33b8711050a2064749862308fa1d6c5f28be3259e2a8a080ce6d053e3a3c13e826a81db4f04076948702a6033ca64851d000a014c02a9529089a003414f82c104f6070408082c52092366c8a491dd18fa1d64a1a87ad1fa1070613d809514660704035806d27b6271c17e86b7003a0c541a284a51212130c96f8258858b532402a800508f618941918da1209a453463e83e3195a2c7a160d17f225a40ac1f1816b058103b606794c900aa54a4029800d000a35fc2188c7d0f9209ec9e084a9207210c48d4829f235a50d465687591f82164c0b480ed01f202540e089d325322742076c1dd0c4a066c55540cf80a60034002970f02a654a4a438053001a0014067851d06fe4f0414f80ed27b241248bf914923b60f8c9eb8c0b138d03b6a4393c106fe054c28e9529089a1444162827b0a3a113414f830701f20254519806b00da271c35b83150952272429b80ed0b7a556c39a43078c4a11ec183832389961d640e64307a09a45349eb91e2858b44b4815816b07c64f04160c29f23060a04135ca75138e019c57340cf800a014c02a952902a6113428886ed268204043df827b019e11ec27e8d9b23b6268430f84a5098607343ac93c123b9033e002837e80a709aca5980cf0b66014c1ea850900aa003416082e9247e5a4c03f80b9040a07d4bb18fbe858353240e3850900aa1bb46c78c7d00fe0b4427e93d91cfe38946f9869f1ce2398410a82ff07c61e1c98882b081e31d84078426ba45e033a122c9d315ea2c840338a830826103420c8b1916522d541e38244838f52cc28486ed24961d7c13540cf8e7e014c1ea800d038e548c1b894b300aa1e7428484cf194e128ca0d87ff2ab6548c2b0839705820ba491f96930406033c6be8cb8858352cc02a879d0a12133c65384a328361ffcaad8537094a548c162829f0dda04e401b877d2de2033c65c82d905821e3413e8bbd060e1c2c2d18070860f1c545aa8b2108321772162c5090d1e136c29584b90ff20c1a160cdf71d4e38a467b8e64838f1cfc1ea8055029b0034355824a81a3) (q (ReplayFast.packedGroup 6 0x1401b80532aca47648cf8fcf220a003474482812a5230148be90b305a605bc08b907f121614f202ec053000a00dc882800d1d12475414091d10dda027402e82e902a60204067917d053e33a416c8fcf07020352067c76501d90206002803700a63cec174800d16263f3c0b986d9006e014c0028b131f9e1bb49ef91d3001a3a2400f866502ee1514859405d80a60274002803723aa4744882800d1d12451c02e8f3b003e020482394811f9e033c8be953d2d45033e01b8053000a451c823800d1d123cec00f809d220a0b5ca408fcf07c636541798c930382404494391d303a61acc560408180a6003400280371d12007c04e910505ae0a0400c808122fa5a8ca5d853f117623b4bf3408180a6001401b86ed27be474c04e910505ae0034744801905e650bc64986870cc21ef47e78571072e05cc1c088eb151648b40bb835121650176029809d000a00dc882914705ae003474491d50502521ca94829f00ba411c28e816b028901760068053000a00dca94829f22fa521c288809d220a0b5c10a8e8923aa0a0400c85b72682474c859817108f6186c02e80cf1f9d017637686872cb605ec53b8a7d0932223c44588811a3a564a01bc6ed0a1252cc01b89fd00ba02043af868f044a14ac93a89f303120ba41d38b76810300dc1be808081a3020c1ce845f252a1152041c45308a20f1c94a408180a6003401b805d037e0a7c37696a713fa52cc04e80811c463a5c73780d11be24d9c0d78e5f0a3a30d455a82ff15fe4b0423681db18710206029809d006e017437696a713fa00340689367010243ac77f90dd222640543c08cf6810300dc376850900ba034400694b32d4e4d9c6c780f100a602742d685af0106020426183e50376059c65e4083806e1bb4284805d01a20034a5996a726ce363c078851d00a6027407280b9010601b2072c053006e017437685091b1e03c400681bf053e52cc2d685af13fa063c53a80e5037503c64d990f481a3014c04e800d006e01740df829f296616b42d786ed2d4e5bcc3b39301009e43d41f4851d0cf212a408684990bae159c1cb92888103020406881671d825a8c7d340e587c63c447d3899d22a9034681690212d463b62041c09d037e0a7c05c8101135a271c40d83150e6a370c4e440819f6a059c816405d86620b1c0404037891e014c006803718d2020c0788053001a00dc0418df11d2a3934a5986ed013a017414f81bf1cde0b640728e2302d603447058381077e241c06a82e91cbe0ce43c340d5a8261eaa068c09d19d20ba428e8c3501a90176029809d001a00dc0418df118da393463494b30a120bcca1781c100ba514c4a58e971cbe14740e986b3186a0b5c5604083801a014c01b8c6901a203fa01bc037001a020c28c8037006a4bdc068c323050900de0298083006e43ac8888d2d2502027400681bf053e52cc28480d1202a05ac0a582e902a633a477f8f95017e2c3c88986f70b6607320a5d015013a437428e8781028b0f8c13540d5938e019c53a40d18106003406880d502730ba436c40d580a600dc0688eff003e020c8759281013a00340df90dd0f020bfc2568747049500de07f80e500a602740068083037e0a7ca5985090dda548c1b8803705d228fc21d923f2d26504c03f80110446080c0ff839701aa130c65384a31302040c2bd817f07b61ffcad7867081ab133c0a24037aa4603fc072801900a602740068083037e0a7ca5985090dda363c28e80370dee16cc06a84c30f924bdc66f8d49036a32f206ac6ed1b1e0064029809d01aa0734168814b2b0e22bc476813922a644bc1df8fa68273006410a96a3046e0e047da4037a966039428e800d01fe020ca91837100a602740df829f0a121e74a0f86610cf60e5c0a684c3097a128c09c8537006e16f43cd87f92ab61df40e3807100da4b346be8b6505ae44ba0e3c67b00a6027400681bf053e1bb4168814b0e161adc2118253048a1d0436190e7064a2a141ce87e4829b006404e81c703fa561c45788d511da053411e824d07021e047da41fd813a3b6478888470dc1071e00c82d10296561c12688af11aa05320a5ced91e22052c1f18067138d0536005821522a64084201915482973d1c76c8d7b1e2105165758b2508362c5a080c0b9021a159207fc0e52a4648bc01a815303f90396029800d010606fc14f80d1001a1b6417482d100a602740a6837306ea0e941d382c714164bdc64b8d49064a00741338aff08122bf206ac2c7192e5a8c6a440d1a96616e42dd80352de64bdc26783e4819f0e0408b81f32fb208da041c331058e020c19180ce81070cc4163850905e6324caad94b30382112419882c705e650bc28486ed0eca56344a594b280a74f04068800500a627f40419109001a392c04384cb1a52015407f90e925fa035477e801f041a03e40729013035e2df400b90f51f2503960c785b101ca19147c9910f002e187459195c481ab0014068808300a634a406a40ffa73254a47d182f301f23bf480994bd26b63e4a041c05306fa03440298055001a001407f80831cf631947478e6d04fa1d640808def26ce39743c393a521ea241c33086af1c11040600680d1000a319402980d580aa291a041c00d000a014c06880ff053e27f400c81010106035414084cb028a1d649d28bbd0172063c3ae8070828b460481591871e3d03568d691e3209a) (ReplayFast.packedGroup 6 0x1d3c0028bb1125e0bbc02c845908d3123c22fc4fd23bd1166869906b1d5a2fac7f944558cf61b9a21dd08d238e41f220cc8490ea22ffc42294470fee10ea142c28503a62b821b5c1ab06a2537c0eb42bd90921064615847325625a540d982bd06d5114eb798da487bf0f7c22444518fee20fc3fc84fa829b053485741bb88fe06ea225c6bf03320bec80f8c8c8893126490a8bf288774ac41ce85470641108e198830108465a545ff8da3087510568a991110602105221dc331054e0c046dd8bba886b016473644278d622e5201fc38105ae22841f18167271e236c01f88d6883f0854098426f8ea220a4424826f05fa44dc69f841a84df2124002841f013a11f4211969504de2ffa211cbbb2eaa2e8220fc849000a32a450782fb233e063420f80a50e7218645dd8e952222121c13d85eb16ad105620a91c6883f283c17d841f0d6230ac5ca820b066a2ffa20fca0f05f6467c0c686b118562e545dd820b090e2ffc2f5833d16ad106e17486f3267a1c5433887f5255d1066615975517e5105648087268827511cb4a867087ab4bd4b39956c862b0c5437343b3800a0e941d9805d108a0eac1ce829d1f610ece0028377252608321d2c3a507660f548c6440d90962e4a1bfc37f296e063c65482f907fb513c91c87f128110fde6158adf0bea30721fad01f0baa11d21edc87101020f6c437885d18790f6e040887117fe21545fd43d58ea247f21e3d1f30c3247e21e2c18f296d0c8e07f832287871a145db43b79826305c4258c1487671d243ab918e874b1d6c3c6874f23410e2680c85ea86ff0be498e400d801a28a21bbc845107e0e743c487e485830b049f7400d9422107c5004005800a4f0c006420186ee0804513885514550dde5118a2110a6287a0eac16503a90dce3a6973286e3189c43943658d421aea1afd2fd25490d4e51f843486670d7c68742878f420a1a0edc2d303b5070626d81c0833f1e640cf418990ce06220bfc7d702fd0c9e27c843a864b1bf426c431589d2129a130c35304c10b3e3d9899a857f191c9de42a98dea503a151c66d08b10a2616789aa806700cc95442878f26234212dc6531a75076e3a68a44838355dc14441b589f252ba0cfc791158904c63a88468819f0ef4368409b8ea21e3a03fc6a304b5016e2da940a80a7134c15f4005800a1bb40068761019e1da2002c053000a06d41b88315001a1bb4a61944f0cfe01fc28894872ab617541e2940900b61c34220813104aa026c6b4836480ff00341568005036a0034a61867f00a60dc418a807f0e1a5fbc098c67f3026263412b8255079e04c48938ba929fd01fe0cf94c3078a1bac3cb87ef1b461a6c0ed405b8e1a095c22081c080a700140da8371062a003406780530a1a49f4a5b82f913fa12bca1686db04ae4fbc03f805b026101fe286884300fd09363c58797104904c61d183b30545014e0678005036a0c5400686ed00a6260c93e94b705f250b49f7940100b6067c1548327064a04c45d485191ab6093423e828705aa0e245bc42878fe6451a029c0cf000a06d41b88315001a1bb402983770e1a095c950944f27de0a1ca8a8d69074a52dcc0982a908961534629832700fe1fbc4e585810a221ccc36c92e5066642541b982d50bde0e248f34373a2a20dcc8a3433386660dfa1d2c81510464ad42f883a318a50e2623e8b7b10aa2dfa1bfcb8918822b1a199d72d06662c9a1bbc0cf001a1bb43b443758bbe193a1b9c6230c3a476a1b8c0551b290ce607c90b2864f1efc8be43259b124762191cbfd154e10645f1432188fa06ea18fc7d30ff21e8c29d85370b49076e0ed873c862b003437680cf2d810b062c9944e8553580c327425391124ab468e410b821615f2126c37f0139080e101820b0bcd05166ed8144806f00dc12682532f8642fa142c6b32f623baa0e6cc27039a30a20e3c1c7050a219c4368a2c850b284c42f8a1484d70f3c1c44037806e607c86242538c42186485e424d8c52363430e90c68497092c30c86232315092e8c9861d23110916557861f2e6908965138a2b109628a2106cc2b185221445f9420190d6216451741ffa9b2536c1db40e781ce5c9a0feca11143a28a20edc461064907364258c2a838f28a45138863142107063868a2504ad052e0a5832083772f8c5e4841517f904160828014836b508400641b399a206cc616886d17ed06ce433886510be2fd20c4c84d10ca2fe20a9c7d72dcd053623e8bf28297052c20893f2829727dc20d8a04828b14c419287408203106c2058bc081ff4e145ed840917cd03b6b478a03081e107c4fb40e5843a0b8c12a40cf8cfe0032040c871250a309c42b8bf280bb1e141bb862d0fc2217c6014053a986003201bd2071b21003602e837d001a0fd4002803700a6365c6ca805d001a06cc072808122f900360298005006e01744fe91d3001a3a24882801923aa0a040678f3b27ce5814859939922fa5a8c9b3914681cb014c04e8005006e44148a382d71e7601744fe91d327320bcc6498fa30d664a1c82381d316d5033e0298005006e01746cb8d95148d020601b8053000a451c0068e891e76441463b96a280bb4f0401b8053000a474400691d500ba0bec04091470c0e033a040c053000a00dc0068081019f3cec28c8053001a001401b8e89003e467c7e782fb1b2a55ac859816f022e0eec18f91d28103)))) (q (q (ReplayFast.packedGroup 6 0x4e8474d927b05062d0201bc005109206241d2804101b620a4067824b0c3200dc0dd81b5034609ba0dac00510924ac48f883a50e1e06d4bf7809d1d2a11f4141841924f62d5a0ddc849006e092c00283a503761ac438a8b950de634fc37c809c8377212400281b5013a11f420c84232eaa454c61f86f310c21c4422a8c3c836b0b9c17b841481b700144248189074a01048fe91f3078e036c0da87070e1e0bec2fe84a9094a093425a85931842309a0dac0db000a463c42483a500da01c40fd90c30892111c31d40db800a21241d280cf104e47f48c78c2901b60b3c0dd81cd100e3a6c16087b9013a0a0c14f84430b850626424800503124ac449782f328a609dcafa815f036a17842ec84a9094651bc2678512836b01044248005006e06d44148285019e0e643a4809d21823a641b58f4a836b00148f98e9b21863d341b5801f013a0eec8cf81171fc1062619882c70082212400282f328a61c5406d8621006e341c0da40db8e3219ec42486b101b60b3c37381cc81b71c6433d88490d62036c0c486e7085d065e4248c3f10d221845ff84271879036e42486b10e320624618867b10be1b9c6174081abba5b8a020c849032e053406d80051092065c958861d185620a4040804100b2081424780f907be117a102c61d01b6287c02c80051092065c9588c2b105202043398055040a123c25480951b4a0fd2102c0590c3a30ac414800508d1080e88691af07023f5a040c197109202040a6ccad0e1e01b4038820506e902060028849032e4ac406d80410c3a033c50f882903f6053430e882305f6296c5c68447010107ee00280a506fe0a7c5a0835f234239dc14090f2829b112424c814d2141071e39683e92fdd065e0cb8d09000a212415e80db0082015421680590ce61c6430e8849000a287c10681cd185613f441481c705f612620e3cd0909f2080c0fd91df07ee160cb574197800a187406d81971052033c0208849044a08bc24c864f038e156c949805d0d6211440339814845f00149499603109206cc42294470fee5d5435883ab073a1c440e3806701f60a74052832300fa2ca45a9886316a907f6424858d07663ec46d194aa8377212406782cf104e0c540e6419781b6010430e8849000a01641128197045e1264327858d2742156c0e380b9252612a4229951f00ba19ec07880f9235e511c1cb81ba838f21240e3837703f908be002861d0082036c11281970c82580c4248005252606cc42294470fee5d54b4a839d0e22071c20d80fb012a081405283231e6e01f474284312202450c00f853e832f212416781970931089606d861d1092001417d8d3f06fa1ac438c864f041a11540e64201909230a406782cf1096109c61341b380ba082c1124197909230a406782cf143e212c41381fb184e0fdc3dc86e70b1619ec25040db80822124002875b074a1d3c02c848f230901069e09453032e187442480050366036c41480cf0c9e156c02085d10bbe1a62020c849000a0bbc424864f274216340028c3f008228ac02e8c3f25a20d641b08b5717761c541db86f30de246645f484170556396c86c82812281036e0d99453032e212400282012562036c32785d10bbe176c34c40db80b2187450f823301b6309c1ed836106c62e345a0855b289e53145eb822f010e443436484cf180d036e2df884925424aec4878bd707720f645f9855b14be30643d980db0a96253c1c3836d08fe03e4a918f8a8467187450f8055109208cc1ed836106c62e341fe8b41298a112a119c24d25661f4495087b5121e1e8c5eb8bf30fea2f9420484fd2381080600294530366187442482010c9e08cc177c2f30d6108ce30e8201046601749d08059044a0d84220834705dd0ede424840c868f4e847d194bd2a3e413c7eb8beb1d210bbe07c8e41099e132c1db42338ab64a42100c849019e0b3c41381cd07a60bbc23a41b3a8a6065c30e8849000a1d3c3aa8d2f21a611fc21f81b325620d1c1198201088324bc7d194bd08b108ce42482c12542260c48780872f462f14119822f17de1c3c5bc43478e9e1d541a3420187b621249418200887f1d3c00287551092193c02c951f23d106ce30e8849087e5d540d9443f8eaa1d3c30e8849031213f49048427085e30c442f8c2e885f21344298c2c884f1ee4373867b2dc50ef63d486510d4a1f7433140fb8cfe2542020d2a10b36163c2cb858700822f745308c1b182e307c26387b1077a036c07d40cf909230acbaa92b1036501061bb92a10b36163c2cb84270b0e2f745308c1b182e4afc60f8b570082033a01fc019007d10b633996ad09ce163ca1887d50dc5109e2c7859709410b3e42482ce881b2e44206842685df212450f8361059f08340d9c37703650af63fb92b11a1106260c48ad717ed065e30e8849000a101c17886b105de514c2178829057a193c2df88232dde156c61f867b191a4a4460d87af032e017421f842d17ba2fa43f5880d1332244449682cf0a9229842998589183d10be178842f0ab60664646442fa8a60bbc424800505e21ac402a864f085e13f46e69804885f187450f82f1171a2124040848d06b20d8c5d68b4108ea0734220842f17ae46cc5f28671045e0aac87144758dce4aec33d871881031874424820d01020b044c192a11682112e5eb822f25150bbe02a80050e9e1d5417796ed1bba112a177d4530eaa) (q (ReplayFast.packedGroup 6 0x133ca91951f09461584a29835f17620dd41b684a5072e123c142837706c6446a1bbc117002e007c30f8d390e86132c0b691be86c7480c0ef836328a10dd67c290a928a2123c9f790c9072e41ec1b1c4cb0e960a041c08bd306ce2c5a1afc01f2a3e0d8c1b68c4b091e07fc82f835f20b90db600f951f2a46123c0ff8fe71fca0d7e265835e86c7547ca918f850526123c0ff8277017e431c0af8b0e86c3006400b8f9686bf1d2c0e743578032005c7ce43478c5658da190c74b06410c8e3a581170643571c5dc41b38fae06ca18ec17102d60a4a18ac50b006a133ca77810485ef133c13282ef84d21292170d69305d21bcc3989413282d0b6e37982e70e6235e4a95896a859f1bc4a188cb285930ba40a941c386124e8a074c4cf01d1049e09381c28583401c3c1867b293d06463598190857b1bcc88142af994e09a214ed6ad24e21282134c67b04d105662db8158850b133c3ed93cf007251120a9c6f32826141c27d95310b660c9c008822302a61e8a0e1c1c3023109be11182c884bf0b7c379867f12f6097c91c4265899e25c212fc35705b50466267811883ff133c13241c389a2141c3ed85790c6e329c01c825f03861f8c0ff4269a93e2682074ccd3006a11acb158097094601ac32d80e9130d09962838ca70065097e28386370af21cac5c741278a1a049c2678ca6824f133c25e85090c6e15e49e7831d0d22049c34095fc849715e431a859e8117142c01a857b0af2022a124c2af02b908ce16f8670845f18d45e1422585ce1bcc9a3421b8e2e207401b420d99560b9c37983f907e20b34009822104460cb4b5283af073a11b4bc088212f921c5a0c4cb5b1522019c4f440e78fbe13cc3b694051ffa1c3c1cf83ab092a226a02bc6350fbe13cca31876d147e48fc174933d0312262433387990aea1a2c2cf80570a721ba41348ffc81b305c430d820c80d30be4a5b897b043a03641c490190336039c034420d83563504a3a4209814a283a074c0e90029050616c827d07021aa41a4402d805a5fbc385942a826b06bc05f956d11ba0502067cf1706023d7a066c303004e3662020c48b112900de002877e805b033c09a80cd005a00dca51804109fa4e748c94135819a00dc052939d11fe33e4507923f08621efc4fa802709fa086a066c005005a21241f383a5006e359c8be918f234e5fc4790813527de03342618208826b00dc8be97f11e42009c09a42099a2244ba09ac0a511fe3f3491f8cf9084210c201bd7f1006e0014016884907ce0e9402c8208806f4e8409a802d13960f9c01b97f11e963cec77f81db22ce3c4201bc0051e9a528c01b91f8826b272c0398005005a029491f83290269082e40b87148413029491f832913e208147a183011e1d081618182ff229d080636b8b4a826b04d4181875113e104d688b91d7160a4562016c135005a033c1004135814a01b41688a0f019e33e447f939d026a0814218800505c248fc1f3820909fa45fc9d391970c0644c2104cfbb2306009c33e4205805a04d40528a0f019e33e4a518059000a0b8491f83e7065206ec36089f114020c0c1014201a73a04d4a518059102507f617f830322c107ee02c8f3c83771d4c3ac91e8826b02949ce8135231223fc1708d3f247e33e481690e721d602740dd912e826b4e74052802d000a23fc69f923f19f2027409a91f52402416c8ad81b51fc504d631e83e7014a01b417081352fde13a47d893e50e1e097c36e89150539041625d96250209076623c8279068900b6067802d014a48fc4c2818d02be4e7467c88ff03b210c427e93a71f6e40bcbee913083b3001401680a5247e26140c6939d19f20b841f386c109fa07343a981d900b246a468b910683b33f447cb8fa903b63f9a0e6c05923bd00b6052923f130a06340af8cf905c223fc04e81cd019e00b20e6d0eb225e40b40ddcfb5239a584a016c0a5247e00b20dac0bf0f4d00b600282e107ce00b490091ff23b244640ed915a82174cec91a40899e4e468489a93b5010d00b617080a50112192c09a8fb109d2516c2529787005a1b7408541b38faa12fa0d1c4c92ac5065eae6960d14dd06466f281a51bc506261d78ce7041220e203ac6b300e9042e2d4810b0b4d053681f8292821714d408540ff810e3f9c1c091be81f70e7c19640f79ea6132c6f94029812600a2075c02f0a7214d4607801481b744441c08fda819f0294044d6ab237601b49d880cf279900a627484a5273e01b40358029266e516c124923d2ae2097c0748088819f092407b4061a53a0764030408181d609940314037909200dc0a680411092001406783a501b602740408845288e1fdcbaa839d0e2203ec19080ff2e7a462206dc849006e34fc3274081800a212406783a5010220a401b858d0c9e010406d84e90946163c0d940cf806e2124a29864e8103212401b814d109200dc2c680050082445c8f991fd0c9e514c8c7827d1a7e001442483a5006e1634327861500820274403847d16aa2ff414f820b03f900de9e08041109200140c483a5006e020441480cf25620ab49d080db853e06fc5ab40cf800a21241d280cf032e20fc3fc88a8810300dc002884903120e940208db71b72463c8fe80db0c42430c9d0855b1d36513c0c8808105060a7c04e92b116ae11f442a8b29121e2d4a06dc00523fa463c42483a50402208c04e847d17e6) (ReplayFast.packedGroup 6 0xcc33984a909fa3a2c1be901f062a39ec66b8e5d083e3a4a048c03300b203fc1988515000a0b240a98da5012203c41be910d050a46bc101827b05b25ad40dd93a5053e2c64af6870b01a9054e164803300b203fc198875305c24e94048837d25fa0a7c162844d2cae57b40a993e700b20cc422687532602327c07c8321079243dc0aa91088643016489c815522950b16019833101224bf41be80590a2a1bcc1749367193e52f4b32930101f20b1419091091f262fac809432189961d4c02c8363022e2ee419088af0c3e231c0ef8f6520950d8e02c8fd306da3f0218ac6f305d225a2170d6b50593016407f8515000a117c16482f90a2a0014019805901fe015419893c130360a8c27e8d9b0cfe513ca0d913b28621dfc40896c0859300cc3a9805901fe4f0497e82c909fa441c8ed91dd00320f24265914913ce48fc79e809501f2187c3db8321128e045c4868fd1233e0d8a164c0ff006601549e092fd0ea614540028059066213f46cd910723ba00641e484cb2292279c37982e91e7a504c28784af0e620b6c17094190b6650520a9cefd07923c3a07fd51f28421454002831501fe015401983310592123c28c815309fa37cc72792c31d463a7c73f830306ea0b6417490a70db206bc71242c98a2a00140198331091e146416484fd06ea3a8a164c6f3042e0b221bac3311c9e3a849618e6106c30854169911c82a700cc3a987591d5903fea8f9421062a145401983310a32123c0a980050652015497e829f099e548c0ff84a5292e0d842658087019e270c57e80b901fe0dfc586877f0e16192c5718375160d0dfe3ad85171ab2192c58343618a2a0014252803306620a7c97e851906522c0c0678759166e1c2c37f86d906c20dfa067c0cf06060bfc8b443878b0612fa18ac0550a2a00142478133899e258c2bb9523006a142c099415380aa00cc1988515000a0ba418a8ce902a608744bd83892032146407dc0fb2925054e0a98033066214549b341538066123c97e83310a2a0ba467486f3000a1b6428c8153070e0d84265917709fa417c7f3922b237d0d861c583a509fa0d844f3911e874b00646048b7d09fa06bc830438b871644947cc801713cd0e2e604929e870f00cc198829f25fa0dfe44884fd1d863cc41bbc38105b203521bac61705b2077a18ad6f30a1614540028055091e0b8418a436d85b20552106c1e3134904a624c812880730ba401c40f58de60b9caf280f5041900e6379801100720b34a5a965486c701648d4932f220d0d7e37982e90e2d0d4e1a9927c81cb0b8c9af897b2a2a039418b846717090d1e3e587cd0e510ade1f181a1117222eca6b8009000e0ada191d555027d06460c88e3d1c4e06846fa42cfa8e60d74109418b831652f2063c97b01ca0e2c06341d18eea206cbff863f0e2a5bd45a785e30caa1b3a0e7c16d03ad070600291608237141c257933d15521cc2074c5790c2500ce0748033086a00cc07484fd2a3e39c2080c5072a2e063c0804033864600cc074811b01220164980951f230a03e46af90e90382460430f96b52306132c190811701e23eca0e0c05921d2327c0e09183274a0a7c3a5828106fa153c22695ec838301646af82c70ad506161be86f305d20b8439894132b360c9a08dc03301d213f402c917f0a1600d4163811b099e548c1328133894a0abc082411b80b2123c8bf403381d200cc28a800500b2046ca8f8f1e8237024402c951f230a007c28a90e92d6a460ca4288ad245a51049b3912c81230f1404840338a2a001407484fd1e4601648bf8515232e146424784310066464c08d911505f252dc7db86d902be2674817411b89fa03a400f919509961d2c0e7909b21da4b0c00c921716fa44c40d7969302ee40ba019c0e909fa01648bf848f1ad60b1c01941158a0e0b84164410183a2070207bc2d729c903a607b84fd01d20404163951d2a5201649cc80f9023631946f78e8f1cf63e8c13b8e2102be06849ca980309863a4c314818508fe40ea080c0591d1503a607b84fd058e547c28a8005284203a47518e4f28a6548c7068e3b18e214546f9848f1d421d2c26781ff04ca3a7c16783e50356040473094e529960b5c45d8e7f11aa0e6408a4101894a19ec13b82f328a23834727813317620fec73f83970ce20e041ac835d179204045b7413382be38346388e25033602fcbbf813281ef03dc191c515000903dea9480f685873d94a339634850b0e5c2b387c481ef13f407b82c7050a4e54b5a9399098603e402c82c31e8632547a082ad300603c477e8f451d7e18a419142c3ad6a3e8c9cc80f900b24e5426183471b4a413c15680f118960b0a1a3cfa328e20ab49cc80f900b24e5426196b50586312c08b8cdd209a404c19098030c524142161cf6f1faa4d347c9428583f6007c02c91df1b36514c17993c101f24774265874b039e476c1428fd1002e312c08b960725d241248a482fd0de6595433894130026088c1fd941b2f6d0a169e091dd0d0e604c824934d220d03de27e82c701ed07460c185b1238a141c2bc862b042e0b0c97c89951145070628385790b5617948028347038213ec96b8471110607441d8865881ef133ca91951f050a3d547619453091e07fc9f78eed01ee3d4c7a88f01022e187c1904285aa3e548ca29828521963fa424781ff002e045c9049205099634e2142c4cf27de))) (q (ReplayFast.packedGroup 6 0x17e691880048beb1d8c002439185b20e422f8c17326b90956128945504a9050e916922900f61e7c0a145eb8d66134a2f2d2fd13cd178e28180048bbb11ec16c834488c3045c2ed40bdad4a118405e45db8032007c13d947e8baf0e5c3e087c72e1917565288a4f081e29322e8c40703ba06840b180930dbe06222e1c1ab089d16f613d93b908f60b6467e4053834202fc02940b589ca02d215bc2d702c60ada2d9d6332592285a2d4d481089916969268d0a8b470d8c9da841e8b3f0854098838a8b375a4c2c140db88be402426340018002036a2cbc0012399163600087808b17000437c41bf800206fa086c001021916260008c34892f000424b45878002469a2c1c001226d15f600092788af70004873457180025b7a2b5c0012705159e00093528acb0004633454d800247f22a5c0011b6515260008c6c8a8f00046704545800236b204ec001013914ee00090c28a73000465e453780023522299c0011a0114c60008d048a5700047ef451d800236e228cc0011b61145e0008d068a2b000464c45118002463a286c001231114260008d6489fb00046b044f58002359a275c0011b55139e00091f089bb00048fa44db800247ba26cc00123f5134e00090be89a3000474b44cb800232fa263c0011f4d13060008fdc897b00047f044b980023f6a25bc0011c1512d60008fe2895b000466044a780023e0a250c0011975127e0008fb4893b00048fc448f80023a6a246c00123e5122e0009200890f00048c544798002426223ac00120ad11c600090c488d7000485e44698002353222fc0011ee11166000902088ab000476c445380024162228c0012029113e0009054889b0004829444b8002416a223c0011c45110e000904688830004816443f8002463221ac0011d3110be00091f6885b00048604427800247fa211c0011b6910860008e5e883f0004897441b8002454a20cc001228d105e0009154882b00048ab440d8002456a1fec00121110fe60008f1087eb00048ac43f18002352a1efc00123ad0f6e00091d287b300047e743d380023a221e7c00122090f1e00091d4878b00048e843bb800245f21dbc0011b2d0ece00091d8874b000474a438b80023a721c4c0011c710dfe0008e6e86eb0004635436d8002444a1b1c00121d50d860009118869300047264321800241e218ac00121b90bae000911085c300047ca42c98002445a162c0011a59093e0008ec0848b00047a6420980023baa0fdc0011e9107360008f4a8383000477f41b380023d1a0a9c0011e7504ce0008df0820f00047a740ff80023c8207cc30905ae5faa078c0011cde59dc74440eba6be25ec034821d016310cc1c4824e8127299455e40818de65a4c10b819a80c70e0418240598342540a019c5b10065014e0f592bd01b901365b68a9d00ce27fa019c1830bcd000628a800500664e84000402f809a342a000c02f09fa073401784fd0002016401983e7125e45fc8ee809324fa27ac88381552291000601784fd039a00bc27e800103f501362ff8ab280030004019851528a600b2000c4fd00a600bc07c8059235200cc026917f0ea60f9c8ee80011396441a000c47b06060b649b1827d02aa59ac48384ad22920684476800900020ba482482370d0e0e047e8405380a60824019405389fa00bc0fd81cd005e13f407c8059009a45fc8cf92731fa213ac824404d925e00ca022c30f05d500be01980b1008a0f9c099803309a6129433d866b0cc2508cb55802f036602c4022805307ce13f407880eb0f46013484d8eed2196432483d8753060609f40aa908b010242a416c83490b3a241c0048106809b00cc26984a50cf619ac0588045005e06ccb5583e701e2145407587a32846014c07f84fd00c648148cb8f552412447c30f81ab0eb209f40a996930102057c8e0804d2cb1054e0e081fd05a6429a031c03307ce13f407880630ea61d2c8ca40638066134c252867b0cd602c4022802f03665aac1f380f101d61e8c0a9942300a603fc27e8063048a187c1648f531e020b1413e82e901023cc423d82d916f22bbc13083cf0fd1020617494232d56134c01781b3233e205c04081ba8593187c019947503560c0c46088bf12fa257c39294890bf10b167a98f0102aa3c4a122c54300660f9c901911b1ea209f40aa830322ba0ba4122890d2cb20d340ef8473233e205c1f98081089d091601983e7240605548ae969302be129433088c124a2540c00381a120ba53bc9398fe50407190c0ef40638066134c252867b0cd602c4022802f03665aac1f380f10a2a03ac3d1866102a6508c02980ff09fa43b47918245232606ac10188e111d653bc7db82c52d260ba40af81ed021e018c61194b92f0a004c110856f098a5c1c1ce83d7205e0cb436942c59e460ca4898830915662b442188285a4e6074a101d22d299601e489882fd2d260ba4338815f07f6264c81741bb864a0fcc14482212d4a113a0aac27d06c1054e01984d3094a5aac01785910afe43e403140f181e200ca07fd463006502c6019802f0a2a02c401640f189a6029c25293cd0945024624e94a92889015600b9351009500ce02c80ff0122319401985212e1d00ce04880ff006614540028e910ea631941988e4b00aa3a3c14f827d09fa3a2c078837d274a382473d828507020b6458c870b15c9015604880ff18ca14540028e9100aa) (q (ReplayFast.packedGroup 6 0x158440b83250376088439783948e67186409a472b85ce1bcc14484a28e53130c267963307a51c66016848e8dfb1dcc04e46f983ba202237ac21114851bae0b786ea8da30becb3446cf902200da361c4bd05c20f6429581db098d096600c827b04764f1c1a740e5867210b4c0997f70641031e13d801925be23bca6082588063513c33f86f505c6087412a80c700620392318c1ab0d9e0d422acc16b0759140e2ac84a280d700140358503179506f601681e7037917f62ad8630863b0e041b1428b884208a422c420387a6110c62583d882fb506cc0494f8816b151c52c84ac80d701ac00284e10c6617f2035c00522525ac4270806b02fa057c37c8d370946364c0388553016a0a4c101831d02d2296c7bf420385a2431c7c2909b1c7648ac97a90a91176590c17288f920f63f1c84540b582be12942818073016905f603580052d62138428186f91a6e128c25285430aa619840be829305163e1c84e80bf0f764f04394907d0406433a145c0052d6205f40a8829322520a2c721899d1f190a2e00296b102fa0a4c2708d3702a20a2c35986c312aa01cc0e984a30aa6150c28186190b9e201c3dd93c10e520a7c03e819b14c51b0e916922927f24bd46ff428ba18e3e144ce8e3a82fb01cc00284e1225234dc281817d03021bb42fc84fb00ce16ec368417d89c2128c2a984a52252140c05ac9bf02f901ae00291292d62138405a806b02be1dac69b8151051605bc0b2817114b63db2145c28b0dfa057c0388351117623e438c8c4b0d86418a38cc2d102be3dcc7db81631f8a590c1728f971f8e3ea2361cc4b0d8640ba145ce0d02c23892035c0b5000a44a4b5884e10a060a2c2df876b094605442a185530e321ccc1bc872b00d50de68348c4b1fe101ae03882d100d61a2c03981d309021cd47ba81a106f11cd63138117287a296c40381de8e67383c7558e731c4e1cb631384810342234c9fc4719800a138425185532d6216fc03981d32252140c38c872b83361ca637685f505f6248c7e44719835601ac03882d106f3296c0d6428b816a001489496b1051634dc0a883791d3e1bf682e8c4b1fc90de637e83791fd6312c83146fd9d4a39c471285eb13262382134d7051f5d02d603980b502be26fc002912909c2140c25184a50aa605f61578252816b001489484e1016a05f400284e10946154c25291290a061bf46eb8dd904d11bf627084a52d62140c37685f50f7649cc9e0958d1342077c1638cc71b9e0e4469946f9800a0a2e270876a82fb1dac0be9273242902d60028d3709c2140c05a86f91b8236fc14546f9a2525ac427085030ed6128c252855324e6485437c8c7118de09a237cc1ab06a20de445f8feb2626565a1bcc351117e4c4c0d586210bd60de408b8fb68def06046c946b78d6e12e2375c16508bd1ba6253922b09a51b9e0c9809c8dc7496c93246e1816600b236ec27b06891b5e2688447035e5b1a36ad24f046d1b4e2648b7c835b126490a81ac8da317d430092af1f9105f62fe8615035605f49c4469989aa1a62367c61b2c311b36056969a8c17132430546c9a0525ef2089d265246652fc08995868d87045c0d5835129be5dca354c17302d2387c35482928a5b02a429646bb804e113405f81610342535c63088bb04222354a8982cc8d6f136c1c2844c8d6302fc0b095b68d5f009c20d8a5908b106b60d68ac28bd706acb8b45c38b8617aa339c649015a5782053c0a70749094e00285030bea1bb433982528d57001428185f50dda1cec93a96708d5302b40c68c748d471104915849e8d3f00b41bf45d3805a13422ccc2e92cf514be16e8bb12e8e0a4c8de84a6874f12f42298c4b091d0e6e37680050a0613ec2fa85d30bb214bc0338fc886b70bcc67d40b587ce02d20bec5f5245a245c03c85fb05fa209c2cc40b58dda001428184fb0b6217d4b4880b509ca1a7c1cd83a706b628240be8dc48d3f1bb400285030bea56344d093388d3706840d590668d3306aca8488e12c151a4600f86908d2b0f1c13e83ce8d2309ec94782388d1f0bfc0c4468ba062312c7dc468187c6075233ed4e124c919e61708215098d0f0e3a683c2805f3e04843802f214902c69af897b043a02c407d46779b2602a473c466588f61742331ce710152143232ec9b12cf1196e19489ae8cb3278405e89da8ca3160c03c4159a33e05ec0648b1302b1193e7478e4b02aa3972325c4812d1918be0d5862f28e9191637993048b8706842e1432f8c72048a178d6cf26090bb62a185ce84170bc4105428f851e1dc433a8c5705da6094a8a832e8c7f5fdc221463da92e0e5c3e384a8839716dc0ce81cb06f2057c6c04143a4524b140a1463ba44e01e2316c5012a6118a6280884f1f7d18961c480730732138c22341c38ea2070a311c0ad247d187e04391c7082918761b691c7082d185e37982e9278206fc14f80d488cf0cc4497860681f71bcc171935f12f60874a5c846701f513c62788cce8c274bf41df80868c234bf44e145a380e6404467481872d2644541688583249a168a303d45306fd0b7e37995312492181a167c2df059d11260ee8448830b28fc0c241d985b207622f8c47d0be1181e1718c3a805324bc01442878f320a1a0cfc79b033d181611094a882a3054400241e983d200122ccc5e30b31180e2dc95d28c03496400245fd996e0012297c52f0009) (ReplayFast.packedGroup 6 0x3a201dc419013a0ff40358073125e0ca420f858300da0b6423d9253031255fc46084990e9a243431a8415068a09c4073400f802a0c5401b83fd009201ac039803b013a05c4007892f28c60ca420f858308320b6423d9233031255fc46084990e8e1d344868415068a13cc3ef82711ffa0e7c1d58494801f00dc1fe803b013a05c400a831508d214dc03980b908420bcc00f800f08b2068452c82290632131c45e8ecd2e924b7c2068989082a588ca918418801f005418a8421003201cc01b80b907fa00ec04e817100922ed42638381001e1064a9680e9a7821052007c5b700d6141c10b84af0dde09dc075800f0292259c11780e907562102075c5b700d603c410b85790a0e045c035819d0396487c97586151176130c80588c709761f7c0708543049500ee01b83fd0b7e01cc8cf84c7007602e4210801f14b22ec422c403ba33e131ca3192730d5e106200ac03700d616fc0398015233e4ff404083fd098e00ec3579463083102068cf82f924fa52dc379932126be02c42198355262d0056c09803700d616fc0398015139600ee29b84c7006e0ff493e82f9296e0124035807301721084147873708290056a5b819b05f249f4379932126be087407580b101020c341aa814f292600541d0803a809300dc03583f50326045402481e7855252da08ad19f2e0a06f2024c06b059200dc29d8193091e1bcc174851d048601cc04e8171009212f4ba4868719d2114c91f860503420b3c008822312ce0f7c3718143091622b44c496230a99012603580370a7602740b88193091e007c08b809d05920e0400c851d04864f0408a87390a9a0f7c11c84c9009222ba0c9c6f305d201ac28e8243006e14ec2df8073125e01c4288815f01d60b249e084e9281a4e7cbf781c70a9a12f42a183250cc2525c04e819b05b211ec321838107f62d9c05d85c72d4a0b2a075c2e900e224bc07540f98402095a065c06b2782032c0f3892f01f207fc28e84230a920edc26485b2819701cc03582a706524f0401b80cb0612064c04e8203139607dc50b88bb118223e44be8d0b03ea0d8a0fbd46303ee0eea101c0b924fa06fc14f89c283ef518c4e581f68327032c9e0803700e649cc8cf8fcd0172518c4e58193077607de1e38155079d064e0138a171176230447c897d03ea064c23c41f5854e0dcc30f41938882296424f40cba78200dc035853b048614442a681ff07be009c065809d24e6467c2298a590979032e17f9233117a246c01382d508f6099cabf86c7019503e69e0803700d616fc0f3945105e609dc0ff80f9302619fca2793ef30360a340fa85612862164cba187470eea0d9c1b4835d013a066c12a871702fa46cca3c85b704221fd41c9815d077206740c9853b07be1b8c2454193861201e445d88c111f225f415982b90e4a102c5d183bd173d03e69e081e703fe09dc179803700d607dc343819329de0274261820301f20ce422182b7079d03e650b85b3117603e404342038a760f7c340845283ef24bc9e0806b03ea02740fb854d091e0f7c1648357097a1ce4b11821505ae33220fbc30903ee0ce41ec83d3078e0f3c00f8117050208e447b981683ef0c2450b88bb11f2605c19082e1010e54b41a441f5925e4f0403580730732044c01381bd03ea1a14216852b14b211d20faca17117a246c0f381410e8e55cc26184a3094a154ca18820b07d106f61d3853a82830c24a1b8a168227080c19c40f1845e09240744037806e138414b403781e206f431b806b0bda044c121851d0df6514c9e08d3f0a9a02740a082c9289e4fbc33f94b724fa50c42c087692d8207d43068877006d0506288828300e642acb1183f5115e0ba41df8ce90979044e0de8113024f01cca2993c11a7e10fc04e93b9117623e409386d919d211d429590090c261e5420a412785d20be430f4113803e06f40ee85ed02820b1c09394531a7e168c1dd849f09fa142404e877b0992005c49b893d11aa22dc46181f7027a044a0fbc4412d32348c2cb4141837a01cc19893b90fda22f4168891b0db21dec1688071031a027416a863700da07d4bb18331028201443ca81270831050604e82d9079e1634940811481e306f40358073091e0a8409383d308ce181c9e08d3f060610d404e874d0d0a07dc223816b0ed633a425b80f1017e602c0a083488ed70ba417c842112fe0d220fbcd3f013a1b640fb917b05f212dc05d834902e60502281c4d5279d04b62b1812c81d3141c07443e5899a140c1f2475f8a0218cc257875e8ecf09f45b147658ea259aa3b1d6b11ef91d86b588fc48ebf339c3d1475daa4a548c31fc63f08e9126eb3c849a8eb713549e7857909fe4a6c25d45298e1614a23acd11b28ea43b23aacab71662078459244bba7ba12ea3a9ce7d28ea1886184913084571884115474f80d642ea3a5c4e10751195632a941a866f0c0c3a683368bd717aca6f94d28e8b0bfc03991651276033a3a0d16512f6449239fd06b12761a6a39ec2b51276413239dc44728c6113a19bd2330d0a50da0f5c33703d51ad602186c70d6a1c9239cc54d05020b2239bd52d03fe106239ac46b085a0c84a8f97f706711cbe2a998088df70f7c24e8243024d067e3c4879707f63e6c3c4819e8cbb01ac74243959d463a847278e7102aa3982192ccab05ce1bcc2a9872b0376506c1f486fb044619720ddc2e70de6))))) (q (q (q (ReplayFast.packedGroup 6 0x3034ae4861b2e3e002c00380c5018639acb0785fb078211dc4158141119e047c01e80b9137648fc1944141aa0622f445d8303123e0cac45583eb0ae61a249e88141067e09720a5c00f03ba170c065805700d601cc9f6844f0a8e0c1c2b889cb09d24e7c2288325238e116209ec2e1006e40fc1b640e5ae0a060432d40cba4e6127c065837f0882127c27a805700e6003c243903f05fa160c274872a8197003c52d8487031a0c1c23c405780d6015c229927300d6032c164805708a60274072853b02ee23fca56848f0a22006413d82d9027a2c4c064812b07ea03bc10a8ce306f61b5209ec06b01960b2404e80e50a76015c2298177295a144447f848f04f6007c25e8173027a0ba435c83f4827b0b640cb40e580d6003c24e80cb0592015c22981ab0c3605c4072851108f60b64b0588e311c2249c9168e7d05fa0bfc1fa82e9162619c49aa84bc81cb01ac007849d00ae114c179892f0d0e123c18384bc819701ac02b8453001e1274a5b817702f614ec25e83071396123a02bc06b0196039425e8169017e015c24e81af25a6124c45f903f243e0bf4247897b239e0fd417f851080af01ac02b80e580d60394007849c81cb01ac09e848f00d6039429d80cb2eb2473c04e83110a2104f603580e50a760594065801f075a0f74bac809d07c64d7c1fa40e58196061ca5b40cb80d60b24065800f093a06bca779525281a130c2a68569091d032e03584bd017e05a416480cb093a4b4c91488e1092622fc46d88f3035e006c9e0854d01ca24bc27484a50dc21444330853b04fa186ca74903f03de002419a823a81cb01ac90f848e819701ac02bc4bd027a00dc29d81bd28c61c141ef40498a9254b4211403ba68609bc3d1400f80d6032c0248015001e0ba4379805701ca16dc10b87310296181401d8223029e1a74335865e829f199cbd2414b807a052617480730db100ee9e0803700760394379821702920af499e87bd162616dc1748a3f025a1cbc0a58811092e1e8c08b82c5076e3ccc211414b803e02742df92af07f60b34165801305fa057403b819d117e4c4c76684b5076654b421341498de60ba4589809d0b7e1dc43ba812d029e05243849457282220941fd82cb06ba052a0a4c09d06be525c0a4414f86d248fa0a4c14f01d20f641e781490765053e043852b084e05261c089a881d354b4bfb82e081cb007c01e803700761bcc174806b0b7e01cc2be969303365d24674923f0c0a0b3c008822312ce039416583dd01d21c543b8811506160684096c32106725fdc21641158c7e1142074ca3f0d7a1fd41d7812c81cb1bcc1748073007a16fc01b803b2d26066c6748605247e0b3c008806b0446259cba4801f013a28fc17e835906ba01dc99e82bd117a22fc3de891b26264f040728149022a1dec23a80e9084d052631a88392f51045622183b301d306847664057806e012400a800f007616fc02b969303365d24a0680b58b7e01ccb49819b247e15f404e82e9147e15241c4844719d2068416783191d9a088c1c587752fd20af43de97a880af00dc0248015001e00ec04e86f300d62c4c10b80b507120c842538339125e05cc013847905b203a408680570ece10b205ac00f0de6085c5898049002a00ec04e806b016a12dc17083d9125e127c18182d908f655fc3a687510a56015c25a40b5801e1bcc10b8b130092005401d809d05d228fc0358073016a24bc0788363058a0f3c181847b24a6230448693c12fde071c36080872c420fec3a68685059a0b2c11096a517c22f1c208834a81e3012400a800f007602743798217006e01ac039838101e20b6408a892f09ea2c4c37982e9147e4f04bf781c70d82161cb1083fb178e0b349be82ca822b24bc04e82d909ea1bcc10b8b13147e043420580570b0e5fbc0e386c12c420fec5df40f1807602741c081710de6085c589806b01d211ec07840e9807602741c086f3042e2c4c03580e901e324bc9e097ef0d8258842c3804c81d300ec04e83810de6085c58982e900d601cc18180e727821b0434a8b5916ce098457240e7860655fc929874711761c544939792816b00dc01d809d05d201ac0398349016a0dfc05c830305b211ec32c40b5807602741a483810de6085c1e9854916260ba451f806b0c0a4f0403694130c7a1cbc34e84350d0a02d41fd83830f4502d65b682cb177e0d642058bc680775c148cf86f305d201ac039803b01ce02d425b84ad08be518c1ec81d507ba03a416540b585d21bcc8cf97050076039c03585ed016a007401380eb03424fb424988bf00f2540c17e8a37044608844b383bb125e0f4a075c73b088502d6b82919f00d601cc05a8a59088e13a439580e9925e467c51f939f0376071a073c03707120c84253829328c6006c503833880770ba401b803d003e00ec190801900da00dc03980b90de614ba01dc01f007a5c148cf86f305d228fc01b8073016a1bac91f80b9200e00ec22f84b5034253a43138143061602ec4aa83dd059a0b2c111835d267a0af410588030f7a173c9e487a280771bcc1748605003e01ac08b8a5908a2039c03b82fd146e00441118967088654b401d40e7802e22f496f8043050200ee9e08474801f003c7e68015062a00dc1fe804900e6027401d94630842039c20f85830b79039e0079450807700dc1fe809d02e2003c00a83150092106401d84212fee) (q (ReplayFast.packedGroup 6 0x7bc2b787750816103c2048069159a173c11f88190a861984aa64075803e015c18485a500e902d614983fd001e0f8c2e1830a80eb007c02b830900ee22ec46a97b500e9024e02b8389088e10842c481a1001e0c2436b8007061501a60348075b0261142034c05700d20ff40078309028e134a034c01f03420c2c1f19813062900de00a827702be51441798687233e027449780730de60b3c302801304220874111803700d211441a481a10632007c0078ecd0616074c1b6836107ba186c89586310eea08cc0f7856f104e0af41aa840b0bde22145588ac915961b149984069802a24bca28919f013a0bcc343827702be1bcc30282cf0026084410e8223006e01a403a8447016a003c0d08319028615542688ecd11d6186c1c581ed0eea5fa408782bd0cc203cc242837b046608fc17e8003181901d602b875d0032007c03981a102860c2c47583dd04660d741ac96eb0cc208fc2048ac3001e074a034c015125e51448cf809d05e61a1c13b815f0de618141678013042208741118037001e170c034922d0286487c223406980d623844758ecd00d2113c26884d9003e00643ba97e9061619841ee8411081608f411981ef05020c3c1ac8615289a10ba034c8e10c3607bc2058069088e548c0ea83d280d3015c00f83ad0eb900de0698331058e015c03985310a66145c1c482930642003c00f801909a6170c0e98075075a264c58788bb117e0f741f088eb0186257c119956f06ba0c3c1ac84712dd60af409286610f7a20443d1855501e646dc1bd827f04ea08fc455840b119e047451c4023a4be23049dc4015804600544cb807300460054b2d80b902f6032409792ee8047003c062803700d201cc035832900ae008c1818015082e113c2e181d309a6467c0b2809d05aa024a034c023002a015c007802d00e6174c88a93b9244a187201bc00f01ba0274062805700460c0c00a806b0b7e01cc22782e92d2633a40c380690b86074c269803708f60b6456180bd0ba10376ba38014818b015c01180c501970c0c9dc9503294e111c01686b2818b008c02b8015233e027406c85ed060601ac03988bb11aa23e40629009035e05ac20180bb01960ff49ff923e8197467c0168187025633a488a969305a2526c19492e5012503168cf809d00e60a4c0168187222a5a4c2288d0b08b1008e00a805700e6008c2c1800f233e121c04e80c50882165c0b58559000e3032062c00f090e015c011841f002a05ec4cb8687296e11e4168925d06c5008e00a807305d2503467440158046032c1b1801508f2127c0078487060e0dfc0d584f5058e031404e80570b7e03dc20f82e92d26066c06e807905fa19c41fd81c681bb1bcc30d817309ea0b1c45f931312be075c2fd97ef038e048c413894b07f6204440040cb8046005423c849f001e121c18389cb06fd008e00a80c5013a01cc01180370a3e49f201bc05706420364007836c8047015c1818015018a02740358073044e0b6401180b9006e03640b8847b019619641c082e9065206246e189e4806f008c16c805707121fb49e0842c8047015c181803d006e14cc29884a7001e05cc1c0801b09a6038c07888eb11de48b448492512a0607640038025004606c409080dc81e34f046b9827d0859038e00d838105b2015c46688c511e624ac91685f108e2494400482371ada09c413e8661280a10b201bc2d900ae0c0c06c817108f6032c1c08037119a231448688f324be24ac916922926c607641a28d0b0856109492895032c5226443a38273100a0dbc00481a91ada0fb43308921267a0fc447a403780360e0423d817105b2015c18180f1006e23ac47888ef245a4c4c494890924a210ac9b18345003a001c07185c109d20a42078c01b07020b6468588fd24be24a4460842b24a2001c2e480e2806f006c1c0847b02e20b6402b8303006e1d1c9b1966b120e24140d081a9034e249c9168919085610949288347100a0dbc1f68009004a248411b827911e900de02b80d905b2089c01b800b000e02fc6b692510cc222ec99e88f908b203c430e403780360e0423d817105b2015c07180370012494445d89270b9210aa065c00f098100de1c08d6d0b2a038a00ac05701960c0c01680c5013a01ac0398015003e12dc01b81730ba656042238177296e0d241c0811f065218f4546411fa96e0ba437995cd28ae525c38b401580ae032c18180c500d601cc08f8015024e03ec09e41278196031404e82d9044e005437982e9023e15ec01681270272117c1c0861682730b6402b92511182243445d88ed060656046068559096e002c001827b046e102412c4127806e032c062809d05b2089c02b9251117613042e987ed2782184a00ac11f0196015c92888bb060600b4062809d002a163409c813c802b015c062809d023e032c92888bb11f2036c1818127207e402400a8416824f047c0658057005a031404e844708b20b54093413d827a114208fc0cb00ae494445d802d018a02740bb94b7023e163409c8127069104e647c80571a161084093c7ed024d047e0168148819700b4062809d00ae01cc34f8037003e121c3518177296e0d8c2cd8077117623e46858139083d031602b80cb060603149398d3f094e0a4c007903f09a50316939800f03ba015c0658303080e01ac03986eb0b86074ca8188bb117e235447c895f02961284265845f0982) (ReplayFast.packedGroup 6 0x384c0c08e5502de0b4c54440dd80e601ac19880c5065200bc0ee840702e211ec24c80dd1cce0b5434740dd866200bc0ee8407093211ec0b8807300d60ca400580a9126202dc4f4820505fe0326013916d0bd64592062c00b0b3200bc0648171018a01ac0058eb10de6189c0668e2b056a3aa46a18e9109fe1a62066c02f0c4e0862064c0c5005e01ac00585990cba3ac48cf97051c2638ac0b7872c818b002c0628599004a1972062c00b0b3200bc0b8840700d6002c63d8c7905d21bcc3b982bf25aa3a4440c8811018a10f475440c58de60ad442794150425003e0b281a1001d02f613d85dc813716d489f402f805e002c03dc0ad141900be03d809b005d017627f84d500ba0ba43798a37007226c424d409b80160afc27f84d500ba048c163809b00d61d8c25284a30aa6046408882af213a15bc14986b30c3228d202ec777096500be03d800b005e5ae484b402f817a01ec04d805d005e01ac00580c3213e1324342909f09c212943dd9621053e41cc1408b3481875ae400540bd80f600bc00596b91c6501ee03d87bb001501ee02e8303013600bc005807b1c5e33bc6788087277222f448d96b109c2129425185530ef63deca1890770c5213fc157814d20f901ee04d805d005e002c03d84c31812031471f407b817a17b4017809b06620a7c02e830300d6030c9dc827b117623e48e3807b211e0ba437980c9215a0b64b2b8ae30e8e4cf438a927108de2bcc38e8afa8193467cb82814d1f1101ee02e802f01360cc414f80bd01864ee445d88f9238e22fc4af88c112fa09ec00c806b001601cc3a687ed2ef20b4416c80c9210e0afc03d90928193032415f8025214903262f684130192346c051919f064a128a064c8290c322d5c4ec85271689030e02e8303013600bc035800b00e638fc3a6827d01860ba406482d91c6a467c01297051bfe390c14986a90e6503262f68af50ee6390c209882915f5030e13e874d066238c4194897f05a62c345818ae30d4e1c2c58440bd81360174017800b017a38f471f8501018603163a684c309aa033471b40c398a2313c11640bd8662026c02e806b001601cc9dc80190bca22ec26188f9017a343421d90cf0fda0b64b5884a3064a077a05ec05d013600642f284c30bb6043c00585010c664cac673809f045902d60cf86688137579c005405d80d6002c02e96b921410176035800b00ba579c869405d80d600bc720800b09c2128c2b084a5003e1a84141805d0e9e13fc08c9625022215fc200809b0f76420204dc7471a2a346400585bf0a7e1bfc848930505d2024e03882cd282e0c9c1f9938c80bb01ac0178e410506002cb588f8b002e138425185610aa6007c68a8d1926b222bc456922d297648cc84882fd2686122484083bf215e0b94144402f80d6002c03980a92cf613bc059802f05f20bec174892f210242bc194909121420bfcb5890372672579c3608f8b0c8e1c2c869838121ae1d5c5cd402f8016364c05984ef016e59ec054806b05f20bec174892f005e40dc99c90032bce191c94992cf0e161c3c2c893e500ca13141ce884500ba048c841909303b64352017c00b2cf60ba417d82f9012602cc49890772d6200ba049d53f001502465448b5f03ca292203dc00b09fe20a404d86190d06295c2fb40758c4e192a034c62709022e7202bc1b7093214042578633056a16dc80586ff0aea09ac95b92d919e900963b98024808b0c0c06c81ab242a1d940514037ac420f0a012c6f305ce5a0200ac6f305c619fc28d400f86320e32005c01528a6003c01b800b002a0cc416380570b7e170c01284ad094e130422f86eb0c36024425b912b0c622c3c18c81ef07aa15bc41380bb08e612d4179877500e2066c40e82c125da5bd42a04025806e002c00a85bf105e011401280370b86002c03493f90ae20c1c227406980ae0c2431d404580ae009418480370b860a4c9fc8493117e024403d801f0711009601b85c3004a0a4c9fc8493117e024490f8388804b00dc2e18015004a113c9fc8493117e08a449784d0804b00dc00580150b7e20bc183861b006e002c37585c3002a0cc402b85bf084215c422383750aca0b742499229026a5f5403888bf11c220b40cd94d72c5207bc2038625004a0f04241403780d202740228075001e0244049803700ae0c2405a84d1003e01dc45d88bd11f24b7c68597bd30160db205ac05703560c1c18493c1086a03dc03c8349117a4fbc48d8728812702440058069013a011403a800f02e2005402b84ad098e130425b81ab06d603dc25a843705c10246497801480eb003c03a8045001600540358073012212b4008852a81230054b64806b00e6024c0088519060e1522008c2dd0de6504c038924506620b1ca0b87310a26133c13284a3094a0fa404883fb04660b341ae835506ca00441c34093886a0c1c217407595e20052022c00f00d2027400a80570a2e0cc4163806b00e60bcc49793c104ee0e24216807507fa1bcc12f94130c0a04b4a0b84cf04ca12941f48091008a0fec5e682cd07ae0044b6584be80eb007c1848077117622f447c891b1a161dec1909421067101a65d88014806f108418384168017005419882c700e6467c179892f04ee0274343815f006e024c00f80b500ea11a422c800f034208a4a7481d3082e0c641858ecd117602ec00580030c3644ac2b3895711da))) (q (ReplayFast.packedGroup 6 0x6aca8188bf12be17ec413862f0ade03642f6806b03ba01cc01586fd05d20fdc5638341067e2b6c1308ab8805711b49df832c801f00bc0d5861b0bda000c03581dd001601cc00783032a06036445f931312be55bc01580450c8e1de44f689c106522c2c0e99319139a5c1403e404583ba028c79c9645008a0ca480682e52e0a01bc0e9815f137226dc19e81ee808b07744dd81d307ae4adc072978b041a27a2015c02f001e000c0d59503117e4c4c181861b0bda01ac0ee800b00e659ec2778d9305a2057c0f6810f00be019400e82710b3a1d1c9b08599008a0ca40c081d31375003e005923f0056003c02bd6b11f41003e91f800b001e00ac277805701ba048a02bc00b1b26057cb3d82d1005e06ac30d800300d601cc414956f026a25744b0901d11f2256c37b843106e21eecaf38749011100ae005800f2cf60b44039806b247e0ca401781ab0c36000c18489ed0c8e048cab7895d12ca23e4461898e801f01cc035923f065200bc0d5861b0006002c07884e1094a003c72c83090056048c32387790cae39d4b108e6d0d0a2eaa015c8292ade258407e897d0e921c9a007c07300d648fc194802f0c36000c00583070c623e8441483090246191c4f640038186000c035800b005e003c73b8d932cf602a4b5893391f7a3f343dd910b0d821c3c21890f30c8e4b3c1c08123242a269a007c00f000601ac017800b003e027c0158117002e010c456922d29ae015c0578d77014240d415a805b01371384092405b813e01ac017800f0056005c00f8117008622b491694d70006002c02b80af206a16dc15a86330a02556c04d87fd00b6183c2bc819d24ca461202bc00b1292027a015c00b013e00ac02b409f813e000c035802f00160c1c8ce80b52baa449205ac02f060e000c035919d0016003c00b801f022e010c45788ad245a535c83397f503be23b4463816f2fbe0e0422e409f8186015e001806b00ae002a007c00b2d7200bc007800300d6002c6bb80a12d6213847de816f060e045c625919d206a140431982b50b6e049404d86090c1e15e40ce918501f219f42648627065e468202bd6b11f7900ae0578948801f002cb5c8271000601ac0058e7709c24e7c05480650b22442a001c00b2d62003c25580c5003e00f4017806b001601cc015800302de045c52c8057050609ec05a85012b0a027c15a8ced171e41aa04fc00b09c213e400583a9013e140431992f9005e0cc40358073094604948e4955b01361ff4194805b2da216140ce92650cfa22fc2e2931303d6295205ac06b241e4f0c8924057805e003c062801f0006296400b81170056015c0358043115a48b4a2192652466067417e811d024204e46ea8dd322ca02d4907413980ae00bc00780c50006007c52c8117002e010c456922d24ca0474090819d001614043199763056a16dc07c860f0986026c093c3a9013e0496252865509450486035802f00161a6c837863920d50476017800f018a000c08b8017003e010c456922d24ca0674a21893514b2015c01e833100d6002c35084c9034615bc08e869b19da41bc67590270c661834270874b0c5a21fc337829f0ea9047600780c5099222b4916923305fa49940ce9443115e23b4001802b00d6002c07c8dd51ba645940cf84e1094a5c14337866103be385c89240f9805e002c28086330b6e1b22001c02b00ae003c062806b00163fbc7fb85010c6625347f9828300063ddc2db80f90c15000e00f802f034253a400186d28057015c00780c5005e0cc403581dd001601cc2f6861b03560c1c3188351023a22fc32393132c1604840e98f7713820754015845b05560a9c1948ad0824300bc062830700d6186c0d58351117e4c4cb058fcb001e5c149fe8fad21563e7202bc00f018a007c017806b0902015c0d5830706a217ac37188c102be05947e5890d1eee5c14b218fad1f3a0bfc16986dc80af003c062802f00d6002c02b8fef0a0218cc49d8ff3050603e430586d30b6e06847bb40f98f760d5a02bc02f0c4e003c062801f02de045c00b8a590cfa14f447088e5245a4b7ca21923326b2010c13d82fd00d600bc00587450e7e1d0437982b4801f031400f802f00d6002c007805701e20474313812123ca3fbc26a816f022e005c29e84e311ca419c96f804304e20a0c13d920f224a1dbc9fe82f90cea03e2090c0c5001e015c078811d003e00bc03583070bd6057c0b88a5b1f950476035802f24260c1c7fb40f1ad62002a02bc00f018a00bc035805723ca186c0d5830706a23f5c45f919f2626582c8d74057857e002a007c00b01e6002c3198501018a00bc198806b03ba01cc00782b5019215e48f686271276056437991e91fae0ca48a782050eae045c3488069175a015c886400f801601ac007904f12760462007c02f001e002c319806b23da135c08c40c98a020ad42db8b3f20150316035800b019203c406282bf1d210316064800b018a03ce3b9874a818b01ac06280f11cce00bca2188bf26260bfc00580c90c8e01cc198832903ba3aa430d81ab2c162b44142865c81e3002c06480e3815213bc06ec77326c10326039806b06620314194802f0016037449880b71b26057c07180c9229d038e0058d93066200bc0ee967b2cda02a417f89e91f9a438206ec0dd00e601ac19880c5065200bc32e8eb11cce189c24082ff2d1a0bec8cf8e2b128a) (q (ReplayFast.packedGroup 6 0xf2a02fc04500ae000c017801d24a622fc9898303001e002c02f92110c4e12043a8968d2afe419416886872cf63fb4753816f2b81017e02b8003066e0072022c00b0c6600bc00e84ab03ba01cc022846500b702dc28084e12b0a08b2022c05b00161404257863300ae000c00e9253117a246c013806b056a16dc06492f90ade12c42618126803b002c02280f30016011405b806500ae000c02f8e8f1d5e1d4400e405f808a01940018057060600bc00593b9118224344be806923d6189c24087512d1a0d34189904d0e7a09ec379922300bd01a600580450c661404032800300ae0c0c017806b00e613542bc85030802589406486830e8e0174b80916b00ea4092022c0650006015c181802f001e01ac005807323c624c427f84d5057e3a9cb1292112772017431384810ea222ec46091632d1a23e448691c72e7e4194022808680cb003c005806500d20afc3b9806f1d1a01e605484ef26c101be02b800f000600bc00596b10f763f4c230910880d3019400180570e9a0c0c017800f00d24ee414188c1121a0d3424090e1233e49cc1bc406980ca000c02b8303005e003c035800b00e601a449884ff09aa3aacb12862709020174b4683291cc6389c0aa8e5124fa52dc9fe815f259a077c16a818880d3077474691e72cf6364c2cc848105a259b40af83290311019600180570e9a0c0c017806b001616fc03980b700ca016c034801d1d2639ec6328c630c4e1204b468e2101ea4ff4327401d801602dc31985010006015c181802f00d601cc26a85790a0658943e780c90d06017400e9251118225f4b808e6900ea386a034c05b0016000c02b874d060600bc03593b905062304486834d090204642808da91b4e138411640658016015c0018065120a48b49dc80f3005e015c23d8407001602dc319850100060c0c03581dd00e6126403482e905be01bc14f82d904fa2ba2034c1dd080e126423d8171065201a40c482d51cd10196017805708f6101c00580b70c66000c3a6830300d60774039973f26c60d341418065093201bc19480691cd101be203800b016e140402b86f305be0ad472b80cd1c31019615f8e4b002a397202fc08727fa46b202bc00b00be18cc280802f00ae048c313806b03ba16fc49d84af00ca05648cf8431242a12644038bf728122094957824d0f6a2fbc59c8bf50d2e2fc4352918326fe40ca032c0650016017c28084af127618cc01780570246189c03581dd0b7e01cc0378431242a12640cd8807056a1d6c5fb86ef0de61c0c38387010db6209434b832917de2de42248bc50f4a2fc45ce823500fd01be032800b00be14042578633014200bc0ee80730302119427084a5013618a2032c00b00be18cc02b802f14b6048c31381dd0862485424c81711549017e0078d6f00ae0284001806b005e002cb5884e1094a128c3e187bb28620194af3805e80cb003c017800b2d6207742df868b0cee39ca02fd19b21de19ac7dc8d6f01420774939863d05e210c490a849907024604b108685178d015e02b805b81e6002a02bc00b0c8e003c00182bf2302442c3dd95e7015243bc8cd97f71ce501169fe81de801f00bc0d5800f00f222fc4af971f0ade186c2fd8827262622ec4ab804500b6048c005805702be05c452d843080af1dcc323861b03da07bc0878473112e200c2e7854309c21682007c04500b6048c050800b001e02a4017861b05fa015c02f843102e2019462e82e9057e1dcc3798a370ce2562c38a822307ba1fd4a69961d100620642ac87a3117615bc70e860312ae0bb2032c02f00ae000c31888270e461c84005804500b6048c323802f0c360afc3b986f309c21294af3825b1849017e005804500b6048c012805780060c24022800b001e02a40178e59060e015a02dc0450016003c054802f0356000c414956f0c6225744b288d511d2230c7668e7d132210c418497671c390116005800f015200bc0d5861b0bda000c03581dd00e60c0ca8180d9117e4c4c4af956f008a028c02d832900565d1cb82805f00ca00bc183903f1c59019619482e52e8e02a470a8081201a3e7c13d8ab91562149c1a08aba80bf00bc0f7968d02de3de202dc003005e03640d5800f2a0622fc4af956f008a028c98988bb11f20c0c00580a90c36016c291852700be07bcb46815f02de590c8cf8f9f1ef2471c134405f800600bc06c81ab2a0622fc4af956f01460c0c2f681dd00e6017c9fe82f503a62af41a08ad280bf000c01781ab2a06036445f895f2ade028c45d88f90606467c02f8e571c2a471c81f8e692e0a38b202fc003005e0364051919f11f20c1c7cf8ccd238e1cac7d7405b800600bc06c81ab001e540c45f895f2ade01140518303001602a430d85ed03ba01cc56881d307ae4adc0c08b9d1526078c529919f2f150116017861b000606aca8188bf12be17ec181800b00d601cc32380450652016c02f87731759017e2398647104e1d1c1a1871d080222645838bab0fbe0a9202dc02f03ba17b403981ab00060c0c30d800b0c8e01ac022832915a20f5c0079503117e4c4c317856f015207bc0f88b9d02be043c231936b2c860ec414d8b0700b62eb419f80910b9a11145d7405b8c8e149444685a6808b002c012800b0c8e000c01781ab01b20c0c30d85ed03ba01cc0228ad126d62e7437e82e9175a0d045af40458016191c017861b0006) (ReplayFast.packedGroup 6 0x1d44273871509ba2624401842b06f6000409785550d19009e035800300261234181802308d609ec2ed93b9022e230425c890d233e177404e402380d6000c009848d004e106c017850d0dc2471c01183a4805f000c0098027083624bcab59011295a0e9404e84b902ee007c2d4402785d2509c174806b0006004c246822700e614343708303074a33a413d8071031a0274029800105b22d648068ae48027009cb49802f0026016e69f809c802700bc009806b044e01cc02d85110e320fd400e82d9003e006413d8215097a0e0411b925711d5016e0178027002601cc2cd805b0d3e107c00f85a480b701cc113802f003a4e74013801305b2016c02f827b2772595c45d875111f2471c206405f8b3e108202dc64110360a547e181790a86017c45d805a80bf231c47c91c701b6116400d806280b74ee406584d0805f00bc013801300d60df429d8d030a2e11e41fe809d02aa0854098842d08e21244ad0891c805f009c009806b044e07741be809d005e16c46a796650bae0b4402d8511097a247423d83810251016e03981dd06fa027403583290b36247424c810d031205b424f84c70cf204c425a402f802607741be809d004e01ac017806508a6538c2208215026203dc0aa844b0b8620d423a402f83ba01cc0b1806500d200bc93b80bb29a202e2013c027033202740c18195031e057c009806b00be0194034845308be110407b805b160a1acc01e80ea80d3019403581a1005e03dc05f84bc80cb01cc035832907ea160c20f845905b2199202fc027033202740c18195031e057c009806b00e60ba4379805f097a127c22f830305b211ec0d085d10cb259ac40781ad0e8e523a02fc227033206540298a3f0de60ba4013809d0306063c0af801300d601cc1c0806508a6151c22082d908f6017c07385c30202110a032c199013a0e0400d8227032a014c17480270306063c00980730342017c0328eef1379019627a8a3f00d601cc40781d3146e04041088c610775017e16c847b157e1b7c5b34053a92e515c1af4027833202740c18195031e057c009806b00e614ec68184a70a2e11e4149801b07020c0c16c80bf181a134c2d581010672009c929948111760ff446382e90de60c1407385432a960432009d39900a609dc0c18293033202744978389003e145c17994bd094e01ac29d8331058e089c03986e9020204b43b8824129021c4c38a83fd0cce004c109405385e652f419882c7125e01ac02f848f097a074400c8117091601c4035815f0332060c04e8453070211fc029405f85e652f419882c7125e01ac03981d100ca12dc25684b504ee057c0cc8183013a117c1b581a1098203dc2d58101098e1cc41ec97f70a561dc40a782bd0636004e009805e80cb0bcc038807305e652f49cc892f00d606640c1809d00b61bcca2893c12a3e156c0899401059e01243358013030a017c14c851280b7019445d88c711f2342c02d406585160c24685925511fa111c2c484930d61017e17994bd06620b1c9cc892f103e20542ec85df0bc21cc402f87a3076a0e8c09d959e80bf0a1c2a085770a25016e2108f6508b1003e007805b00d6000c03982ad00be0274654919f0102106c03489cb0749017e0f3806b00060ab4246927d0836019405383a50cc6162c052846b08f6017c920925f11821d4ca21807589b601bea3183c480bf01ac001848d0012084406f805f0e9a139a032c06b00061234184927d296e007c03b88bb11f2019405581770a1a4024226406580d6000c2468309003e01dc45d88f911aa00f4a5b815f00e611ac0348bb5089a0684032406980e600f493e80b9000611ac035848d0612007c03b88bd25be23044be94b705f212e41478017022e4bc435a84e680cb0f8c1848322805f0684039806b06520f8c09f8493117e0194288847b05fe00ba032c0730ca1017e17c86752721016e3dd800e80af0a8c10f866d30361a4c2b68250808b070c8664015918225f43a883032745003e0078015000601cc035893b1a6e34c408c805a805f0b542e84015801e000c039806b05924a0416282eb12a604041e78015064200bc497834901d24fd2017c015064201ac00182eb0c5645bc04e895305c20b241b1802f03061144b2793a1069100be315916f013a0c841b1847b12a60b840b685ab19e624741b084990ea22a9c3868070802b000c2fe82ea801f000c039801506da0bac0078641031e4e741a4801d05c200bc9538450805f48ac05f809d1622208c17d83dd0bce020ca1d401d9a9e062a007c00305d60db403582c900e60c840d5801d06c60c0ca3a88bb117e2354989895f005e0b840ab8451174e003a017c321070a11440c185b124e6247404e81cf06c100761b6832100060bac49782f3069252f4170801727ce3a0200ad6b91a6e579c001911b00d65ac488f8f97002a02b4054907b1c9e4b0c3ac8117003e005ca3e4015abce021c00190ed00d6447c3a6806d221648fc7e682d10c92191c86f907b242a083a007c195233e157ca5e9693052a0b4487281470145002e00f8e81022e130cbc887428007002cb5c800b2bce000c02b8303005e003c005801d24a6230445e890d12fa246c022805f0ee601e4032874d0ef60dcc7318025002a077c9b18e5080cb002c02f877300f201140078ea7008a003c00580652d623fb2032c02f00ae000c00581170bb6)))) (q (q (ReplayFast.packedGroup 6 0x11ec002851529d6093c05881c100a60b6400184990de6071c9d0881103361c547ff83fb10fe17ca020c001005e02740028245125e03fc1f397ef281a272c0e68661049e070470b85ff238d00be0008005048a24bc07f851507ce503427489cb039a128c0e08155064a0fe2015c015005e010401584a7006b4f0400284bd0a7214ac07483d9006a142c267826505de0412015c00529de5494a9185630952130c3308263005654a4022c0050a220d8c21f97f7077500ae198829f004f4bf4002919f013a009c022833907be0f3c23d874d05b20d3c0638908804f0ba497e8005085a00ac043854d05b2031c5798909004d0116002804500320b243bd874d2aad011601080052ef2011c29d82c9115e22d423d82d911da24341a286f504750106002851d2de612b41db82c52a4a54a400c84232ef213d2017c353302612b2015c48108f602748cf852b044a12d2013c0bd0e3e0d3a00ac001026600bc0028045002a00d428584cf2782041200ac3d3000200ac01e837f008a111c002848f005e12dc01384d1026602549e08389086a15c400a874d0d0a236c2a188a70952128ca278661098606fc365402b807a0dfc002848f0056000401e8045088e009c2688005005e12dc099854905420e9401a850b29ee261c26786e5033a0424669976b0ade15dc0459373053a09b43798731146a248c09b8561020615fc3ce831f0c3201041c54045805e01140008005091e152409982a12a52016402ec37f005700ac1e940458002001424784b70a9204cc150804506fe4f049398435013a1d3402c83d30d0a1dac02f84c312f21084379803100b9017e04e93c106fe12dc2a482a109464fbca18805d86920a7c0df837680b3142c17b40458002025c099402f874a00bc01ec0012a5204ca017c0052a460f4c247837f0ac653bcc09952509520d2421a829f037e098c3a68685169a1c2459e870b16a22bcc2e582d90dce2a02013c00102661524150850f29ea00040999529000204cc002922f07a6123c1bf802700574f0491f927d086a10840ed8348804f00041bf8133000a48bc1e9848f0a1e15241508095045a4f0401384c3086a16dc939874d0d0a1cc404e89790841009e000848f026620241bf850f0a920a8425793c1086a1d34342876b00e2066c16d842112fe0d2433f84a900ae506a00ac0010a9204cc1d281dd034a0e1430d86f911b60dfc4be8a350ade001424793c1086a1d3437283d306e61a1421087250ed61bcc18b83532d260bf434e829f037e066c1448b3c802700d428584cf0209003e00083e71de1002e00083e71eb1000e0b6838116ea2a5a000c0011a6e000400780030026002c054967b125e166405b80b312620b4484d908b218e00bc85a93b503b623e486489770ef20112005c0130016000c0158e3a8027000400980152cf6007e38596ba802b0004009876f0ee61ddc3a3806b0016003c11380031d4639c4752839525860c0c00a84810de63a7c1a682b5120a3894916805880270774035800b0002003c0018073003e3a8c0138e71060600f474f81ab28ea005445d88c11d4a23e448682bf238e398417486f3004a4cf496a8e7f05b211ec2ee801304e24f649b5888709da199c90c8abc807b1d2c0004027ad72000200fc1dd00d600040018073015224bc2cc80791f9a0ca490a849913d207f43109196801701ac00580270002003c001801f007a176c604810f022e130c25184a50f8619acb5885531fca330c3af403d80025ae400182c71ad6464c27085010459007e007822700060004b5c803d2bce4b0c013801f06a222f496f8239022e0174b588fb680bb009c00f800f044e000c00096b9007a579c9618351117a4b7c11c81171182243445d88f9060600548e380bd2d621d847d480251fd5002e013800f0032007c00080031b96373400580af232e09ecb5884e12d76128c7f49431022e18a4021920508ae22b2005c0012bce002c0078227247e0172005c003004e003c00c80012d620d6c3bb8ba51fd2057c005920480bb00f400180730652465c14f81fd0c21009e01e8001001e089c0018073004e00bc056862300d65ae48b093070652465c17f829f0c2100be001806b2195009e0138003000200acb5c909a805701ec00040278006000400793b9117623e48e3802700f6422a013c0012bce003c000871b00e6188c60484c3000600648649779216a13fc011d62500b9005600a947480272b0c0158b5a800301ac0078003002612342758545004611ac000892f05e60e9400f802f117622f446a88f925be009c1e2805f233e12e408b82390502139c3b880630836085418480c1057202ec05f83dd089a060406b815a80c7467c2a284eb2e0a046c35b405f8026000c01383c5005e22f496f88bb11f2008c2358001125e0e9400f806b091a0274685841b2a4612e408b823905022bc427340278006004c000892f074a01ac24697f7004d00be0018013004611ac000892f074a01ac2468073045249541a8844d0612136c5da85b7083612e43988507078a54b4013d3c109cd00060018013004611ac035848d0a1a009c1d2800128ea494c03a40018026000c2868027074a01ac2468303004611ac45d88c111aa23e4493890d238e106c17486f32d26057c000809d233e49cc25c86b700361aec03740018a8a13ac11382d908f617749b1827d0e8e) (q (ReplayFast.packedGroup 6 0xc00080c3006f0074af3813e803b02f4bfb816e8003039421882d70066044c113800b017a05bc01b814b0d0e05640008117003a0a7c09f828115ca58ec51d4037800613fc019811301ca002c05e816f02d60284161963502b223f4249974b019a12bc1f240338016000c056806c8017000c03d800a801f049c091808710b6022a005c003006600ec00784e50015003e001893105f20ba404880dd0176076c007400b8066000c005870b2671002e0018033015200dcb2d803b12620be417482fb0a5a140402680430196035c0ed800a8087000c28081d3007600cc49882e905f6010c09d938708f601e424c80b30ea22b72021c2fb05d20be40018501009a0164b8495e70085016600181492bce076c0a0404d824a049c0a19709010100de01d803300061c6c49882e906520be4026812701160c04af39339010e1c2c01b404d800600cc05482f905f633fc071803b0066000c38d893105d20ca417d8499242a0074021804d01be036c06c827d0d0a0e0458a82a5178d013618091c7173223e41c08977021e0dcc09a4043827603cc0ed80f4807700cc001893105f60be405482d1003a04fc272933900c2503400181311262030c3428d9302be000431e804c8067000caf3803b02de00cc001871b027e5fdc02180c2807700cc00195e705d20bec001871b007602ac06f80192ef2036c021c4ff29e6044426695d70afe14a201dc301238e055493680a50146010c07940338e360ba419482f905f6000c0488131024a049c091847b0602579c14f808725fa2c043a684990ee62c3200ed5e700050046af3829e80071c6c001806f0022017c00e80b901ce49f404f827b00660bec174809d0652160c23d89c318b627a2019c00315410076008805f003a000c38d8033013e52dc17c9115016232a40bb8109026e02740da81468067004402f800300de006413d803305a20bec174809d0b0604dc8e388fb11fa49b44778493120a020c1bd8381021204ac0c3834502ea03bc20e8409283a051a019c011000600cc36c81468067016c008800319d2042405f805f044e007420382d907021e9c30b81368023514c00880333026027a019c011000601bca929523016a5fdc039401181ce0bcc38d801d000601bc03a81730212005cc0280b52a5a01cc0ff84cf01924fbc085809f028e0a045d88011013a04dc1c0800701050076001806f02e601fc00e85212a3a027c05a97f701a1007603f800300de01d40b9871b00be038404f827b031e064c320801d02120164be285b12a8200cc0fc809d123a15442ae881505b20e040358751079204dc174803b201a035202cc0e1031e064c00e859b0e36051c69f810900be000c03780e1013e09ec04e838102ce047c02c832914e2091c5464193800645d20c7c0e1013e000c0378183031e06640ca814701ce027408482c326ce04da070c00326c90346a8f8072808f11ec9a58046817b59ec001408385ae240a01ec09d007a07740cd84b9089a106ca5b82c305d500f6017809d007a1b44001403d802a00bc04e8823007a4514b338199233e0bec5f685e9010603442d795050809025e3e18556805f02f400a802f055a0d2201ec55b002900be070803d0abe4e7c037819524ee254c04b84d106fe001414a9693091e0e2c0178420807b089c203863d032600f41bf847b05b212dc1c0816d00de038420381dd032e111c002848f23961084174854f16ce134494681a520822afa0cbc1830b622a5c48e8498807b00f40c9d3a101c3005405ec00307ce00a2021c905017900261c0816d00360b6413d8117000e038411b88cb001222cc0214007822e23c447988cb116a5f7c00382388217186c1c281a50215000600084de831b000444f418b80023d720c4c001038905ee0008c8a82f300046fc4173800214520b8c0011e4505be0008dea82d70004647416980023b2a0b2c00118fd058e0008ec482bb0004759415b80023ad20acc0011d75055e0008f3682a7000476a414f80023b420a6c0011dbd052e0008ed28293000476b4147800211520a1c0011d9d05060008edc827f0004793413d8002328209dc0011e1904e60008f12826f00041fc413580023afa099c001192904c60008ef8825f00046f6412980023112093c0011ded04960008efa824700046f3412180023ada08ec001190d046e0008de48233000477a411380023b92087c0011d8d04360008ec882130004127410780023d6a081c0011e5104060008f6281ff000478c40fd80023bca07cc0011ea903de000824481eb000479640f380023cd2078c0011dcd03ae0008eec81cf000410440e580023c2a06fc0011e2d03760008ee281b7000478740d980023ae206bc0011e7d03360008f248197000478a40c9800207ea062c0011be9030e0008f1e8177000477440b78002378205ac001039902ce0008f1a815700046f440a780023d7a052c0011bed028e0008ef0813f00040e0409b80023c1a048c0011dc1022e0008efc811300046fd408180023c0a03fc001036501f60008c4280ef00046524075800253aa039c00102a501be000813280d7000408340698002328a032c0011911018e0008c8280bf000407f4059844e57340dc9457292e50ea020c61d093900be3a89476805b0ff419c842d0642076c29d4003a81a000402083f92d2648fc174892f01fe00b4104802f013a) (ReplayFast.packedGroup 6 0x10ba00fc0050f26154c01a84a3022e130c02588af11aa23e41c2801d085e0b6c30f401d800a03a41e783db02aa0b6c20c401b99364a042a581550a6d00463c88009006a045c91b80bf07b610bc2648054801f19ec335849707d201241db400d825a14ea005c001013a0264036801f0002027404c85050575002628784ae800f10b423c97790671000e10d87128003001c2f186ed09f6002c2dc85bb291600242fa958d0002000c87e8011001a3f2438884e107d217e403389be801b44a4a04400b80160074003400b8012001c2fa800d0016034c0008003001e0774011801b296e0d6c3309497004a048c0a180810262049408b8cca804b07740e980d3004a05b41c08a670066570c0c8403383ba0f4454b921503c2191c54d402583ba074c218812f02a6077c13d811702c206948008f2f068229b2011c009000e002c069839b0335006e00096bb0005003e00480070bc61bb42fa800d00160004001801b267a1da4366800e8037006c00385e30dda13ec2d685af0bea5634000800307d22ccc031401b8012001c2f186ed09f617d400580010006006caad87f91f920be417982e9028a579c0088d1d25da19cc08c80eb01e2024408983910145006e00385e30dda13ec9c6801180024114001400f82360a4c0788091007e0372004c009000e17d417d8fc91042180400080030462178c37684fb2b1a4f7c62f96cf0ca61aaa004c0070bea0004001874b000e17d417d8fc9102e1bb435f85e309f64e3400382fb0c02559400080032bae094a003c0010006001c3dd809a800f001c000800d02f2002417d800f020609ec008806c801f0004b5c80028013000400681790016003c07e8117044e0024069805302ae370cb1d94572c1a0e3c1cb80ff073a1e2416b83ff0baa0bcc081827b08f62902007c2270012000400580d3000602b4507863c800f00040019649000203f40038a5b02ad001e000800306b6040c0068179296e026c13d800906f6002c00b80d3080e001c02980228013002c000800d02f2005c0698003001e02bc056810301fa006c0ab816d001252dc04d827b0702001c08f8023810603fa004c0010036055c00681790016000c00780ad01fa045c057810301a6019c011800901360e0416c8a4b08722b92004c001001a05e4001800f015e040c0338023015a03f400d815708f6002c06980fb01fe0b540128033020e140401b9665029a568c0044037800200cc083800f000602bc006806700ee009402b801b015a002c069819b0002000c28084af00d201dc0be4033800200340bc8003001e02bc08180670046002c05680fd0036055c0b6847b022e3cbc0a6818301f2186c0f988e525be0f349f74025800242c4001402384e209ec14180230135006e0008003001e02bc081800d02f20bec00d809b296e004413882830047095c33a80a680370bec0008003001e02bc081800d02f209ec0388011800200340bc800b000602b407e811702be06040cc814d01f202fc0858107002243fc02a40118002000c280806900ee130c116400f8002003c7e68156801f000400794510205003e000927d013600340bc827b0662002c1c0800300222712006c00b0002000cb3d8d93125e166405482d105f20bec0af8151020603fc04d815700360e0410a80250066008c00783dd014e09f411b88eb11e249b449482b1084a10a419d847d100600343b981008067054400080032cf60bec49880a91b26062c1f393392006139481b96210e16163c10383330d590096069863c8047000c99c870f01d9003e00184f113f211ec23e80fd0c9a0402005c00b001e000400196b102c5002e005801d8bea00043a5800280130f8c5b9800915cd003e005800f003a077437685e309f617d4ac685ed0002000c0b296b902a207a4af381590242043cad2829f2d7644a44a5816902ba074c3ab81a5157500762fa85e30002000c00786cd02b5003e00096b10005002e00080032d620432001c00501ed000600196b9000100265d493808003000400580bd00060024094807d2bce01b405280ad02365ac405b87bb0246003c0aa8407015606243798025011208ac06286292d75003e05e818d017a04bc05b80a5053e048c31e827d2669002600196b1006600dc00780030c461a84005801d2fee00e401180bb001204d201cd04500050026005871b0006188c00e97f700021a842a18009004604cc07a84e10649008e001871b09fe1334011401d8de6504c51f86a100061c6c08e8121012254b404584ff0c8a1334a7995d72c4a0614a958092801f002c05e8033006e1a8414f80010506000c38d832900da02b400e8039060205540908091001e045c08895d70b0a28f201cc0030e3603740bd806501b2036c27f84cd29e60444aeb866b02fe025c29a84af02720abc065810b029d00de0198001001602f4001871b006e00cc00080030e36188caf384e1021e021c09e80a30946150c192800901e500de19495e7053e4bf406780df010e0b4c57140338f76000a00ec85b2ef2005c06c4001800600043dd813080031c6c00180010de605ac050800b2bce01c4a09813f003a030c27f864500721334aeb94170ac60412000c00b017a05bc05080030e3600cc0898001233e056401b80c309fe579c26684a3094a04441be92730cd605fc0b8814b095e042c0664037801600dc00140018016))) (q (q (ReplayFast.packedGroup 4 0x2c0338007093e14ac1ec802b10b6131a003c00500024f040149529002e003c00393770cfe513c02b85530ac250c4a0d949d0d9e1c5a003d3c1000254a400b80070052000c203863d053e06fc008838115ca0b64022400b800a00049e080292a52000c20394b70c7a0a7c0df800d0016045c0b68a3114e60f441c08a7708f60d8a004c001278200a4a948003001216fc15693950e6a06fc08a84c30016045c05f804b115e231cbef8011810e03a41e7400b895a00d2004c00500024f0401495290006101c2b5819b296e5a4c31e829f037e003408a8a73007a0024361849e801302fc1c083150f4e0d8a001c0012a52002c17d8c05233e1b446088fcd14b649cc04c815f000a00549e08013001212a400185530ac21bc43778497002e003ca0d8051058e006c121400f876e13d421197790a3900260028013002a19fc006800f001210fc07483ba801f001428e82c908a612f4246824307be153405f810b0042588c24e88af0a1e0b6c06083f4801319fc0df80050026045400d800909ee143c0428011001e1e4c2a980350946005c08b84c3009622bc46a838507b658542174011800a1e4400880350a86045c25184c3009622bc46a88f9070a0fbc02040098cfe06fc00f800f0f22002400880350a86045c25184c3009622bc46a8385003a) (ReplayFast.packedGroup 3 0x50d4b1086612a52604c14f94ef098628cc0698026800f001400093c1005254a40018407000e147424784bd04860f7c288854d050600341fa803105d2014c14f92db0591003600093c10052001424795290a22153414184c90042005c121851d00060b5400682c926520be433f944f0a76154c2b080470e8e5272006c283002e000c1c0808311e622d49ac400b879e216c18a4007800a00049e080292a52000c203800724fa48fc31e829f037e2714005800d063a127a006c6c3002e0e040439779079d002e00093c1005254a402e400780024f040148003012a001c004c02f0711001e0008095278200a4a9480090392)) (q (ReplayFast.packedGroup 2 0x99428596f3099e548c02782ef0025000e00093c10052000c0038a330012001c9e09813000254a402293c1000200a400394350cc254a4c0981bf29de130c5198005000600342c6802d08f6003c043800b0591003e00c80c7121223ec1a7800f07be153404783f4801f1d3430f400da78200140008029000e) (ReplayFast.packedGroup 0 0x10006141404c808c80074f0400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42760 : (runProg 6 (evenMask 217) (s42760,get4 s42760 0) p42760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h98 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s42760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3155,Z7298,(R u1 Z3 1)⟩,⟨Z816,(R Z4834 u8 8),Z7817,Z816⟩,⟨Z1496,Z5750,Z1496,Z1496⟩,⟨Z2416,Z6750,Z2416,Z2416⟩⟩,⟨⟨Z334,Z3300,Z7409,Z334⟩,⟨Z1005,Z5083,Z1005,Z1005⟩,⟨Z1626,Z6106,Z1626,Z1626⟩,⟨(R u98 Z2587 98),Z6834,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u91 Z546 91),Z3525,Z7520,(R u91 Z546 91)⟩,⟨Z1152,Z5329,Z1152,Z1152⟩,⟨(R u101 Z1986 101),Z6317,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u118 Z2781 118),Z7089,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u70 Z705 70),Z3829,Z7655,(R u70 Z705 70)⟩,⟨Z1324,Z5466,Z1324,Z1324⟩,⟨(R u108 Z2251 108),Z6501,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2915 57),Z7193,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u118 Z3202 118),Z7324,(R u1 Z92 1)⟩,⟨(R u65 Z868 65),(R Z4886 u8 8),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1515,Z5838,Z1515,Z1515⟩,⟨Z2445,Z6770,Z2445,Z2445⟩⟩,⟨⟨Z388,Z3321,Z7432,Z388⟩,⟨Z1039,Z5131,Z1039,Z1039⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6156,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2647,Z6870,Z2647,Z2647⟩⟩,⟨⟨(R Z590 u44 44),Z3593,Z7556,(R Z590 u44 44)⟩,⟨Z1193,Z5359,Z1193,Z1193⟩,⟨Z2054,Z6354,Z2054,Z2054⟩,⟨Z2815,Z7110,Z2815,Z2815⟩⟩,⟨⟨Z726,Z3891,Z7683,Z726⟩,⟨(R u91 Z1381 91),Z5538,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2271 108),Z6588,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2944 121),Z7215,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨Z161,Z3259,Z7349,Z161⟩,⟨Z909,Z4941,Z909,Z909⟩,⟨Z1539,Z5872,Z1539,Z1539⟩,⟨(R u108 Z2474 108),Z6791,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u1 Z415 1),Z3388,Z7464,(R u1 Z415 1)⟩,⟨Z1073,Z5210,Z1073,Z1073⟩,⟨(R Z1817 u97 97),Z6204,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2663,Z7045,Z2663,Z2663⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3690,Z7584,(R (R Z640 u5 5) u45 45)⟩,⟨Z1216,Z5399,Z1216,Z1216⟩,⟨(R Z2112 u97 97),Z6398,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2856,Z7141,Z2856,Z2856⟩⟩,⟨⟨Z759,(R Z4777 u8 8),Z7721,Z759⟩,⟨(R u27 Z1400 27),Z5594,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,Z6656,Z2341,Z2341⟩,⟨(R u121 Z2979 121),Z7239,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3276,Z7386,(R Z190 u66 66)⟩,⟨(R u91 Z967 91),Z5053,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1584 91),Z5988,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,Z6812,Z2541,Z2541⟩⟩,⟨⟨Z482,Z3469,Z7497,Z482⟩,⟨(R u70 Z1127 70),Z5297,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u108 (R u98 Z1855 98) 108),Z6264,(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨Z2692,Z7068,Z2692,Z2692⟩⟩,⟨⟨Z672,Z3755,Z7621,Z672⟩,⟨Z1241,Z5426,Z1241,Z1241⟩,⟨(R u108 (R u98 Z2157 98) 108),Z6461,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u118 Z2887 118),Z7169,(R u118 Z2887 118),(R u118 Z2887 118)⟩⟩,⟨⟨Z787,(R Z4802 u8 8),Z7786,Z787⟩,⟨Z1450,Z5658,Z1450,Z1450⟩,⟨Z2374,Z6731,Z2374,Z2374⟩,⟨(R u108 Z3097 108),Z7270,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3180 u54 54),Z7303,(R u1 Z10 1)⟩,⟨Z820,(R Z4842 u8 8),Z7838,Z820⟩,⟨Z1501,Z5774,Z1501,Z1501⟩,⟨Z2429,Z6755,Z2429,Z2429⟩⟩,⟨⟨(R Z347 u69 69),Z3305,Z7415,(R Z347 u69 69)⟩,⟨Z1021,Z5088,Z1021,Z1021⟩,⟨Z1640,Z6118,Z1640,Z1640⟩,⟨Z2613,Z6848,Z2613,Z2613⟩⟩,⟨⟨(R u91 Z557 91),Z3547,Z7534,(R u91 Z557 91)⟩,⟨Z1164,Z5334,Z1164,Z1164⟩,⟨(R u101 Z1996 101),Z6326,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u118 Z2790 118),Z7094,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z709,Z3854,Z7661,Z709⟩,⟨Z1344,Z5488,Z1344,Z1344⟩,⟨(R u108 Z2256 108),Z6510,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2931 121),Z7198,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3219,Z7332,(R u65 Z115 65)⟩,⟨Z885,(R Z4899 u8 8),Z885,Z885⟩,⟨Z1525,Z5848,Z1525,Z1525⟩,⟨Z2455,Z6775,Z2455,Z2455⟩⟩,⟨⟨(R u70 Z392 70),Z3339,Z7438,(R u70 Z392 70)⟩,⟨Z1043,Z5153,Z1043,Z1043⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z6170,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨Z2651,Z6876,Z2651,Z2651⟩⟩,⟨⟨(R u108 Z600 108),Z3602,Z7563,(R u108 Z600 108)⟩,⟨Z1197,Z5369,Z1197,Z1197⟩,⟨(R Z2058 u102 102),Z6368,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R Z2831 u39 39),Z7116,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z732,(R Z4739 u8 8),Z7699,Z732⟩,⟨(R u91 Z1385 91),Z5548,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),Z6600,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2948 57),Z7221,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨Z165,Z3264,Z7364,Z165⟩,⟨Z922,Z4952,Z922,Z922⟩,⟨Z1544,Z5964,Z1544,Z1544⟩,⟨(R u108 Z2479 108),Z6795,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u65 Z437 65),Z3415,Z7475,(R u65 Z437 65)⟩,⟨(R Z1091 u69 69),Z5218,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z1828,Z6218,Z1828,Z1828⟩,⟨Z2667,Z7051,Z2667,Z2667⟩⟩,⟨⟨Z645,Z3696,Z7599,Z645⟩,⟨(R Z1224 u8 8),Z5404,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2138 u34 34) u44 44),Z6418,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨Z2864,Z7147,Z2864,Z2864⟩⟩,⟨⟨Z765,(R Z4788 u8 8),Z7726,Z765⟩,⟨(R u91 Z1422 91),Z5604,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u38 Z2346 38),Z6660,(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7244,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z3280,Z7391,(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u91 Z977 91),Z5062,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1591 91),Z5998,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2570 98),Z6817,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨Z492,Z3475,Z7503,Z492⟩,⟨(R u118 (R u70 Z1131 70) 118),Z5316,(R u118 (R u70 Z1131 70) 118),(R u118 (R u70 Z1131 70) 118)⟩,⟨(R u108 (R u98 Z1859 98) 108),Z6278,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨Z2698,Z7073,Z2698,Z2698⟩⟩,⟨⟨Z678,Z3786,Z7628,Z678⟩,⟨Z1247,Z5433,Z1247,Z1247⟩,⟨(R u98 Z2161 98),Z6470,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2893,Z7175,Z2893,Z2893⟩⟩,⟨⟨Z796,(R Z4815 u8 8),Z7792,Z796⟩,⟨Z1467,Z5704,Z1467,Z1467⟩,⟨(R Z2380 u102 102),Z6735,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3106 57),Z7281,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u118 Z3186 118),Z7309,(R u65 Z26 65)⟩,⟨Z830,(R Z4855 u8 8),Z7845,Z830⟩,⟨Z1505,Z5780,Z1505,Z1505⟩,⟨Z2433,Z6760,Z2433,Z2433⟩⟩,⟨⟨(R Z352 u69 69),Z3311,Z7421,(R Z352 u69 69)⟩,⟨Z1029,Z5104,Z1029,Z1029⟩,⟨Z1649,Z6126,Z1649,Z1649⟩,⟨Z2632,Z6854,Z2632,Z2632⟩⟩,⟨⟨Z566,Z3566,Z7540,Z566⟩,⟨Z1178,Z5338,Z1178,Z1178⟩,⟨(R u101 Z2000 101),Z6336,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7099,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z713,Z3866,Z7666,Z713⟩,⟨Z1355,Z5503,Z1355,Z1355⟩,⟨(R u108 Z2262 108),Z6530,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2935 121),Z7204,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3234,Z7338,(R u65 Z125 65)⟩,⟨Z896,Z4905,Z896,Z896⟩,⟨Z1531,Z5852,Z1531,Z1531⟩,⟨Z2465,Z6780,Z2465,Z2465⟩⟩,⟨⟨Z396,Z3353,Z7443,Z396⟩,⟨(R Z1063 u5 5),Z5193,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6182,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2655,Z6883,Z2655,Z2655⟩⟩,⟨⟨(R u108 Z607 108),Z3616,Z7572,(R u108 Z607 108)⟩,⟨Z1201,Z5375,Z1201,Z1201⟩,⟨(R Z2063 u102 102),Z6380,(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨Z2840,Z7122,Z2840,Z2840⟩⟩,⟨⟨Z744,(R Z4755 u8 8),Z7704,Z744⟩,⟨(R u91 Z1390 91),Z5572,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),Z6612,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2953 57),Z7227,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z173,Z3268,Z7369,Z173⟩,⟨(R Z932 u66 66),Z4964,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1550,Z5972,Z1550,Z1550⟩,⟨(R u57 Z2490 57),Z6801,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z455,Z3433,Z7482,Z455⟩,⟨Z1095,Z5228,Z1095,Z1095⟩,⟨(R u98 Z1847 98),Z6236,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2674,Z7055,Z2674,Z2674⟩⟩,⟨⟨Z654,Z3716,Z7604,Z654⟩,⟨Z1231,Z5410,Z1231,Z1231⟩,⟨(R u108 Z2144 108),Z6428,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2868,Z7158,Z2868,Z2868⟩⟩,⟨⟨Z771,(R Z4794 u8 8),Z7770,Z771⟩,⟨(R u91 Z1426 91),Z5612,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2358,Z6676,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7259,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),Z3284,Z7398,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨Z989,Z5074,Z989,Z989⟩,⟨(R u91 Z1598 91),Z6008,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u118 Z2578 118),Z6823,(R u118 Z2578 118),(R u118 Z2578 118)⟩⟩,⟨⟨(R Z507 u66 66),Z3493,Z7508,(R Z507 u66 66)⟩,⟨(R u118 Z1136 118),Z5321,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1863,Z6296,Z1863,Z1863⟩,⟨(R u118 (R u101 Z2734 101) 118),Z7078,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨Z687,Z3799,Z7635,Z687⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5441,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),Z6478,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u118 Z2898 118),Z7180,(R u118 Z2898 118),(R u118 Z2898 118)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4822 u8 8),Z7804,(R Z802 u8 8)⟩,⟨Z1481,Z5733,Z1481,Z1481⟩,⟨Z2389,Z6740,Z2389,Z2389⟩,⟨(R u121 Z3136 121),Z7286,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u118 Z3195 118),Z7316,(R u1 Z38 1)⟩,⟨(R u1 Z849 1),(R Z4864 u8 8),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1510,Z5798,Z1510,Z1510⟩,⟨Z2438,Z6765,Z2438,Z2438⟩⟩,⟨⟨(R u70 Z383 70),Z3315,Z7426,(R u70 Z383 70)⟩,⟨Z1035,Z5117,Z1035,Z1035⟩,⟨Z1656,Z6140,Z1656,Z1656⟩,⟨Z2642,Z6859,Z2642,Z2642⟩⟩,⟨⟨Z577,Z3575,Z7545,Z577⟩,⟨Z1187,Z5348,Z1187,Z1187⟩,⟨(R (R Z2036 u8 8) u39 39),Z6344,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z7105,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u70 Z717 70),Z3876,Z7677,(R u70 Z717 70)⟩,⟨(R u27 Z1377 27),Z5510,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2267 108),Z6578,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2940 121),Z7210,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3246,Z7344,(R u65 Z130 65)⟩,⟨Z905,Z4926,Z905,Z905⟩,⟨Z1535,Z5863,Z1535,Z1535⟩,⟨Z2469,Z6785,Z2469,Z2469⟩⟩,⟨⟨Z404,Z3382,Z7457,Z404⟩,⟨(R (R Z1068 u5 5) u53 53),Z5201,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z1812 u97 97),Z6192,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2659,Z7040,Z2659,Z2659⟩⟩,⟨⟨(R u108 Z611 108),Z3645,Z7579,(R u108 Z611 108)⟩,⟨Z1208,Z5379,Z1208,Z1208⟩,⟨(R u121 Z2100 121),Z6387,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2852,Z7127,Z2852,Z2852⟩⟩,⟨⟨Z754,(R Z4769 u8 8),Z7710,Z754⟩,⟨Z1394,Z5578,Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z6624,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),Z7233,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z185,Z3272,Z7375,Z185⟩,⟨(R u27 Z941 27),Z4991,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1560 27),Z5980,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z6806,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z469,Z3446,Z7490,Z469⟩,⟨Z1106,Z5247,Z1106,Z1106⟩,⟨Z1851,Z6248,Z1851,Z1851⟩,⟨Z2680,Z7060,Z2680,Z2680⟩⟩,⟨⟨(R Z668 u69 69),Z3749,Z7610,(R Z668 u69 69)⟩,⟨Z1235,Z5418,Z1235,Z1235⟩,⟨(R u98 Z2152 98),Z6450,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2878,Z7163,Z2878,Z2878⟩⟩,⟨⟨Z775,(R Z4798 u8 8),Z7775,Z775⟩,⟨(R u91 Z1430 91),Z5643,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,Z6688,Z2365,Z2365⟩,⟨Z3052,Z7264,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3293,Z7403,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1000,Z5078,Z1000,Z1000⟩,⟨Z1617,Z6022,Z1617,Z1617⟩,⟨(R u98 Z2583 98),Z6828,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨(R u27 Z518 27),Z3519,Z7514,(R u27 Z518 27)⟩,⟨(R u118 (R u70 Z1140 70) 118),Z5325,(R u118 (R u70 Z1140 70) 118),(R u118 (R u70 Z1140 70) 118)⟩,⟨(R u101 Z1901 101),Z6306,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2742 101),Z7083,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z701,Z3821,Z7641,Z701⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5457,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2201 108),Z6490,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2902,Z7187,Z2902,Z2902⟩⟩,⟨⟨Z808,(R Z4827 u8 8),Z7810,Z808⟩,⟨Z1488,Z5737,Z1488,Z1488⟩,⟨(R (R Z2404 u39 39) u45 45),Z6746,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z3143 121),Z7293,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,Z7299,(R u1 Z5 1)⟩,⟨Z817,(R Z4836 u8 8),Z7833,Z817⟩,⟨Z1498,Z5751,Z1498,Z1498⟩,⟨Z2417,Z6751,Z2417,Z2417⟩⟩,⟨⟨Z335,Z3301,Z7410,Z335⟩,⟨Z1008,Z5084,Z1008,Z1008⟩,⟨Z1628,Z6110,Z1628,Z1628⟩,⟨Z2594,Z6835,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z550 91),Z3539,Z7521,(R u91 Z550 91)⟩,⟨Z1158,Z5330,Z1158,Z1158⟩,⟨(R u101 Z1987 101),Z6318,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u118 Z2784 118),Z7090,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u70 Z706 70),Z3830,Z7656,(R u70 Z706 70)⟩,⟨Z1326,Z5469,Z1326,Z1326⟩,⟨(R u108 Z2252 108),Z6502,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2917 57),Z7194,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u118 Z3204 118),Z7326,(R u1 Z99 1)⟩,⟨(R u65 Z875 65),(R Z4888 u8 8),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1516,Z5839,Z1516,Z1516⟩,⟨Z2449,Z6771,Z2449,Z2449⟩⟩,⟨⟨Z389,Z3323,Z7433,Z389⟩,⟨Z1040,Z5134,Z1040,Z1040⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z6162,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2648,Z6872,Z2648,Z2648⟩⟩,⟨⟨Z593,Z3596,Z7557,Z593⟩,⟨Z1194,Z5362,Z1194,Z1194⟩,⟨Z2055,Z6356,Z2055,Z2055⟩,⟨Z2824,Z7112,Z2824,Z2824⟩⟩,⟨⟨Z727,(R Z4735 u8 8),Z7684,Z727⟩,⟨(R u91 Z1382 91),Z5539,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),Z6594,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2945 121),Z7216,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3260,Z7351,(R Z162 u8 8)⟩,⟨Z913,Z4947,Z913,Z913⟩,⟨Z1540,Z5958,Z1540,Z1540⟩,⟨Z2475,Z6792,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z417 1),Z3390,Z7466,(R u1 Z417 1)⟩,⟨Z1077,Z5211,Z1077,Z1077⟩,⟨Z1818,Z6210,Z1818,Z1818⟩,⟨Z2664,Z7047,Z2664,Z2664⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3691,Z7586,(R (R Z642 u5 5) u45 45)⟩,⟨Z1219,Z5401,Z1219,Z1219⟩,⟨Z2117,Z6402,Z2117,Z2117⟩,⟨Z2857,Z7143,Z2857,Z2857⟩⟩,⟨⟨Z760,(R Z4785 u8 8),Z7722,Z760⟩,⟨(R u27 Z1401 27),Z5600,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z6657,Z2342,Z2342⟩,⟨(R u121 Z2980 121),Z7240,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3277,Z7387,(R Z191 u66 66)⟩,⟨(R u91 Z970 91),Z5057,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1585 91),Z5994,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2562 u34 34) u54 54),Z6813,(R (R Z2562 u34 34) u54 54),(R (R Z2562 u34 34) u54 54)⟩⟩,⟨⟨Z484,Z3470,Z7499,Z484⟩,⟨(R u118 Z1128 118),Z5313,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u98 Z1856 98),Z6270,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2694,Z7069,Z2694,Z2694⟩⟩,⟨⟨Z674,Z3756,Z7623,Z674⟩,⟨Z1244,Z5428,Z1244,Z1244⟩,⟨(R u108 (R u98 Z2158 98) 108),Z6462,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨(R u118 Z2888 118),Z7172,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z789,(R Z4803 u8 8),Z7787,Z789⟩,⟨Z1455,Z5659,Z1455,Z1455⟩,⟨(R Z2376 u102 102),Z6732,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u108 Z3098 108),Z7271,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3182 u54 54),Z7305,(R u1 Z15 1)⟩,⟨Z823,(R Z4847 u8 8),Z7839,Z823⟩,⟨Z1502,Z5775,Z1502,Z1502⟩,⟨Z2430,Z6756,Z2430,Z2430⟩⟩,⟨⟨(R Z348 u69 69),Z3306,Z7417,(R Z348 u69 69)⟩,⟨Z1025,Z5089,Z1025,Z1025⟩,⟨Z1642,Z6120,Z1642,Z1642⟩,⟨Z2616,Z6850,Z2616,Z2616⟩⟩,⟨⟨(R u91 Z558 91),Z3548,Z7535,(R u91 Z558 91)⟩,⟨Z1170,Z5335,Z1170,Z1170⟩,⟨(R u101 Z1997 101),Z6328,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u118 Z2792 118),Z7095,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z710,Z3859,Z7662,Z710⟩,⟨Z1347,Z5489,Z1347,Z1347⟩,⟨(R u108 Z2257 108),Z6514,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2932 121),Z7200,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3225,Z7334,(R u65 Z116 65)⟩,⟨Z888,(R Z4900 u8 8),Z888,Z888⟩,⟨Z1526,Z5849,Z1526,Z1526⟩,⟨(R u108 Z2462 108),Z6777,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u70 Z393 70),Z3341,Z7439,(R u70 Z393 70)⟩,⟨Z1044,Z5172,Z1044,Z1044⟩,⟨Z1765,Z6174,Z1765,Z1765⟩,⟨Z2652,Z6877,Z2652,Z2652⟩⟩,⟨⟨(R u108 Z604 108),Z3603,Z7567,(R u108 Z604 108)⟩,⟨Z1198,Z5370,Z1198,Z1198⟩,⟨(R Z2059 u102 102),Z6370,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨Z2834,Z7117,Z2834,Z2834⟩⟩,⟨⟨Z733,(R Z4744 u8 8),Z7700,Z733⟩,⟨(R u91 Z1387 91),Z5567,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),Z6606,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2950 57),Z7223,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3265,Z7365,(R Z166 u8 8)⟩,⟨Z924,Z4953,Z924,Z924⟩,⟨Z1545,Z5966,Z1545,Z1545⟩,⟨(R u108 Z2480 108),Z6797,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3417,Z7477,(R u65 Z441 65)⟩,⟨(R Z1092 u69 69),Z5219,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z1837,Z6220,Z1837,Z1837⟩,⟨Z2670,Z7052,Z2670,Z2670⟩⟩,⟨⟨Z647,Z3708,Z7600,Z647⟩,⟨(R Z1225 u8 8),Z5405,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2139 u34 34) u44 44),Z6419,(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,⟨Z2865,Z7148,Z2865,Z2865⟩⟩,⟨⟨Z766,(R Z4789 u8 8),Z7728,Z766⟩,⟨(R u91 Z1423 91),Z5606,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z6666,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7246,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),Z3281,Z7393,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102)⟩,⟨(R u91 Z979 91),Z5066,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1592 91),Z5999,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u118 (R u98 Z2573 98) 118),Z6818,(R u118 (R u98 Z2573 98) 118),(R u118 (R u98 Z2573 98) 118)⟩⟩,⟨⟨Z501,Z3488,Z7504,Z501⟩,⟨(R u70 Z1133 70),Z5317,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u98 Z1860 98),Z6286,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2699,Z7074,Z2699,Z2699⟩⟩,⟨⟨Z681,Z3793,Z7629,Z681⟩,⟨Z1249,Z5436,Z1249,Z1249⟩,⟨Z2162,Z6472,Z2162,Z2162⟩,⟨Z2895,Z7176,Z2895,Z2895⟩⟩,⟨⟨(R Z798 u8 8),(R Z4816 u8 8),Z7793,(R Z798 u8 8)⟩,⟨Z1469,Z5710,Z1469,Z1469⟩,⟨(R Z2381 u102 102),Z6736,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3112 57),Z7282,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3188,Z7311,(R u65 Z31 65)⟩,⟨(R u1 Z833 1),(R Z4856 u8 8),Z7848,(R u1 Z833 1)⟩,⟨Z1506,Z5783,Z1506,Z1506⟩,⟨Z2434,Z6762,Z2434,Z2434⟩⟩,⟨⟨(R u70 Z380 70),Z3312,Z7422,(R u70 Z380 70)⟩,⟨Z1031,Z5108,Z1031,Z1031⟩,⟨Z1651,Z6134,Z1651,Z1651⟩,⟨Z2636,Z6855,Z2636,Z2636⟩⟩,⟨⟨Z567,Z3570,Z7541,Z567⟩,⟨Z1182,Z5339,Z1182,Z1182⟩,⟨Z2009,Z6341,Z2009,Z2009⟩,⟨(R u118 (R Z2802 u102 102) 118),Z7101,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u70 Z714 70),Z3868,Z7673,(R u70 Z714 70)⟩,⟨Z1356,Z5504,Z1356,Z1356⟩,⟨(R u108 Z2263 108),Z6532,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2937 121),Z7206,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3239,Z7339,(R u65 Z126 65)⟩,⟨Z898,Z4908,Z898,Z898⟩,⟨Z1532,Z5853,Z1532,Z1532⟩,⟨(R u108 Z2466 108),Z6781,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z397,Z3355,Z7453,Z397⟩,⟨(R (R Z1065 u5 5) u53 53),Z5194,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6186,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2656,Z7037,Z2656,Z2656⟩⟩,⟨⟨Z608,Z3620,Z7573,Z608⟩,⟨Z1202,Z5376,Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z6382,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2842,Z7123,Z2842,Z2842⟩⟩,⟨⟨Z747,(R Z4756 u8 8),Z7706,Z747⟩,⟨(R u91 Z1391 91),Z5574,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z6614,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),Z7229,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z174,Z3269,Z7371,Z174⟩,⟨(R Z933 u66 66),Z4972,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1551,Z5974,Z1551,Z1551⟩,⟨(R u121 Z2516 121),Z6802,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z459,Z3441,Z7484,Z459⟩,⟨Z1096,Z5231,Z1096,Z1096⟩,⟨(R u98 Z1848 98),Z6238,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2676,Z7056,Z2676,Z2676⟩⟩,⟨⟨Z660,Z3724,Z7606,Z660⟩,⟨Z1232,Z5412,Z1232,Z1232⟩,⟨(R u108 (R u98 Z2145 98) 108),Z6434,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨Z2869,Z7159,Z2869,Z2869⟩⟩,⟨⟨Z772,(R Z4795 u8 8),Z7771,Z772⟩,⟨(R u91 Z1427 91),Z5613,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2359,Z6682,Z2359,Z2359⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7260,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z300,Z3288,Z7399,Z300⟩,⟨Z990,Z5075,Z990,Z990⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u118 (R u98 Z2579 98) 118),Z6824,(R u118 (R u98 Z2579 98) 118),(R u118 (R u98 Z2579 98) 118)⟩⟩,⟨⟨(R Z509 u66 66),Z3495,Z7510,(R Z509 u66 66)⟩,⟨(R u118 (R u70 Z1137 70) 118),Z5322,(R u118 (R u70 Z1137 70) 118),(R u118 (R u70 Z1137 70) 118)⟩,⟨(R u108 Z1864 108),Z6298,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u118 (R u101 Z2736 101) 118),Z7080,(R u118 (R u101 Z2736 101) 118),(R u118 (R u101 Z2736 101) 118)⟩⟩,⟨⟨Z690,Z3800,Z7637,Z690⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5443,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z6480,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u118 Z2899 118),Z7182,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4823 u8 8),Z7806,(R Z803 u8 8)⟩,⟨Z1482,Z5734,Z1482,Z1482⟩,⟨Z2392,Z6742,Z2392,Z2392⟩,⟨(R u121 Z3137 121),Z7288,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u118 Z3198 118),Z7318,(R u1 Z43 1)⟩,⟨(R u65 Z859 65),(R Z4876 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1511,Z5813,Z1511,Z1511⟩,⟨Z2439,Z6766,Z2439,Z2439⟩⟩,⟨⟨Z384,Z3316,Z7428,Z384⟩,⟨Z1036,Z5120,Z1036,Z1036⟩,⟨Z1657,Z6146,Z1657,Z1657⟩,⟨Z2644,Z6861,Z2644,Z2644⟩⟩,⟨⟨Z579,Z3577,Z7552,Z579⟩,⟨Z1188,Z5350,Z1188,Z1188⟩,⟨Z2044,Z6348,Z2044,Z2044⟩,⟨Z2806,Z7106,Z2806,Z2806⟩⟩,⟨⟨Z720,Z3881,Z7678,Z720⟩,⟨(R u91 Z1378 91),Z5517,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),Z6580,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2941 121),Z7211,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z139,Z3251,Z7345,Z139⟩,⟨Z906,Z4937,Z906,Z906⟩,⟨Z1536,Z5869,Z1536,Z1536⟩,⟨Z2470,Z6787,Z2470,Z2470⟩⟩,⟨⟨Z406,Z3384,Z7459,Z406⟩,⟨Z1069,Z5204,Z1069,Z1069⟩,⟨(R Z1813 u97 97),Z6201,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2660,Z7041,Z2660,Z2660⟩⟩,⟨⟨Z612,Z3649,Z7580,Z612⟩,⟨Z1210,Z5383,Z1210,Z1210⟩,⟨(R u121 Z2102 121),Z6388,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2853,Z7137,Z2853,Z2853⟩⟩,⟨⟨Z755,(R Z4770 u8 8),Z7711,Z755⟩,⟨(R u27 Z1395 27),Z5583,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z6626,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),Z7234,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨Z186,Z3273,Z7376,Z186⟩,⟨(R u27 Z954 27),Z5000,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1566 27),Z5982,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z6807,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z475,Z3447,Z7492,Z475⟩,⟨Z1122,Z5261,Z1122,Z1122⟩,⟨(R u108 Z1852 108),Z6250,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2686,Z7062,Z2686,Z2686⟩⟩,⟨⟨(R Z669 u69 69),Z3750,Z7611,(R Z669 u69 69)⟩,⟨Z1236,Z5420,Z1236,Z1236⟩,⟨(R u108 (R u98 Z2154 98) 108),Z6452,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨Z2879,Z7165,Z2879,Z2879⟩⟩,⟨⟨Z776,(R Z4799 u8 8),Z7782,Z776⟩,⟨Z1446,Z5648,Z1446,Z1446⟩,⟨Z2367,Z6694,Z2367,Z2367⟩,⟨(R Z3075 u44 44),Z7266,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3294,Z7405,(R (R Z326 u5 5) u39 39)⟩,⟨Z1001,Z5079,Z1001,Z1001⟩,⟨Z1620,Z6024,Z1620,Z1620⟩,⟨(R u118 (R u98 Z2584 98) 118),Z6830,(R u118 (R u98 Z2584 98) 118),(R u118 (R u98 Z2584 98) 118)⟩⟩,⟨⟨(R u27 Z522 27),Z3521,Z7516,(R u27 Z522 27)⟩,⟨(R u118 (R u70 Z1141 70) 118),Z5326,(R u118 (R u70 Z1141 70) 118),(R u118 (R u70 Z1141 70) 118)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6308,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨(R u101 Z2745 101),Z7084,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u70 Z702 70),Z3823,Z7642,(R u70 Z702 70)⟩,⟨Z1307,Z5461,Z1307,Z1307⟩,⟨(R u108 Z2205 108),Z6492,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2904,Z7188,Z2904,Z2904⟩⟩,⟨⟨Z811,(R Z4828 u8 8),Z7811,Z811⟩,⟨Z1493,Z5747,Z1493,Z1493⟩,⟨(R (R Z2406 u39 39) u45 45),Z6747,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u121 Z3144 121),Z7294,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3168,Z7301,(R u1 Z6 1)⟩,⟨Z818,(R Z4838 u8 8),Z7835,Z818⟩,⟨Z1499,Z5752,Z1499,Z1499⟩,⟨Z2420,Z6752,Z2420,Z2420⟩⟩,⟨⟨Z336,Z3302,Z7412,Z336⟩,⟨Z1009,Z5085,Z1009,Z1009⟩,⟨Z1629,Z6114,Z1629,Z1629⟩,⟨Z2600,Z6837,Z2600,Z2600⟩⟩,⟨⟨(R u91 Z554 91),Z3545,Z7531,(R u91 Z554 91)⟩,⟨Z1160,Z5331,Z1160,Z1160⟩,⟨(R u101 Z1988 101),Z6319,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u118 Z2786 118),Z7091,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z707,Z3835,Z7658,Z707⟩,⟨Z1327,Z5481,Z1327,Z1327⟩,⟨(R u108 Z2253 108),Z6503,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2929 57),Z7196,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3207,Z7328,(R u1 Z100 1)⟩,⟨Z878,(R Z4892 u8 8),Z878,Z878⟩,⟨Z1521,Z5843,Z1521,Z1521⟩,⟨Z2450,Z6773,Z2450,Z2450⟩⟩,⟨⟨(R u70 Z390 70),Z3325,Z7435,(R u70 Z390 70)⟩,⟨Z1041,Z5141,Z1041,Z1041⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z6164,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2649,Z6873,Z2649,Z2649⟩⟩,⟨⟨(R u108 Z595 108),Z3598,Z7559,(R u108 Z595 108)⟩,⟨Z1195,Z5363,Z1195,Z1195⟩,⟨Z2056,Z6358,Z2056,Z2056⟩,⟨(R (R Z2829 u39 39) u53 53),Z7113,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z728,(R Z4737 u8 8),Z7687,Z728⟩,⟨(R u91 Z1383 91),Z5545,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2273 108),Z6596,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,Z7218,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3262,Z7352,(R Z163 u8 8)⟩,⟨Z914,Z4949,Z914,Z914⟩,⟨Z1541,Z5960,Z1541,Z1541⟩,⟨Z2477,Z6793,Z2477,Z2477⟩⟩,⟨⟨(R u1 Z424 1),Z3412,Z7467,(R u1 Z424 1)⟩,⟨Z1079,Z5214,Z1079,Z1079⟩,⟨Z1824,Z6212,Z1824,Z1824⟩,⟨Z2665,Z7048,Z2665,Z2665⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3692,Z7587,(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1222 u8 8),Z5402,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2124,Z6406,Z2124,Z2124⟩,⟨Z2858,Z7144,Z2858,Z2858⟩⟩,⟨⟨Z761,(R Z4786 u8 8),Z7723,Z761⟩,⟨(R u27 Z1402 27),Z5601,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u38 Z2343 38),Z6658,(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨(R u121 Z2981 121),Z7242,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3278,Z7388,(R Z193 u66 66)⟩,⟨(R u91 Z971 91),Z5059,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1586 91),Z5996,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u54 54),Z6814,(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨Z485,Z3471,Z7500,Z485⟩,⟨(R u70 Z1129 70),Z5314,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u98 Z1857 98),Z6272,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2695,Z7070,Z2695,Z2695⟩⟩,⟨⟨Z675,Z3757,Z7625,Z675⟩,⟨Z1245,Z5431,Z1245,Z1245⟩,⟨(R u108 Z2159 108),Z6463,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u118 Z2889 118),Z7173,(R u118 Z2889 118),(R u118 Z2889 118)⟩⟩,⟨⟨Z790,(R Z4813 u8 8),Z7789,Z790⟩,⟨Z1456,Z5689,Z1456,Z1456⟩,⟨(R Z2377 u102 102),Z6733,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3100,Z7278,Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3183 u54 54),Z7306,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z826,(R Z4849 u8 8),Z7842,Z826⟩,⟨Z1503,Z5776,Z1503,Z1503⟩,⟨Z2431,Z6758,Z2431,Z2431⟩⟩,⟨⟨(R Z349 u69 69),Z3308,Z7418,(R Z349 u69 69)⟩,⟨Z1027,Z5102,Z1027,Z1027⟩,⟨Z1643,Z6122,Z1643,Z1643⟩,⟨Z2621,Z6851,Z2621,Z2621⟩⟩,⟨⟨Z560,Z3550,Z7537,Z560⟩,⟨Z1175,Z5336,Z1175,Z1175⟩,⟨(R u101 Z1998 101),Z6332,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u118 Z2794 118),Z7096,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u70 Z711 70),Z3860,Z7663,(R u70 Z711 70)⟩,⟨Z1352,Z5490,Z1352,Z1352⟩,⟨(R u108 Z2260 108),Z6516,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2933 121),Z7201,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3231,Z7335,(R u65 Z117 65)⟩,⟨Z892,(R Z4901 u8 8),Z892,Z892⟩,⟨Z1529,Z5850,Z1529,Z1529⟩,⟨Z2463,Z6778,Z2463,Z2463⟩⟩,⟨⟨(R u70 Z394 70),Z3351,Z7440,(R u70 Z394 70)⟩,⟨Z1047,Z5174,Z1047,Z1047⟩,⟨Z1773,Z6176,Z1773,Z1773⟩,⟨Z2653,Z6879,Z2653,Z2653⟩⟩,⟨⟨Z605,Z3613,Z7569,Z605⟩,⟨Z1199,Z5371,Z1199,Z1199⟩,⟨(R Z2060 u102 102),Z6372,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨Z2838,Z7119,Z2838,Z2838⟩⟩,⟨⟨Z738,(R Z4752 u8 8),Z7701,Z738⟩,⟨(R u91 Z1388 91),Z5568,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z6608,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2951 57),Z7225,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3266,Z7366,(R Z167 u8 8)⟩,⟨Z927,Z4954,Z927,Z927⟩,⟨Z1547,Z5968,Z1547,Z1547⟩,⟨Z2481,Z6798,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z443 65),Z3418,Z7478,(R u65 Z443 65)⟩,⟨(R Z1093 u69 69),Z5220,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u98 Z1845 98),Z6232,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2671,Z7053,Z2671,Z2671⟩⟩,⟨⟨Z648,Z3710,Z7601,Z648⟩,⟨(R Z1226 u8 8),Z5408,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2141 u34 34) u44 44),Z6420,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨Z2866,Z7150,Z2866,Z2866⟩⟩,⟨⟨Z768,(R Z4792 u8 8),Z7729,Z768⟩,⟨(R u91 Z1424 91),Z5607,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u38 Z2349 38),Z6668,(R u38 Z2349 38),(R u38 Z2349 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7247,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),Z3282,Z7394,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102)⟩,⟨(R u91 Z980 91),Z5069,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1596 91),Z6000,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u118 Z2574 118),Z6820,(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨Z504,Z3489,Z7506,Z504⟩,⟨(R u118 Z1134 118),Z5318,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u108 Z1861 108),Z6288,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u118 (R u101 Z2729 101) 118),Z7076,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨Z683,Z3794,Z7632,Z683⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5438,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u98 Z2163 98),Z6474,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u118 Z2896 118),Z7177,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4819 u8 8),Z7796,(R Z799 u8 8)⟩,⟨Z1473,Z5713,Z1473,Z1473⟩,⟨Z2382,Z6737,Z2382,Z2382⟩,⟨(R u57 Z3118 57),Z7283,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R u118 Z3192 118),Z7312,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u1 Z836 1),(R Z4857 u8 8),Z7851,(R u1 Z836 1)⟩,⟨Z1507,Z5784,Z1507,Z1507⟩,⟨Z2435,Z6763,Z2435,Z2435⟩⟩,⟨⟨(R u70 Z381 70),Z3313,Z7423,(R u70 Z381 70)⟩,⟨Z1032,Z5115,Z1032,Z1032⟩,⟨Z1653,Z6136,Z1653,Z1653⟩,⟨Z2639,Z6857,Z2639,Z2639⟩⟩,⟨⟨Z570,Z3572,Z7542,Z570⟩,⟨Z1184,Z5341,Z1184,Z1184⟩,⟨Z2011,Z6342,Z2011,Z2011⟩,⟨(R u118 (R Z2803 u102 102) 118),Z7102,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u70 Z715 70),Z3874,Z7674,(R u70 Z715 70)⟩,⟨Z1357,Z5505,Z1357,Z1357⟩,⟨(R u108 Z2264 108),Z6570,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2938 121),Z7207,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3240,Z7341,(R u65 Z127 65)⟩,⟨Z901,Z4912,Z901,Z901⟩,⟨Z1533,Z5854,Z1533,Z1533⟩,⟨(R u108 Z2467 108),Z6782,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z398,Z3357,Z7455,Z398⟩,⟨(R (R Z1066 u5 5) u53 53),Z5196,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1797,Z6188,Z1797,Z1797⟩,⟨Z2657,Z7038,Z2657,Z2657⟩⟩,⟨⟨(R u108 Z609 108),Z3642,Z7574,(R u108 Z609 108)⟩,⟨Z1203,Z5377,Z1203,Z1203⟩,⟨(R u121 Z2093 121),Z6385,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2847,Z7124,Z2847,Z2847⟩⟩,⟨⟨Z751,(R Z4757 u8 8),Z7707,Z751⟩,⟨(R u91 Z1392 91),Z5576,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z6616,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),Z7230,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨Z177,Z3270,Z7372,Z177⟩,⟨(R Z934 u66 66),Z4977,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1552,Z5976,Z1552,Z1552⟩,⟨(R u121 Z2519 121),Z6804,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z462,Z3443,Z7485,Z462⟩,⟨Z1097,Z5235,Z1097,Z1097⟩,⟨(R u108 Z1849 108),Z6242,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2677,Z7057,Z2677,Z2677⟩⟩,⟨⟨(R Z665 u69 69),Z3742,Z7607,(R Z665 u69 69)⟩,⟨Z1233,Z5413,Z1233,Z1233⟩,⟨(R u108 Z2147 108),Z6442,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2876,Z7161,Z2876,Z2876⟩⟩,⟨⟨Z773,(R Z4796 u8 8),Z7772,Z773⟩,⟨(R u91 Z1428 91),Z5614,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z6684,Z2361,Z2361⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7261,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3291,Z7400,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z992,Z5076,Z992,Z992⟩,⟨Z1609,Z6014,Z1609,Z1609⟩,⟨(R u118 Z2580 118),Z6825,(R u118 Z2580 118),(R u118 Z2580 118)⟩⟩,⟨⟨(R Z510 u66 66),Z3501,Z7511,(R Z510 u66 66)⟩,⟨(R u70 Z1138 70),Z5323,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u101 Z1895 101),Z6302,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2738 101),Z7081,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z698,Z3818,Z7638,Z698⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5447,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2197 108),Z6486,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u118 Z2900 118),Z7183,(R u118 Z2900 118),(R u118 Z2900 118)⟩⟩,⟨⟨Z805,(R Z4825 u8 8),Z7807,Z805⟩,⟨Z1483,Z5735,Z1483,Z1483⟩,⟨Z2401,Z6743,Z2401,Z2401⟩,⟨(R u121 Z3138 121),Z7289,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R u118 Z3199 118),Z7320,Z88⟩,⟨(R u65 Z862 65),(R Z4884 u8 8),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1512,Z5819,Z1512,Z1512⟩,⟨Z2443,Z6767,Z2443,Z2443⟩⟩,⟨⟨Z385,Z3317,Z7429,Z385⟩,⟨Z1037,Z5122,Z1037,Z1037⟩,⟨Z1658,Z6148,Z1658,Z1658⟩,⟨Z2645,Z6862,Z2645,Z2645⟩⟩,⟨⟨(R Z588 u44 44),Z3579,Z7553,(R Z588 u44 44)⟩,⟨Z1189,Z5352,Z1189,Z1189⟩,⟨Z2045,Z6350,Z2045,Z2045⟩,⟨Z2811,Z7107,Z2811,Z2811⟩⟩,⟨⟨Z724,Z3883,Z7680,Z724⟩,⟨(R u91 Z1379 91),Z5535,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2269 108),Z6584,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2942 121),Z7213,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z141,Z3257,Z7347,Z141⟩,⟨Z907,Z4938,Z907,Z907⟩,⟨Z1537,Z5870,Z1537,Z1537⟩,⟨Z2471,Z6788,Z2471,Z2471⟩⟩,⟨⟨(R u1 Z408 1),Z3385,Z7462,(R u1 Z408 1)⟩,⟨Z1070,Z5208,Z1070,Z1070⟩,⟨(R Z1814 u97 97),Z6202,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2661,Z7042,Z2661,Z2661⟩⟩,⟨⟨Z618,Z3651,Z7582,Z618⟩,⟨Z1212,Z5385,Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z6394,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2854,Z7139,Z2854,Z2854⟩⟩,⟨⟨Z757,(R Z4771 u8 8),Z7718,Z757⟩,⟨(R u27 Z1397 27),Z5591,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,Z6628,Z2325,Z2325⟩,⟨(R u121 Z2977 121),Z7236,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3274,Z7383,(R Z188 u66 66)⟩,⟨Z959,Z5017,Z959,Z959⟩,⟨(R u27 Z1570 27),Z5984,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2532 121),Z6809,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z480,Z3449,Z7493,Z480⟩,⟨(R u70 Z1124 70),Z5264,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u108 Z1853 108),Z6260,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2688,Z7064,Z2688,Z2688⟩⟩,⟨⟨(R Z670 u69 69),Z3752,Z7618,(R Z670 u69 69)⟩,⟨Z1237,Z5421,Z1237,Z1237⟩,⟨(R u108 Z2155 108),Z6458,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2881 u54 54),Z7166,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z777,(R Z4800 u8 8),Z7783,Z777⟩,⟨Z1447,Z5649,Z1447,Z1447⟩,⟨Z2368,Z6696,Z2368,Z2368⟩,⟨(R Z3076 u44 44),Z7267,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨Z331,Z3295,Z7406,Z331⟩,⟨Z1002,Z5081,Z1002,Z1002⟩,⟨Z1621,Z6026,Z1621,Z1621⟩,⟨(R u118 Z2585 118),Z6831,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R u27 Z531 27),Z3522,Z7517,(R u27 Z531 27)⟩,⟨Z1148,Z5327,Z1148,Z1148⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6314,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u101 Z2746 101),Z7086,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z703,Z3824,Z7652,Z703⟩,⟨Z1319,Z5462,Z1319,Z1319⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨Z2905,Z7190,Z2905,Z2905⟩⟩,⟨⟨Z812,(R Z4831 u8 8),Z7813,Z812⟩,⟨Z1494,Z5748,Z1494,Z1494⟩,⟨Z2411,Z6748,Z2411,Z2411⟩,⟨(R u121 Z3149 121),Z7295,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3174,Z7302,(R u1 Z9 1)⟩,⟨Z819,(R Z4839 u8 8),Z7836,Z819⟩,⟨Z1500,Z5770,Z1500,Z1500⟩,⟨Z2424,Z6753,Z2424,Z2424⟩⟩,⟨⟨Z343,Z3303,Z7414,Z343⟩,⟨Z1018,Z5086,Z1018,Z1018⟩,⟨Z1635,Z6116,Z1635,Z1635⟩,⟨Z2604,Z6838,Z2604,Z2604⟩⟩,⟨⟨(R u91 Z555 91),Z3546,Z7533,(R u91 Z555 91)⟩,⟨Z1162,Z5333,Z1162,Z1162⟩,⟨(R u101 Z1995 101),Z6320,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u118 Z2788 118),Z7093,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u70 Z708 70),Z3841,Z7659,(R u70 Z708 70)⟩,⟨Z1330,Z5487,Z1330,Z1330⟩,⟨(R u108 Z2255 108),Z6504,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2930 121),Z7197,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3211,Z7330,(R u1 Z101 1)⟩,⟨Z883,(R Z4898 u8 8),Z883,Z883⟩,⟨Z1524,Z5847,Z1524,Z1524⟩,⟨Z2451,Z6774,Z2451,Z2451⟩⟩,⟨⟨(R u70 Z391 70),Z3326,Z7436,(R u70 Z391 70)⟩,⟨Z1042,Z5144,Z1042,Z1042⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6166,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2650,Z6874,Z2650,Z2650⟩⟩,⟨⟨(R u108 Z598 108),Z3599,Z7562,(R u108 Z598 108)⟩,⟨Z1196,Z5366,Z1196,Z1196⟩,⟨Z2057,Z6366,Z2057,Z2057⟩,⟨(R (R Z2830 u39 39) u53 53),Z7114,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z729,(R Z4738 u8 8),Z7697,Z729⟩,⟨(R u91 Z1384 91),Z5546,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),Z6598,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2947 57),Z7219,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3263,Z7362,(R Z164 u8 8)⟩,⟨Z920,Z4951,Z920,Z920⟩,⟨Z1542,Z5962,Z1542,Z1542⟩,⟨(R u108 Z2478 108),Z6794,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3413,Z7474,(R u65 Z434 65)⟩,⟨(R Z1089 u69 69),Z5215,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z1825,Z6214,Z1825,Z1825⟩,⟨Z2666,Z7049,Z2666,Z2666⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3694,Z7597,(R (R Z644 u5 5) u45 45)⟩,⟨Z1223,Z5403,Z1223,Z1223⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z2859,Z7146,Z2859,Z2859⟩⟩,⟨⟨Z764,(R Z4787 u8 8),Z7725,Z764⟩,⟨(R u91 Z1421 91),Z5603,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2345,Z6659,Z2345,Z2345⟩,⟨(R u121 Z2982 121),Z7243,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3279,Z7390,(R u70 Z287 70)⟩,⟨(R u91 Z973 91),Z5060,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1590 91),Z5997,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u118 Z2568 118),Z6816,(R u118 Z2568 118),(R u118 Z2568 118)⟩⟩,⟨⟨Z491,Z3472,Z7501,Z491⟩,⟨(R u118 Z1130 118),Z5315,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u108 (R u98 Z1858 98) 108),Z6274,(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨Z2696,Z7071,Z2696,Z2696⟩⟩,⟨⟨Z677,Z3776,Z7626,Z677⟩,⟨Z1246,Z5432,Z1246,Z1246⟩,⟨(R u98 Z2160 98),Z6464,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2891,Z7174,Z2891,Z2891⟩⟩,⟨⟨Z793,(R Z4814 u8 8),Z7790,Z793⟩,⟨Z1461,Z5703,Z1461,Z1461⟩,⟨(R Z2379 u102 102),Z6734,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3105,Z7279,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3184 u54 54),Z7308,(R u65 Z25 65)⟩,⟨Z828,(R Z4852 u8 8),Z7844,Z828⟩,⟨Z1504,Z5779,Z1504,Z1504⟩,⟨Z2432,Z6759,Z2432,Z2432⟩⟩,⟨⟨(R Z350 u69 69),Z3310,Z7419,(R Z350 u69 69)⟩,⟨Z1028,Z5103,Z1028,Z1028⟩,⟨Z1646,Z6124,Z1646,Z1646⟩,⟨Z2626,Z6852,Z2626,Z2626⟩⟩,⟨⟨Z565,Z3564,Z7538,Z565⟩,⟨Z1176,Z5337,Z1176,Z1176⟩,⟨(R u101 Z1999 101),Z6334,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u118 Z2797 118),Z7098,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u70 Z712 70),Z3861,Z7665,(R u70 Z712 70)⟩,⟨Z1354,Z5493,Z1354,Z1354⟩,⟨(R u108 Z2261 108),Z6518,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2934 121),Z7203,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3233,Z7337,(R u65 Z118 65)⟩,⟨Z894,(R Z4902 u8 8),Z894,Z894⟩,⟨Z1530,Z5851,Z1530,Z1530⟩,⟨Z2464,Z6779,Z2464,Z2464⟩⟩,⟨⟨(R u70 Z395 70),Z3352,Z7442,(R u70 Z395 70)⟩,⟨Z1053,Z5175,Z1053,Z1053⟩,⟨(R (R Z1786 u33 33) u39 39),Z6180,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2654,Z6880,Z2654,Z2654⟩⟩,⟨⟨(R u108 Z606 108),Z3614,Z7570,(R u108 Z606 108)⟩,⟨Z1200,Z5372,Z1200,Z1200⟩,⟨(R Z2061 u102 102),Z6378,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨Z2839,Z7120,Z2839,Z2839⟩⟩,⟨⟨Z739,(R Z4754 u8 8),Z7703,Z739⟩,⟨(R u91 Z1389 91),Z5570,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z6610,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2952 57),Z7226,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z172,Z3267,Z7368,Z172⟩,⟨(R Z930 u66 66),Z4955,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1548,Z5970,Z1548,Z1548⟩,⟨Z2485,Z6800,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z450 65),Z3432,Z7479,(R u65 Z450 65)⟩,⟨(R Z1094 u69 69),Z5221,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u108 (R u98 Z1846 98) 108),Z6234,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨Z2673,Z7054,Z2673,Z2673⟩⟩,⟨⟨Z650,Z3715,Z7603,Z650⟩,⟨(R Z1227 u8 8),Z5409,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2143 u34 34) u44 44),Z6426,(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,⟨Z2867,Z7151,Z2867,Z2867⟩⟩,⟨⟨Z770,(R Z4793 u8 8),Z7732,Z770⟩,⟨(R u91 Z1425 91),Z5610,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2352 u45 45),Z6674,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7257,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z3283,Z7397,(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨(R u91 Z982 91),Z5073,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1597 91),Z6006,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2577 98),Z6821,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R Z506 u66 66),Z3491,Z7507,(R Z506 u66 66)⟩,⟨(R u70 Z1135 70),Z5320,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u108 Z1862 108),Z6294,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u118 (R u101 Z2732 101) 118),Z7077,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨Z684,Z3795,Z7634,Z684⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5439,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z6476,Z2170,Z2170⟩,⟨(R u118 Z2897 118),Z7179,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4821 u8 8),Z7803,(R Z801 u8 8)⟩,⟨Z1475,Z5732,Z1475,Z1475⟩,⟨Z2388,Z6739,Z2388,Z2388⟩,⟨(R u121 Z3132 121),Z7285,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u118 Z3193 118),Z7314,(R u1 Z37 1)⟩,⟨(R u1 Z842 1),(R Z4861 u8 8),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1509,Z5785,Z1509,Z1509⟩,⟨Z2437,Z6764,Z2437,Z2437⟩⟩,⟨⟨(R u70 Z382 70),Z3314,Z7425,(R u70 Z382 70)⟩,⟨Z1034,Z5116,Z1034,Z1034⟩,⟨Z1654,Z6138,Z1654,Z1654⟩,⟨Z2641,Z6858,Z2641,Z2641⟩⟩,⟨⟨Z576,Z3574,Z7544,Z576⟩,⟨Z1186,Z5342,Z1186,Z1186⟩,⟨Z2028,Z6343,Z2028,Z2028⟩,⟨(R u118 (R Z2804 u102 102) 118),Z7103,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z716,Z3875,Z7676,Z716⟩,⟨Z1358,Z5507,Z1358,Z1358⟩,⟨(R u108 Z2266 108),Z6572,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2939 121),Z7209,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3245,Z7342,(R u65 Z129 65)⟩,⟨Z904,Z4922,Z904,Z904⟩,⟨Z1534,Z5857,Z1534,Z1534⟩,⟨(R u108 Z2468 108),Z6784,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z399,Z3359,Z7456,Z399⟩,⟨(R (R Z1067 u5 5) u53 53),Z5198,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1801,Z6190,Z1801,Z1801⟩,⟨Z2658,Z7039,Z2658,Z2658⟩⟩,⟨⟨(R u108 Z610 108),Z3644,Z7577,(R u108 Z610 108)⟩,⟨Z1206,Z5378,Z1206,Z1206⟩,⟨(R u121 Z2096 121),Z6386,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,Z7126,Z2850,Z2850⟩⟩,⟨⟨Z752,(R Z4768 u8 8),Z7708,Z752⟩,⟨(R u91 Z1393 91),Z5577,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z6622,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),Z7232,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z184,Z3271,Z7373,Z184⟩,⟨(R Z935 u66 66),Z4979,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u27 Z1559 27),Z5978,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),Z6805,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z463,Z3445,Z7488,Z463⟩,⟨Z1100,Z5236,Z1100,Z1100⟩,⟨Z1850,Z6246,Z1850,Z1850⟩,⟨Z2679,Z7059,Z2679,Z2679⟩⟩,⟨⟨(R Z666 u69 69),Z3743,Z7608,(R Z666 u69 69)⟩,⟨Z1234,Z5414,Z1234,Z1234⟩,⟨(R u98 Z2148 98),Z6446,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2877,Z7162,Z2877,Z2877⟩⟩,⟨⟨Z774,(R Z4797 u8 8),Z7774,Z774⟩,⟨(R u91 Z1429 91),Z5634,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z6686,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7263,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3292,Z7402,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z999,Z5077,Z999,Z999⟩,⟨Z1614,Z6016,Z1614,Z1614⟩,⟨(R u98 Z2581 98),Z6827,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨(R Z511 u66 66),Z3517,Z7513,(R Z511 u66 66)⟩,⟨(R u118 Z1139 118),Z5324,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 Z1896 101),Z6304,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2740 101),Z7082,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u70 Z699 70),Z3820,Z7639,(R u70 Z699 70)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5452,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2198 108),Z6488,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u118 Z2901 118),Z7186,(R u118 Z2901 118),(R u118 Z2901 118)⟩⟩,⟨⟨Z807,(R Z4826 u8 8),Z7808,Z807⟩,⟨Z1487,Z5736,Z1487,Z1487⟩,⟨(R (R Z2403 u39 39) u45 45),Z6744,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 Z3142 121),Z7292,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u118 Z3201 118),Z7321,(R u1 Z89 1)⟩,⟨(R u65 Z866 65),(R Z4885 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1513,Z5834,Z1513,Z1513⟩,⟨Z2444,Z6768,Z2444,Z2444⟩⟩,⟨⟨Z386,Z3319,Z7430,Z386⟩,⟨Z1038,Z5123,Z1038,Z1038⟩,⟨(R u98 Z1752 98),Z6154,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2646,Z6869,Z2646,Z2646⟩⟩,⟨⟨(R Z589 u44 44),Z3589,Z7555,(R Z589 u44 44)⟩,⟨Z1190,Z5356,Z1190,Z1190⟩,⟨Z2047,Z6352,Z2047,Z2047⟩,⟨Z2813,Z7109,Z2813,Z2813⟩⟩,⟨⟨Z725,Z3886,Z7681,Z725⟩,⟨(R u91 Z1380 91),Z5536,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2270 108),Z6586,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2943 121),Z7214,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨Z149,Z3258,Z7348,Z149⟩,⟨Z908,Z4939,Z908,Z908⟩,⟨Z1538,Z5871,Z1538,Z1538⟩,⟨(R u108 Z2473 108),Z6789,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u1 Z411 1),Z3386,Z7463,(R u1 Z411 1)⟩,⟨Z1072,Z5209,Z1072,Z1072⟩,⟨(R Z1815 u97 97),Z6203,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2662,Z7044,Z2662,Z2662⟩⟩,⟨⟨(R Z639 u5 5),Z3689,Z7583,(R Z639 u5 5)⟩,⟨Z1214,Z5388,Z1214,Z1214⟩,⟨(R u121 Z2109 121),Z6396,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2855,Z7140,Z2855,Z2855⟩⟩,⟨⟨Z758,(R Z4772 u8 8),Z7719,Z758⟩,⟨(R u27 Z1398 27),Z5593,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,Z6654,Z2329,Z2329⟩,⟨(R u121 Z2978 121),Z7237,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3275,Z7384,(R Z189 u66 66)⟩,⟨(R u91 Z964 91),Z5038,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1580 91),Z5986,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2537 u97 97),Z6810,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z481,Z3463,Z7495,Z481⟩,⟨(R u118 Z1125 118),Z5294,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1854,Z6262,Z1854,Z1854⟩,⟨Z2691,Z7066,Z2691,Z2691⟩⟩,⟨⟨Z671,Z3754,Z7619,Z671⟩,⟨Z1238,Z5424,Z1238,Z1238⟩,⟨(R u108 Z2156 108),Z6460,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u118 Z2886 118),Z7168,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z783,(R Z4801 u8 8),Z7785,Z783⟩,⟨Z1449,Z5656,Z1449,Z1449⟩,⟨Z2371,Z6698,Z2371,Z2371⟩,⟨(R u108 Z3095 108),Z7268,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨Z332,Z3299,Z7407,Z332⟩,⟨Z1003,Z5082,Z1003,Z1003⟩,⟨Z1622,Z6102,Z1622,Z1622⟩,⟨(R u118 (R u98 Z2586 98) 118),Z6833,(R u118 (R u98 Z2586 98) 118),(R u118 (R u98 Z2586 98) 118)⟩⟩,⟨⟨(R u91 Z544 91),Z3524,Z7518,(R u91 Z544 91)⟩,⟨Z1151,Z5328,Z1151,Z1151⟩,⟨(R u101 Z1985 101),Z6316,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u118 Z2780 118),Z7087,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z704,Z3825,Z7654,Z704⟩,⟨Z1321,Z5463,Z1321,Z1321⟩,⟨(R u108 Z2250 108),Z6500,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2910,Z7191,Z2910,Z2910⟩⟩,⟨⟨Z814,(R Z4833 u8 8),Z7814,Z814⟩,⟨Z1495,Z5749,Z1495,Z1495⟩,⟨Z2415,Z6749,Z2415,Z2415⟩,⟨(R u121 Z3150 121),Z7296,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42760 ok42760)
