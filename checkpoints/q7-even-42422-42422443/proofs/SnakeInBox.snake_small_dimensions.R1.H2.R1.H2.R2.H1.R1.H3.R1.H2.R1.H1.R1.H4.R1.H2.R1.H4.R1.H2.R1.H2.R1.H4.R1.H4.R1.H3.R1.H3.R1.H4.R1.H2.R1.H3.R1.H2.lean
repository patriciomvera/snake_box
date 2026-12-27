import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s10208 : Store4 := (node (node (node (node (node (lf 155659) (lf 729169) (lf 981896877006602316) (lf 155659)) (node (lf 1302559) (lf 1007707) (lf 7674692308155511570480) (lf 1302559)) (node (lf 12953526453) (lf 3457357) (lf 12953526453) (lf 12953526453)) (node (lf 100344827939109294114947140) (lf 981871588239163422) (lf 100344827939109294114947140) (lf 100344827939109294114947140))) (node (node (lf 2885787659) (lf 66528037642341) (lf 116556286525524) (lf 2885787659)) (node (lf 3825606697) (lf 1024065) (lf 3825606697) (lf 3825606697)) (node (lf 68723570860077) (lf 3514795) (lf 68723570860077) (lf 68723570860077)) (node (lf 1744981) (lf 94566456410156) (lf 1744981) (lf 1744981))) (node (node (lf 14027071633) (lf 8389501005) (lf 8053981286) (lf 14027071633)) (node (lf 1417261) (lf 3293453) (lf 1417261) (lf 1417261)) (node (lf 16980091053) (lf 3408249) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 98964502921268) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 5972893717) (lf 7583965233) (lf 8191093040436098662420) (lf 5972893717)) (node (lf 3959857203) (lf 3260721) (lf 3959857203) (lf 3959857203)) (node (lf 869299194305052832) (lf 116556688949255) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16980353237) (lf 102262635364410) (lf 16980353237) (lf 16980353237)))) (node (node (node (lf 303109) (lf 811075) (lf 112158240014412) (lf 303109)) (node (lf 7010483411371519295630) (lf 16980476092) (lf 8560172059089269456956) (lf 7010483411371519295630)) (node (lf 34638710399003) (lf 3473749) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609439694991) (lf 86869875294238) (lf 122609439694991) (lf 122609439694991))) (node (node (lf 9887797105876965343236) (lf 892971) (lf 119854284357718) (lf 9887797105876965343236)) (node (lf 12416524453) (lf 925761) (lf 12416524453) (lf 12416524453)) (node (lf 106115557187757) (lf 3457381) (lf 106115557187757) (lf 106115557187757)) (node (lf 102762974726248130400632852) (lf 1026915281496997932) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1812127763) (lf 16980484301) (lf 8456700016) (lf 1812127763)) (node (lf 8707709976289488486540) (lf 3195157) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 11732696719620923834398) (lf 3375485) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 104576584816600607743361050) (lf 98964503199796) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 50031738707979) (lf 8121131109) (lf 7674566195271317061658) (lf 50031738707979)) (node (lf 33538661834789) (lf 3522869) (lf 33538661834789) (lf 33538661834789)) (node (lf 55530505150531) (lf 9060728944) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523604059) (lf 918839885556187200) (lf 8523604059) (lf 8523604059)))) (node (node (node (lf 122887) (lf 57731139018789) (lf 113258154295374) (lf 122887)) (node (lf 87650737709102135901454371) (lf 14093884496544365527102) (lf 8191327260602071187536) (lf 87650737709102135901454371)) (node (lf 104466222637226) (lf 3424599) (lf 104466222637226) (lf 104466222637226)) (node (lf 14027440332) (lf 837764097147093036) (lf 14027440332) (lf 14027440332))) (node (node (lf 1140973581) (lf 1941675) (lf 1026940569861783642) (lf 1140973581)) (node (lf 3959791659) (lf 3514795) (lf 3959791659) (lf 3959791659)) (node (lf 12685107373) (lf 3457387) (lf 12685107373) (lf 12685107373)) (node (lf 12617996333166656897046) (lf 918829989012013102) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 10182836929063844724740) (lf 7584210991) (lf 7969633027961332547596) (lf 10182836929063844724740)) (node (lf 1450033) (lf 3162395) (lf 1450033) (lf 1450033)) (node (lf 106115691307167) (lf 3506557) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241869901) (lf 918836587021303866) (lf 6241869901) (lf 6241869901))) (node (node (lf 8043618172539877081226) (lf 8389566549) (lf 7231970441589584003104) (lf 8043618172539877081226)) (node (lf 93091568025198314593337380) (lf 3506491) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1026937276964839556) (lf 774706005379743774) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 52232909938719) (lf 105561170247744) (lf 52232909938719) (lf 52232909938719)))) (node (node (node (lf 79791760605869320014184452) (lf 61029942616135) (lf 981901275053113428) (lf 79791760605869320014184452)) (node (lf 55528894341157) (lf 1040449) (lf 55528894341157) (lf 55528894341157)) (node (lf 104466155389082) (lf 3473755) (lf 104466155389082) (lf 104466155389082)) (node (lf 6107603027) (lf 954857684774584364) (lf 6107603027) (lf 6107603027))) (node (node (lf 5435957261) (lf 7584194637) (lf 125352379547748) (lf 5435957261)) (node (lf 11745468587) (lf 3178765) (lf 11745468587) (lf 11745468587)) (node (lf 139101174472885) (lf 3359091) (lf 139101174472885) (lf 139101174472885)) (node (lf 8120901717) (lf 864790092957876276) (lf 8120901717) (lf 8120901717))) (node (node (lf 1677910037) (lf 62129856913489) (lf 8191327223218675843084) (lf 1677910037)) (node (lf 35737416605713) (lf 3375405) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738356228145) (lf 94566456066055) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 102262098280506) (lf 6241820749) (lf 6241820749))) (node (node (lf 14832378005) (lf 7852433461) (lf 6936768495413189017636) (lf 14832378005)) (node (lf 103366442524820) (lf 3359043) (lf 103366442524820) (lf 103366442524820)) (node (lf 6107537483) (lf 918821193858514974) (lf 6107537483) (lf 6107537483)) (node (lf 6376071249) (lf 1135012667670364224) (lf 6376071249) (lf 6376071249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 729121) (lf 981896877409255500) (lf 77978150488493595035746308)) (node (lf 18144022454295) (lf 1007675) (lf 8560136023695180660784) (lf 18144022454295)) (node (lf 12953526441) (lf 3490125) (lf 12953526441) (lf 12953526441)) (node (lf 100344827939107644646129676) (lf 1026907584512950302) (lf 100344827939107644646129676) (lf 100344827939107644646129676))) (node (node (lf 10403045515) (lf 62129454227529) (lf 116556689178708) (lf 10403045515)) (node (lf 7046832169) (lf 991345) (lf 7046832169) (lf 7046832169)) (node (lf 35738221977645) (lf 3375461) (lf 35738221977645) (lf 35738221977645)) (node (lf 51132995510293) (lf 981879284820557868) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 1543675923) (lf 8389500973) (lf 8456634470) (lf 1543675923)) (node (lf 90673421238059478307651620) (lf 3162383) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1564735) (lf 3449251) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 1026919679543509044) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1269787) (lf 958547) (lf 8191201126827155750932) (lf 1269787)) (node (lf 3557187603) (lf 3375413) (lf 3557187603) (lf 3557187603)) (node (lf 869298094524989600) (lf 8456634373) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16980353229) (lf 102263038017594) (lf 16980353229) (lf 16980353229)))) (node (node (node (lf 565253) (lf 811043) (lf 112158642667596) (lf 565253)) (node (lf 8191210140627843104918) (lf 16980345020) (lf 8560226102284798001212) (lf 8191210140627843104918)) (node (lf 94905178124558541550665770) (lf 3490133) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 131406606491791) (lf 1134993975972691998) (lf 131406606491791) (lf 131406606491791))) (node (node (lf 13758734477) (lf 614443) (lf 8053981270) (lf 13758734477)) (node (lf 15637749925) (lf 3162371) (lf 15637749925) (lf 15637749925)) (node (lf 12953559227) (lf 3506533) (lf 12953559227) (lf 12953559227)) (node (lf 102762974726246480931749908) (lf 94566456623148) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 10403111059) (lf 16980484269) (lf 138546921832560) (lf 10403111059)) (node (lf 61027123601455) (lf 3277077) (lf 61027123601455) (lf 61027123601455)) (node (lf 12953575611) (lf 3416479) (lf 12953575611) (lf 12953575611)) (node (lf 120960977551514) (lf 1135006070600597556) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 10404224882845061103626) (lf 8121131093) (lf 7969714100451206758426) (lf 10404224882845061103626)) (node (lf 33538661834773) (lf 3359035) (lf 33538661834773) (lf 33538661834773)) (node (lf 55530505183301) (lf 8926511224) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376087583) (lf 954868681635692608) (lf 6376087583) (lf 6376087583)))) (node (node (node (lf 188423) (lf 107598678076773038304280644) (lf 116555749441620) (lf 188423)) (node (lf 1351717) (lf 1040509) (lf 1351717) (lf 1351717)) (node (lf 104466222637210) (lf 3359067) (lf 104466222637210) (lf 104466222637210)) (node (lf 114912791199888) (lf 864785694911365164) (lf 114912791199888) (lf 114912791199888))) (node (node (lf 2214731791) (lf 130857723052202) (lf 119854821408858) (lf 2214731791)) (node (lf 3959808043) (lf 3383707) (lf 3959808043) (lf 3959808043)) (node (lf 139100906021037) (lf 3506539) (lf 139100906021037) (lf 139100906021037)) (node (lf 5973401685) (lf 954858786970566702) (lf 5973401685) (lf 5973401685))) (node (node (lf 10182981044251920580612) (lf 8523735143) (lf 7969714092754625363980) (lf 10182981044251920580612)) (node (lf 35737416622125) (lf 3178785) (lf 35737416622125) (lf 35737416622125)) (node (lf 12819325103) (lf 3383707) (lf 12819325103) (lf 12819325103)) (node (lf 51133398294605) (lf 954865383100809274) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 14832328853) (lf 8389566517) (lf 7969840204539308245024) (lf 14832328853)) (node (lf 93091568025198314593337364) (lf 3522875) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 98531217821735768226848774) (lf 810734802398773278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 52232909873183) (lf 1135012667536048192) (lf 52232909873183) (lf 52232909873183)))) (node (node (node (lf 756688309946728580) (lf 61029942616103) (lf 981901275455766612) (lf 756688309946728580)) (node (lf 8412526040113556504708) (lf 8389599345) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222026805) (lf 3490139) (lf 35738222026805) (lf 35738222026805)) (node (lf 6107619411) (lf 954857687056285740) (lf 6107619411) (lf 6107619411))) (node (node (lf 3288604689) (lf 8389501029) (lf 125352782200932) (lf 3288604689)) (node (lf 12550774955) (lf 3195149) (lf 12550774955) (lf 12550774955)) (node (lf 12953559213) (lf 3424627) (lf 12953559213) (lf 12953559213)) (node (lf 1777876) (lf 918833288486420532) (lf 1777876) (lf 1777876))) (node (node (lf 2214797335) (lf 7584210993) (lf 7969660050658608447502) (lf 2214797335)) (node (lf 91882494649641645491159056) (lf 3440941) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 106115557105825) (lf 112158642372613) (lf 106115557105825) (lf 106115557105825)) (node (lf 68725718556749) (lf 981886980865081402) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 14832377997) (lf 13872496542763149099064) (lf 7231970443788607258660) (lf 14832377997)) (node (lf 103366241058964) (lf 3227975) (lf 103366241058964) (lf 103366241058964)) (node (lf 6107521035) (lf 954849990474891294) (lf 6107521035) (lf 6107521035)) (node (lf 778329) (lf 954875278705459276) (lf 778329) (lf 778329))))) (node (node (node (node (lf 106501) (lf 663585) (lf 1026932873683042380) (lf 106501)) (node (lf 87421577519247) (lf 114852565098911132447113276) (lf 7969930285327948841008) (lf 87421577519247)) (node (lf 12953526425) (lf 3375445) (lf 12953526425) (lf 12953526425)) (node (lf 1695823) (lf 1026907584915603486) (lf 1695823) (lf 1695823))) (node (node (lf 1155085) (lf 62129454227497) (lf 116556689244244) (lf 1155085)) (node (lf 7046897705) (lf 8121098305) (lf 7046897705) (lf 7046897705)) (node (lf 68723839311925) (lf 3391845) (lf 68723839311925) (lf 68723839311925)) (node (lf 102762974726248130400632900) (lf 981879285223211052) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 1812111379) (lf 7315497005) (lf 138546921832550) (lf 1812111379)) (node (lf 90673421238057828838834188) (lf 3211535) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 34638576082975) (lf 3187075) (lf 34638576082975) (lf 34638576082975)) (node (lf 104576584825608357357961242) (lf 98964100481076) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 50031738740763) (lf 679987) (lf 8191327227616722354196) (lf 50031738740763)) (node (lf 1482805) (lf 3424565) (lf 1482805) (lf 1482805)) (node (lf 97322144410151951708749891) (lf 8926511216) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1135028616763703500) (lf 102263038083130) (lf 1135028616763703500) (lf 1135028616763703500)))) (node (node (node (lf 1351813) (lf 1876069) (lf 112158642733132) (lf 1351813)) (node (lf 10625612834976808763408) (lf 139104060407996) (lf 8191327249606954909756) (lf 10625612834976808763408)) (node (lf 94905178115550791936065562) (lf 3539285) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5436465229) (lf 783720901618548780) (lf 5436465229) (lf 5436465229))) (node (node (lf 81605370651179753903570950) (lf 109412288176133264657432618) (lf 8456634454) (lf 81605370651179753903570950)) (node (lf 1400875) (lf 3227907) (lf 1400875) (lf 1400875)) (node (lf 139101174472891) (lf 3539301) (lf 139101174472891) (lf 139101174472891)) (node (lf 102762974726248130400518164) (lf 94566456688684) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 1220629) (lf 15906480301) (lf 138546921832568) (lf 1220629)) (node (lf 61027123585063) (lf 3162391) (lf 61027123585063) (lf 61027123585063)) (node (lf 106115691405471) (lf 3441021) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 918836586081779770) (lf 1810525) (lf 1810525))) (node (node (lf 12550660251) (lf 8121131061) (lf 7969930273233320935450) (lf 12550660251)) (node (lf 29140480991253) (lf 3440955) (lf 29140480991253) (lf 29140480991253)) (node (lf 55531042054213) (lf 9060728952) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523604055) (lf 954868682575216704) (lf 8523604055) (lf 8523604055)))) (node (node (node (lf 319495) (lf 107598678076773038304280612) (lf 116556688965716) (lf 319495)) (node (lf 55528894275619) (lf 1040505) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295844155546) (lf 3391835) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14027423888) (lf 918828890037256236) (lf 14027423888) (lf 14027423888))) (node (node (lf 2214731789) (lf 1941613) (lf 119855224062042) (lf 2214731789)) (node (lf 3959775267) (lf 3211529) (lf 3959775267) (lf 3959775267)) (node (lf 16980091067) (lf 3285391) (lf 16980091067) (lf 16980091067)) (node (lf 66526426882133) (lf 1135002772065714222) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1237015) (lf 8523735087) (lf 7231970430594467725324) (lf 1237015)) (node (lf 62125695688749) (lf 3359011) (lf 62125695688749) (lf 62125695688749)) (node (lf 12819325087) (lf 3506559) (lf 12819325087) (lf 12819325087)) (node (lf 68725718605909) (lf 954865383637680186) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 14832328845) (lf 7852564565) (lf 7969849211738563002400) (lf 14832328845)) (node (lf 93091568025196665124454420) (lf 3309887) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7047094345) (lf 837756400163045406) (lf 7047094345) (lf 7047094345)) (node (lf 14967062734) (lf 105561572900928) (lf 14967062734) (lf 14967062734)))) (node (node (node (lf 1006739467) (lf 62129454243941) (lf 1026937271326900308) (lf 1006739467)) (node (lf 8412526040113757855876) (lf 1024121) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 33539064504365) (lf 3539291) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107586627) (lf 954857687458938924) (lf 6107586627) (lf 6107586627))) (node (node (lf 5436088337) (lf 7315693645) (lf 125352782266468) (lf 5436088337)) (node (lf 12550791339) (lf 3244301) (lf 12550791339) (lf 12550791339)) (node (lf 16980123837) (lf 3506547) (lf 16980123837) (lf 16980123837)) (node (lf 1794139) (lf 8412670159695316156468) (lf 1794139) (lf 1794139))) (node (node (lf 2214797333) (lf 7584161873) (lf 7969714093854136991758) (lf 2214797333)) (node (lf 106114751783085) (lf 3457325) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115288670369) (lf 112158642372615) (lf 106115288670369) (lf 106115288670369)) (node (lf 139103053766869) (lf 981886981401952314) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 846764701211852940) (lf 1024123) (lf 8117414159328276348964) (lf 846764701211852940)) (node (lf 35737953542169) (lf 3375437) (lf 35737953542169) (lf 35737953542169)) (node (lf 1679437) (lf 954849990877544478) (lf 1679437) (lf 1679437)) (node (lf 6376071201) (lf 954875279242330188) (lf 6376071201) (lf 6376071201))))) (node (node (node (node (lf 172037) (lf 827491) (lf 112158642585676) (lf 172037)) (node (lf 122606218076303) (lf 16980476124) (lf 8117450201319434911804) (lf 122606218076303)) (node (lf 1531963) (lf 3424597) (lf 1531963) (lf 1531963)) (node (lf 122609573945487) (lf 86869875228702) (lf 122609573945487) (lf 122609573945487))) (node (node (lf 9887652990688889487364) (lf 1908964) (lf 1135023662786642004) (lf 9887652990688889487364)) (node (lf 11879653541) (lf 991297) (lf 11879653541) (lf 11879653541)) (node (lf 68723570810925) (lf 3424613) (lf 68723570810925) (lf 68723570810925)) (node (lf 102762089264516544363790356) (lf 1026915280557473836) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 5570207763) (lf 16980484325) (lf 138546787582064) (lf 5570207763)) (node (lf 97318390292621) (lf 3178773) (lf 97318390292621) (lf 97318390292621)) (node (lf 69823216705583) (lf 3219847) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357895706) (lf 98964503134260) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 50031738707987) (lf 13651140117477859147826) (lf 8191327228716233981974) (lf 50031738707987)) (node (lf 31339638579221) (lf 3473717) (lf 31339638579221) (lf 31339638579221)) (node (lf 1613893) (lf 8456634375) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1135009369135480890) (lf 6376087639) (lf 6376087639)))) (node (node (node (lf 1613957) (lf 59930430971941) (lf 1135019264740130892) (lf 1613957)) (node (lf 12953329823) (lf 139104060407996) (lf 8191327250706466537534) (lf 12953329823)) (node (lf 94905178124557991190806554) (lf 3408215) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7583965261) (lf 810742499382820908) (lf 7583965261) (lf 7583965261))) (node (node (lf 113811198828687) (lf 1941707) (lf 138546921832534) (lf 113811198828687)) (node (lf 3154485291) (lf 3260675) (lf 3154485291) (lf 3154485291)) (node (lf 139100906021045) (lf 3359083) (lf 139100906021045) (lf 139100906021045)) (node (lf 120960574849172) (lf 1135001672554086444) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 46732801155093) (lf 8523751535) (lf 999917871176597592) (lf 46732801155093)) (node (lf 8781505959783715651726) (lf 3211543) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12953575583) (lf 3473789) (lf 12953575583) (lf 12953575583)) (node (lf 6241869909) (lf 918836586618650682) (lf 6241869909) (lf 6241869909))) (node (node (lf 14698373275) (lf 8389566565) (lf 8191327230915257237530) (lf 14698373275)) (node (lf 33538661720085) (lf 3473723) (lf 33538661720085) (lf 33538661720085)) (node (lf 55531042086981) (lf 138546921832455) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523603999) (lf 981890279399964736) (lf 8523603999) (lf 8523603999)))) (node (node (node (lf 581639) (lf 107598678076771388835266596) (lf 981901274516242516) (lf 581639)) (node (lf 55528894308389) (lf 1040497) (lf 55528894308389) (lf 55528894308389)) (node (lf 103366643761306) (lf 3440987) (lf 103366643761306) (lf 103366643761306)) (node (lf 5839167571) (lf 918828890439909420) (lf 5839167571) (lf 5839167571))) (node (node (lf 3288473613) (lf 7584194661) (lf 119855224127578) (lf 3288473613)) (node (lf 3959775243) (lf 3227913) (lf 3959775243) (lf 3959775243)) (node (lf 12953559221) (lf 3482023) (lf 12953559221) (lf 12953559221)) (node (lf 8120901719) (lf 837768495193604148) (lf 8120901719) (lf 8120901719))) (node (node (lf 10256524826167014998022) (lf 16040714415) (lf 7969930265536739541004) (lf 10256524826167014998022)) (node (lf 35737416605737) (lf 3162407) (lf 35737416605737) (lf 35737416605737)) (node (lf 1581121) (lf 94566456066053) (lf 1581121) (lf 1581121)) (node (lf 68725718605901) (lf 954865384040333370) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 12684894357) (lf 7852564533) (lf 8191327234213792120864) (lf 12684894357)) (node (lf 103366442524836) (lf 3547567) (lf 103366442524836) (lf 103366442524836)) (node (lf 7047159881) (lf 918821193455861790) (lf 7047159881) (lf 7047159881)) (node (lf 14967062686) (lf 105561572966464) (lf 14967062686) (lf 14967062686)))) (node (node (node (lf 1812045835) (lf 66527500755045) (lf 1026937271729553492) (lf 1812045835)) (node (lf 10847144907794660253702) (lf 1024113) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 68723570860085) (lf 3318163) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107586579) (lf 94566053756972) (lf 6107586579) (lf 6107586579))) (node (node (lf 14026940559) (lf 7315693613) (lf 1135032458879664228) (lf 14026940559)) (node (lf 12550758563) (lf 3260685) (lf 12550758563) (lf 12550758563)) (node (lf 16980091061) (lf 3252619) (lf 16980091061) (lf 16980091061)) (node (lf 52233044189267) (lf 954862085505450036) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 3825410069) (lf 7584161841) (lf 8191327224318187470862) (lf 3825410069)) (node (lf 106114751766673) (lf 3522861) (lf 106114751766673) (lf 106114751766673)) (node (lf 869299194305118368) (lf 116556688949253) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980353243) (lf 1026922977675739194) (lf 16980353243) (lf 16980353243))) (node (node (lf 990895282450497676) (lf 1040507) (lf 8191201135623248773156) (lf 990895282450497676)) (node (lf 66524816023605) (lf 3440973) (lf 66524816023605) (lf 66524816023605)) (node (lf 51132458688525) (lf 86869472362526) (lf 51132458688525) (lf 51132458688525)) (node (lf 778321) (lf 954875279644983372) (lf 778321) (lf 778321))))))
set_option maxRecDepth 524288 in
private def p10208 : Prog := (q (q (ReplayFast.packedGroup 6 0xc52011c04b004601c218fc1df063d015e140805703360cd224ac1e102950cce11f8494862b09d4199417384ea05ca0a2c23f02890a9e11f8145013212ca147c1e10491095e14a82a3054e0fd2124c24b051d033e12480ce82a304f425240dd823a0eba05cc139051500be017815101ba095c05c4267840e05bc133430f862a0c3a085c10b095a085a109c13b03be084a0cac13d0329093614d824c845b08fc1164329893612e218ec099028a0ca407a42f981c202c404c810d096a03d20dac26b032e06d413f831c851b04d417c421384960a320e1c1a90426070a253c2eb064504fe09f828a851304fc1444495843e0512089c1370202057a037c06f0225100e175834285e7092c0a082f285f3077c14542f383be0a3202cc2b100a1010e179833c8027010c02c801285ab066417c41b1832e06c20edc1db03aa100a091c1d50679009e0ea81228027009c009425982de09d4103817903a608e41a3830105aa05cc12c818084cf0694172826685cf074c24a40ff8162046c06182e701fd01fe115810c804b0094026807e8327064c24fc1d3093d0cc60e9827502de0cc424fc19902f20722198c39f0139054e0a98330888b127c0e443f3843a1112091c199039104660aa811881a7048c06980af815e12e2193c17903ae0c9a12ac25104aa108a1a0c0e1023a0d0217cc27505f1082e14b83f284130a7c126416584120592048c20b0121032609d80c881ff09b407f42c380c60442147c141051906560ef814a83270bcc08640418082065201fc187007e064a123c24102f2075c0c04011827a129a000c2c3059a004400080128297091c14740bb829602ea266c3470139132e1268446897b12f404644c9803e00a2164c01d00620042003c0070591131e02c80430025131616580528987007c00244bd85a60b3400944b585d60b8a183c23d02de0c1a054c2a9097900b60b7802c801b02a400644a1825e0a2217bc12d094105c617b817081ff03fc25a439f868e0c62016c02d03020b5c19540ab815600321a0c0b102150bde17b8340873302fc08b42c9859200620dbc39f037206dc1cc439f873606cc1cf44c1808a014a164c2c900a50b1615d82c4897f12ec1e48279084912ee135826d077d0fce14c829307e5044e095811286970d2c1fa43ef832e06a2167c4bb07dd009e01382c9059d08c609782890462045a25ec299054e112225dc299086912ae0968112864309c41904333847a0cca251c153017a046224ac1790305104e1a98413037210aa1a9c1b703661082099c24b02660a221a5c2a108950d161008180828b026413b81708253040407c40bb825202ea067c1390511027e0a280b3013d02e605c80ce86870194086433f813203c219ec19903890cce0b7809c848709cc1218332836306d40d84333824e085a126c29d05261122064c02b049a02e406e80c8865f065c197413183360664209411182620cca05dc0bb02210cee13c833a867308f40d98275032e076419bc16f034a06041808308850f091c14343358562099a17cc16f05f10cce05d8116866302f40884327864a071a0b9c23d02e50be60e982f900a10c5618a8050864b126410b43218486085a18fc13d0519015e0e8817900ad0c2e0e882fa860f00b4181c1a505ca0caa17dc1790385039e07381a8814f029c00642f9834a084e157831682e705bc016405182f2014204fc2830929015e14084aa80a30a04251402d840e084a013c00700a1001600280268053001401440138026015a008c0110059005600a809e80a7001c0294017802e05ca17bc34b064909fe1a9827e82cb0d4c0b2409186a60242001c33500050afe19a82be85c30cd4170427d867e09f217ac33f05f50ba617b82e885bf0bdc16f42e586420c2a16bc32106050b5619b8330856b0d0c17242af86860c1a156c343064d0aae18f82f485230d141554285868a0b5a133c33d04cd09fe19c8266845b0ccc116416585f20592048c2d50121006615a801880070abc001427d855a000a085c2830215043e141810e821b0a0c086421784fa0a1210ac27f0521071e14081c683870a040e141c5850207120e4c281039105c61038214813b081c10b400d801a027204dc00d0135003e007817085570aac00144b9847e026406144b784de08ec103827d06460b8c1a4821701ea068c14242e785ce0b7619b82dc896b038407844b381e20ca6194833705cd126e193834305b50e4624d8180868f0cdc19442b7867e0adc00c42cd868a0b32164c34705910e3e1c7811f072112c600c802705760ad2257c27706770d0c19d826685870d1416142bb868e0aea18ec30503510456036813102290bce17982f706390c461a18310893b12741e244ad85d60d22255c19b03ce070a254c28300ca07ac0e341138296044a168c34505a10c6e095831a86630cc4116431b80da0c6a189c3530625129e0f0828a894b09240f1828c865f06cc0d8431b82aa044a159c2b3065e08b2158c2b106350c561a5831486030cdc18044a38332074c0e144a18296044224fc22d06320cdc198449d852e0f2224dc31306a60bf224cc31306a60d2224bc24705110bae1a982ea8927081c13b823f0925110e096814d051208c4088422f862606640b782b3060a06920e5c28f045e072a220c44308811256032810e88870a5422144938132085a08ac0bb0229) (ReplayFast.packedGroup 6 0xa54216405d8696102a011c08108ee123424781470046022c237805502120f4c1ec81b1061e0f6a011c07300ea119422c805d003a0b4c22f82cd0046131c233418d832207d42488295031904ce10981330492077c1674213827e04cc10981dd852a10d2099c141094a08bc09f8133051e05040ee8203852a0f8a0eec20303720a54032849703b90826104806c845f0a3c09f8221852a108a10fc3fd05460fea0aac4190546105a08ac1550229006e10f801a842b08f410a421f843e08241b4421f852e0a8c1b64215833205e419b420b827a12520d9c2a507d1069e12081a68097014418b82af009603bc0b541a988360fb41df8125060d04161208105042d066e08e812c808702c4070811d0085004e0f3819b065e06cc0e780130351081621183e3078e03ee032827101c2047c10b8027069208ac20140bf847209141d54031839e02fa00ec031003902fe13a80be807b00f407d4203852a0e1a0cbc1970916097c2404147879a102c0a383b08403026411f80c483df07a4081806d07c60a8c1f241dd8846102c042843a839709cc183417182ae05c20c3c089030e022a090c1dd039500f6101820108d100ee01e803b090900d601a803d08ad007600e8120811b016c0464033806a00cc228410584e209bc13983bc8037041400d417f850605fa0f4c1ef03d10636205818d082107de0fb841903a20ff20fbc1cf03b210020f4c257027d070e0cc81c281d30a5c14f840e810b074c0744023810a008a0e2c1eb04c9069e0bc8026832f09741308482818702c4061418b86e60dd408e83708243048416441718416099a09bc1370251040e1a5824c8037040c00d415387160a7c1c3407780f201dc1454043839e010a091c1d502461264190412d813212e424d831481f711b4102846a808707ac0328043068503a613a822f093d035613a82790785001e1df839d000e0f5a067c29700d902e60b7832b05ca0352037c3a9052e0e9a036c06f00da0f1c15183c880df04b424b806f0462033c05c84a10886073411a801100e603ec0a9809302e2062c13482a301d202fc21a418b884a10dc0cb807082e3102c151840c82a7062c21e40e98546108a036c12d092e01b2073c3ab031e0e5a036c0bb00d90396151840a80db01bc036843700de0a8c21a40bf833205e40b78315009602fc19581f905ae0602036c06d0336066420a81e1034d01b60d3806d01ca078420f40e580da069c0f181a701ca07841ff40e58956018c17b80ad025a054c0f4823f040e069c0e68179038a078412a83b2817f05bc181831480db0a040f481a7039a0394037812d05ee12ac05f8063013601b404c812f01d210340dc80e7080d03a60f181a681cf08fc04c820704f2087c199817106460cac13f82e501cd01b60f1843d03720684031840500e601b424f8385062e07ac0fb81bb01d2113c04141e9834e0ea4103806f074a073409682f70956054c0568063071a07a40f18397047a05e40e28251075507a60cd83a0838b0a0422241ad839e07ac0e241a7825a0a2a0c5c2a3087503ae1d582a3075903a607580e901da118a075c46101d611fa0bfc0e1064d01660bf81e900b105fe0f4835502fe0a5c220418985320faa0bfc253042905c6134817104f5002e004800b04ee027200dc3290035020e140833a80930124041410b823e042a038c1cf00e105ce139829282d709d425940db823a036a097c23d0661036e13b82f881970a0412c40ab80a20e7c0b940a1831606241194007883e026413b823f040e0394060836105060384058811d04420514150831d054e0e040978323065a017c05083ed05d60b7c0868037018a0114260800705960b8415f84c902fa05ac00780ab027a109c0bf80cb04b6036a055c47b01561222097c277023a02c415082a702b20e0207dc12f01f503560d68263034d009e13881d5064a009a057c0d5015d0cfe13b833e86530ca41a5c297041105fe093824106460cb415682b305be0d34062817f04850ca61b582a306c90c9e10384ae84cb12a41158264860f090419342c584ea0c1a150c145023a0ca2146c16f0925020e041805b097900b611e802c82430b1400240dd82420f9c06e83ca84cf0d2c133828c850f10ec14383c684cf0a841334381828a129c1a04121871e049c09083b6853b0a741e4435387e610fa149c0e1023e03c2146c29f07f107be15181ee850f02641d5422188461094110841e80bb00d402e808c849b12b412684b484cf0aa4225411980da04620f6c1ed03d210a2104c295027d07be14b82a907ed065e0cb838103de10da0cbc1e903d60e2209fc13f07c2133c219828d099504fe2248293099e10cc0ef842b041210840cb835305060a1c21c813f078a038405483f104ce0544204426784ea076413342098412111c054801107e10a4e1498446899f1344265813d0996134c0f1840903c210840e6844903d2133a269c4cb09a604f426844d38516132a268c0a907e1133e24b80710871042e070827302150cee0cc833a845b081c14180b1045905360a6811484cb01941a18265038912d6151844a806f031401b80c287df06cc1f7402580c60092259c19902de074c0d54391846e073c0b7817900a2063c1c84335829e0cd2256c20908990d160b7817304ba091a19ac08f022501c60288319060205e40b7823d068a0b52025c051073e)) (q (ReplayFast.packedGroup 6 0x57a00cc001011e04ec015820700fa013421781b50899005e14e800703aa08ec001800f001200ac10680d501c2047c10b834d06920abc175801700c60a7c1fa813b011e01f402683ef0859005e03f8026801f000408380070006005c11b800f01920ee41fc81d501f5005e003844b04760754102400f80ca00040cc829f07960ed4070809f05e20ac40d640098002054a003c20d002e108c14d84248007001c001800507ae002408a837c8013001410f800307ae00fc00380bb04ee07ac0de803b084e0b0c0d44005800e0024000800503a60664016803f041a0444031849f001e0d4c2254009800e0004002800307ce0024184834706020d141f14009800a00fc0cc81d3000e000400183e7001e01440b78277041a06ac0d2801905fe0c04156834f00120c5200cc1d302de08f40bc81f90301003e0b78277041a0c6418b82b1068e0abc1a88315035600260778104800b003c0164003800e00b401f8277037a000c1078029069200141ff8001081e076c08f8216800b00a41a4830505fa00b40018211007e025c107800901c2001c0608277041a05e402e80170332074c173816b009206940c0803901de05dc01880190576130c0028021032500c6000836e805300b40018211007e02541078009000e0304106831300c205e401483610066005c0eb811f00ba072c17d834f00ce01a40ce8030806700a41b0803f005a001c001806105d6084404a820f001203840608277041a081c140827f033a067c0e081bf002e05e4070811f00ba04341a780b700630c0413e818103060af401c8004805300fc0308277002b074c0194003805a003c0148313002a02d405b822b045200fc0708277041a00c41b0835f002e075c08f805d069e0d341a382b5013a03d4078816900be000c02380450391000e00184c4802b00fc10680710332087c00a834900d500560388199043e08f40bc835f06c2067c0ce803f01c200b413b820d040e0a0417582b3002e075c08f810b042e04341a68069056a05cc07a80a500be014c16382850522024410d80cd002901c601f80e104ee081c140827f0053001c01f820d06460d24014831500d7005c02ec1d7023e0412014c3ff00460004207402381c2047c25b401780b6109a007c407043a102a003c02d007e09dc10682070502003c0038199002e0d741ad839707a208fc04c80e1023a02c40118029097200dc051803d009e03d402ac27f05c500a60cc8028807b02c408e8099047e066415b82bd003e0314014c17f05b5007e00f80288047088c205401f823a007c0bd803c802f08340078007007e09dc02e8054801f00fc13b820d037a005c007806d025607440f2805501320174213812708fa026c1cc831b00c6008c0e5405d813208f4018405583a20e74019c03303fe01c200bc03f041a0ffc1cb809900aa0fa4036840f024e0754095806d037a079423e809b07320c6c00b40558552102a00bc0630046048a007c03f04ee08340de800f073a00ec1f684270132075c121834f05ba034c1d980bd0946046403180230351003e11e803f001e01541c9400f847a00b401f805d002e003c01881d302de08f40bc80ef02d60c2418080e70301005e1ac835703a605bc11e817904ee083424f812f010a0c6418b809702ee0c0415781830302012401c80190576001401080cb050d003e02e803f005a08f4018835706b201cc1d7813503a605bc0cc823d02f209dc106801703060bfc17e82af06260694028800f090e115403d81fd08e1005e1ab835900e60ebc09a81d302de08f40bc8207002e060417f82af02d603b40414017803e025c04a806302de066411e8179020e09dc103828102ea00e400282bd05720bd415b82d101fa013c0248305061a0c4c174805101e6038c08b827d00d602b40b281f103e60acc10c801680e7074c0b7823d02f209dc0928217034e0d3c1a6834706020abc18a8183048e012404b801f02ea00e4258405d847a00fc02ac099006100b60168055007e01741918145072e0004074405d805a015402e803e80c30ffc0cc8277040e0a04030405d87fe066413b82070502103402e83d100c3038413f405d80ba0a6c207405d806a06ca016c055007e09dc0bc805d03a6063c016405d80aa083402d829f084d015602a842280b700ec000800680ab102c0cc803f04ee05e40e980ab058a07e401640498332074c0b7816b00c2069201fc3bf007e0eec10680d503a60b540ff8214807f07ec1df8071077500f60cc80b101c2036c08682ef05e20d1c15884930346072201dc03b084600d40c4403b852e00d415483ec806b033c104400184960a24000402f867a071c0bc821e804707ac1be8379025e0e12000c001054600bc054802304960fdc18f8436804700bc000828f00460a8c21240238492078c0e68035005e00041478141097e10340c78033004500d61518000806701c40fd8214805f0a5c0004023892e10f2000c1e905e6000400ec1ed086a079c21640018492078c02e828f082606ec09982f302ae05340a7813f011e050412580c1031a06140178023011600d400e8001007e021c01e400180b60154040808900e601d4019808d05a60b3400084c708b50076040846b00ea021c229801d08b900d602a80630112061c050803508ea11cc0848202806b012401a80c70075022e0ee813104420c2c18b83110362) (q (ReplayFast.packedGroup 5 0x18c02680da801b10ec10383c701c209b402b842c801704840d7806302ce0434253809c8013001c00281390012003421d8011084604dc08080f703b206e4005400d801204e40038005029612540ca81cd084610d409b826b037205e4026801d0385002e0268093001500261518004800f00140a880e4800b04fc000813d092e001c004800d093a0054009801102a200140aa8401074610c4058811d002e03440964005801204f424b801102a20a5c02d80050879002609e8497002200040a8813f0032003c1ca839b00de063c13a81b70011006609f8013052e10da007c13f027a125c0088151001e0cd41bb837b070605e40c7833906fd003e09f8151001e0a5c206400f802a0194008815103d6004c0fb802f056204fc003813d092e05e40078391022610f40a18058801f1074116824f0849001e0078015002204f40008079000e00641cd811d0252127200cc151000204f424b8013002a003c03c808f000e006401a801b093a062c08e8395074607ac025401b801e01e409b401980de047409b849c800f04f424b813f000e05440208227032d005e04c816108f2050c12f8380801b029c0068162802b004401a83d5027a125c1ef827502a20f3c009801507b9004e0ef800f827a0a2a001c435000610ea005c0b9062900160d080048013074c10a4007800e056c0688103092e000425280110016127409f829703de03ac206843d00121092005c2a3052a0f1c21d81ef0756102c21180098162066a003c15b02ba03e403b8102800707bc00380030012003c00583c70772054411b8107041a035406e83cb03aa085c1a68349055e0c4418982eb038a004c1e0400b8012001c0cc820d01aa081c14080e100160a1c00b844b04fe008a00bc00b001e0fd40a880028017003c0048107000e083406a800302fa005c06e800b053e0eba005c1cf041a010c00582db05ba0ab41a7814506420d4a005c00b05d60d040588099046e08040578037003e0b041558148801702c404c823701c20c8c16c82e3096e002c0a2803701ea0dbc1118225009e00f200bc237001e0024001801900360b6400b8099023a030a00dc00701c2066410680d5040e0a0413f4019800e003c00180e10012066410680d5040e0a0413f8323002e097c0a2401782a20e4a007c003000e0024154820d01aa05f41e383ab050e0d9c1b1823f001e03fc09f400f823603840cc82070502003c02a833e801f036406b823f02b203f41a0803d05de05b42664009800205c40018001000e081c140800f0012005c1e583f901c2073c00c80630036020c176401b800203241da80b3011e04ec1e580e1021e050c0b080df0036) (ReplayFast.packedGroup 2 0x8181e9000a0a5400282a30012001c0368005001612ec1f1813d092e0f1c00083ab023a02c40708423000610ec14381df051a0c8c19682eb05be0ba40868201004a03d2005c009000e01b400283e3078e000409e820b03c209b407083ab017e10ec14380b1023a003421a81210016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10208 : (runProg 5 (evenMask 217) (s10208,get4 s10208 0) p10208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h100 h112 h120 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s10208 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u48 Z2471 48) 64),(R Z5684 u124 124),(R u1 Z12 1)⟩,⟨Z705,(R u57 (R u53 Z3122 53) 57),Z7646,Z705⟩,⟨(R u91 Z1421 91),Z3675,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z1945,(R Z5033 u124 124),Z1945,Z1945⟩⟩,⟨⟨(R u1 Z181 1),Z2677,(R (R Z5783 u120 120) u124 124),(R u1 Z181 1)⟩,⟨(R u4 Z987 4),(R u64 (R u48 Z3280 48) 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1509,Z3763,Z1509,Z1509⟩,⟨Z2136,(R (R Z5164 u107 107) u127 127),Z2136,Z2136⟩⟩,⟨⟨(R u68 Z378 68),(R u53 Z2761 53),(R (R (R Z5863 u115 115) u120 120) u124 124),(R u68 Z378 68)⟩,⟨Z1076,Z3378,Z1076,Z1076⟩,⟨(R u78 Z1546 78),Z3859,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2308,(R (R Z5389 u107 107) u127 127),Z2308,Z2308⟩⟩,⟨⟨(R u4 Z561 4),(R u64 Z2879 64),Z7092,(R u4 Z561 4)⟩,⟨(R u57 Z1242 57),Z3548,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1656 u128 128),(R Z4587 u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u78 Z2393 78),(R (R Z5581 u120 120) u124 124),(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 (R u53 Z2524 53) 57),(R (R Z5702 u120 120) u124 124),(R u4 (R u1 Z38 1) 4)⟩,⟨Z752,(R (R (R Z3206 u122 122) u125 125) u128 128),Z7746,Z752⟩,⟨Z1450,Z3712,Z1450,Z1450⟩,⟨Z2018,(R (R Z5055 u124 124) u127 127),Z2018,Z2018⟩⟩,⟨⟨(R Z250 u14 14),(R u53 Z2725 53),(R (R Z5792 u107 107) u120 120),(R Z250 u14 14)⟩,⟨(R u68 Z1010 68),(R u64 (R u48 Z3284 48) 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1528,Z3780,Z1528,Z1528⟩,⟨Z2159,(R Z5182 u127 127),Z2159,Z2159⟩⟩,⟨⟨(R u1 Z398 1),(R u117 Z2787 117),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u1 Z398 1)⟩,⟨Z1126,Z3413,Z1126,Z1126⟩,⟨(R Z1578 u27 27),Z3873,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2320,(R (R Z5416 u124 124) u127 127),Z2320,Z2320⟩⟩,⟨⟨Z619,(R u57 Z2948 57),Z7301,Z619⟩,⟨Z1293,Z3570,Z1293,Z1293⟩,⟨Z1718,(R (R Z4720 u120 120) u127 127),Z1718,Z1718⟩,⟨(R u48 Z2404 48),(R Z5597 u127 127),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z2576,(R (R Z5749 u120 120) u127 127),(R u4 (R u1 Z89 1) 4)⟩,⟨Z833,(R Z3237 u59 59),Z7834,Z833⟩,⟨(R (R Z1495 u89 89) u125 125),Z3719,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5114 u127 127),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z335 4),(R u117 Z2741 117),(R Z5825 u124 124),(R u4 Z335 4)⟩,⟨(R u53 Z1032 53),Z3337,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u78 Z1534 78),Z3806,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2212 u59 59),(R Z5254 u120 120),(R Z2212 u59 59),(R Z2212 u59 59)⟩⟩,⟨⟨(R Z461 u14 14),(R u53 Z2810 53),Z6726,(R Z461 u14 14)⟩,⟨Z1182,Z3441,Z1182,Z1182⟩,⟨Z1587,Z3878,Z1587,Z1587⟩,⟨(R u48 Z2350 48),(R Z5531 u127 127),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z651,(R u57 Z2952 57),Z7445,Z651⟩,⟨Z1310,Z3595,Z1310,Z1310⟩,⟨(R Z1764 u100 100),(R Z4918 u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2414,(R (R Z5647 u120 120) u124 124),Z2414,Z2414⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z2619,(R Z5765 u124 124),(R u4 Z158 4)⟩,⟨Z882,(R u64 (R u48 Z3274 48) 64),Z882,Z882⟩,⟨(R (R Z1499 u89 89) u125 125),Z3738,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u57 Z2089 57),(R Z5148 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u4 Z347 4),(R u53 Z2756 53),(R (R Z5857 u120 120) u124 124),(R u4 Z347 4)⟩,⟨(R u117 Z1053 117),Z3372,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1539,Z3833,Z1539,Z1539⟩,⟨(R u48 Z2254 48),(R Z5351 u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨(R u4 Z548 4),Z2865,Z6875,(R u4 Z548 4)⟩,⟨Z1196,Z3527,Z1196,Z1196⟩,⟨Z1611,(R Z4187 u127 127),Z1611,Z1611⟩,⟨(R u48 Z2359 48),(R (R Z5555 u107 107) u120 120),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u78 Z691 78),(R u57 Z2956 57),Z7502,(R u78 Z691 78)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3621,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u53 Z1879 53),(R Z5001 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u48 Z2459 48),(R Z5652 u127 127),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u48 Z2473 48) 64),(R Z5686 u127 127),(R u1 Z18 1)⟩,⟨Z706,(R u57 (R u53 Z3123 53) 57),Z7650,Z706⟩,⟨(R u91 Z1425 91),Z3677,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z1949,(R Z5044 u124 124),Z1949,Z1949⟩⟩,⟨⟨(R u65 Z212 65),Z2678,(R (R Z5785 u120 120) u127 127),(R u65 Z212 65)⟩,⟨(R u4 Z989 4),(R u64 (R u48 Z3281 48) 64),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1511,Z3775,Z1511,Z1511⟩,⟨Z2154,(R Z5169 u124 124),Z2154,Z2154⟩⟩,⟨⟨(R u1 Z389 1),(R u53 Z2762 53),(R (R (R Z5865 u115 115) u120 120) u127 127),(R u1 Z389 1)⟩,⟨Z1098,Z3382,Z1098,Z1098⟩,⟨Z1553,Z3861,Z1553,Z1553⟩,⟨Z2316,(R Z5407 u127 127),Z2316,Z2316⟩⟩,⟨⟨Z599,(R u57 Z2917 57),Z7134,Z599⟩,⟨(R u57 Z1245 57),Z3563,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1658 u128 128),(R (R Z4717 u120 120) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u78 Z2394 78),(R (R Z5583 u120 120) u127 127),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 (R u53 Z2525 53) 57),(R (R Z5704 u120 120) u127 127),(R u4 (R u1 Z39 1) 4)⟩,⟨Z754,(R (R (R Z3207 u122 122) u125 125) u128 128),Z7757,Z754⟩,⟨Z1469,Z3713,Z1469,Z1469⟩,⟨Z2023,(R Z5056 u127 127),Z2023,Z2023⟩⟩,⟨⟨(R u78 Z274 78),(R u53 Z2735 53),(R (R (R Z5811 u107 107) u120 120) u124 124),(R u78 Z274 78)⟩,⟨(R u68 Z1012 68),Z3317,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u78 Z1529 78),Z3782,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2161,(R (R Z5189 u120 120) u127 127),Z2161,Z2161⟩⟩,⟨⟨(R u65 Z424 65),(R u117 Z2788 117),(R (R Z5871 u120 120) u127 127),(R u65 Z424 65)⟩,⟨Z1138,Z3417,Z1138,Z1138⟩,⟨(R u91 Z1580 91),Z3875,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z5417 u127 127),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R Z620 u14 14),(R u57 Z2949 57),Z7302,(R Z620 u14 14)⟩,⟨Z1294,Z3589,Z1294,Z1294⟩,⟨Z1724,(R (R Z4726 u124 124) u127 127),Z1724,Z1724⟩,⟨(R u48 Z2405 48),(R Z5613 u120 120),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2581,(R (R Z5757 u107 107) u120 120),(R u4 (R u1 Z90 1) 4)⟩,⟨Z864,(R u64 (R u48 Z3267 48) 64),Z864,Z864⟩,⟨(R (R Z1496 u89 89) u125 125),Z3733,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5126 u127 127),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩⟩,⟨⟨(R u4 Z339 4),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z5832 u120 120) u124 124),(R u4 Z339 4)⟩,⟨(R u53 Z1038 53),Z3341,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1535,Z3808,Z1535,Z1535⟩,⟨(R u48 Z2243 48),(R Z5276 u127 127),(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R Z462 u14 14),(R u53 Z2817 53),Z6788,(R Z462 u14 14)⟩,⟨Z1184,Z3469,Z1184,Z1184⟩,⟨(R u91 Z1590 91),Z3881,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2353,(R Z5547 u120 120),Z2353,Z2353⟩⟩,⟨⟨(R u78 Z685 78),(R u57 Z2953 57),Z7448,(R u78 Z685 78)⟩,⟨Z1311,Z3596,Z1311,Z1311⟩,⟨Z1790,(R Z4949 u124 124),Z1790,Z1790⟩,⟨Z2416,(R Z5648 u120 120),Z2416,Z2416⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z2620,(R Z5767 u127 127),(R (R u68 Z174 68) u100 100)⟩,⟨Z915,(R u64 Z3275 64),Z915,Z915⟩,⟨Z1501,Z3739,Z1501,Z1501⟩,⟨(R u57 Z2095 57),(R Z5154 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u4 Z351 4),(R u53 Z2758 53),(R (R Z5859 u120 120) u127 127),(R u4 Z351 4)⟩,⟨(R u117 Z1058 117),Z3373,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u78 Z1540 78),Z3837,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124),(R Z5362 u127 127),(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z551 4),(R u64 Z2868 64),Z6896,(R u4 Z551 4)⟩,⟨Z1207,Z3530,Z1207,Z1207⟩,⟨Z1646,(R Z4509 u127 127),Z1646,Z1646⟩,⟨Z2365,(R Z5562 u120 120),Z2365,Z2365⟩⟩,⟨⟨(R u78 Z693 78),(R Z3076 u59 59),Z7523,(R u78 Z693 78)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3645,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u53 Z1891 53),(R Z5018 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u64 (R u48 Z2460 48) 64),(R Z5668 u120 120),(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 (R u48 Z2474 48) 64),(R Z5697 u127 127),(R u4 (R u1 Z36 1) 4)⟩,⟨Z742,Z3183,Z7673,Z742⟩,⟨(R u91 Z1426 91),Z3707,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z1977,(R Z5046 u127 127),Z1977,Z1977⟩⟩,⟨⟨Z228,Z2679,(R (R Z5787 u124 124) u127 127),Z228⟩,⟨(R u4 Z990 4),(R u64 Z3282 64),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1513,Z3776,Z1513,Z1513⟩,⟨Z2157,(R Z5171 u127 127),Z2157,Z2157⟩⟩,⟨⟨(R u1 Z392 1),(R u53 Z2763 53),(R (R Z5868 u115 115) u127 127),(R u1 Z392 1)⟩,⟨Z1101,Z3384,Z1101,Z1101⟩,⟨Z1567,Z3866,Z1567,Z1567⟩,⟨Z2318,(R (R Z5412 u120 120) u124 124),Z2318,Z2318⟩⟩,⟨⟨Z615,(R u57 Z2928 57),Z7164,Z615⟩,⟨Z1288,Z3566,Z1288,Z1288⟩,⟨Z1680,(R (R Z4718 u120 120) u127 127),Z1680,Z1680⟩,⟨(R Z2395 u112 112),(R (R Z5585 u124 124) u127 127),(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z2560,(R (R Z5706 u124 124) u127 127),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z779 u14 14),(R (R Z3208 u125 125) u128 128),Z7760,(R Z779 u14 14)⟩,⟨Z1472,Z3715,Z1472,Z1472⟩,⟨(R u48 Z2032 48),(R Z5072 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩⟩,⟨⟨Z303,(R u53 Z2736 53),(R (R (R Z5813 u107 107) u120 120) u127 127),Z303⟩,⟨Z1023,Z3321,Z1023,Z1023⟩,⟨Z1530,Z3783,Z1530,Z1530⟩,⟨Z2162,(R (R Z5191 u124 124) u127 127),Z2162,Z2162⟩⟩,⟨⟨Z440,(R u117 Z2789 117),(R (R Z5872 u124 124) u127 127),Z440⟩,⟨Z1147,Z3422,Z1147,Z1147⟩,⟨Z1582,Z3876,Z1582,Z1582⟩,⟨Z2348,(R Z5528 u120 120),Z2348,Z2348⟩⟩,⟨⟨(R u78 Z628 78),(R u57 Z2950 57),Z7383,(R u78 Z628 78)⟩,⟨Z1296,Z3593,Z1296,Z1296⟩,⟨Z1726,(R (R Z4728 u124 124) u127 127),Z1726,Z1726⟩,⟨(R u48 Z2407 48),(R Z5616 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z2582,(R (R Z5760 u107 107) u127 127),(R u4 (R u1 Z91 1) 4)⟩,⟨Z873,(R u64 (R u48 Z3270 48) 64),Z873,Z873⟩,⟨(R Z1497 u125 125),Z3735,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5135 u124 124),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z345 4),Z2753,(R (R Z5834 u120 120) u127 127),(R u4 Z345 4)⟩,⟨(R u53 Z1041 53),Z3352,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u78 Z1536 78),Z3823,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2245,(R Z5312 u127 127),Z2245,Z2245⟩⟩,⟨⟨Z493,(R u53 Z2821 53),Z6840,Z493⟩,⟨Z1186,Z3477,Z1186,Z1186⟩,⟨(R u91 Z1591 91),Z3885,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2354,(R Z5548 u124 124),Z2354,Z2354⟩⟩,⟨⟨(R u78 Z687 78),(R u57 Z2954 57),Z7456,(R u78 Z687 78)⟩,⟨Z1313,Z3611,Z1313,Z1313⟩,⟨(R u4 Z1837 4),(R Z4976 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z5649 u120 120) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z2667,(R Z5776 u124 124),(R u1 Z176 1)⟩,⟨Z916,(R u64 (R u48 Z3276 48) 64),Z916,Z916⟩,⟨Z1505,Z3741,Z1505,Z1505⟩,⟨(R u57 Z2100 57),(R Z5156 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩⟩,⟨⟨(R u4 Z352 4),(R u53 Z2759 53),(R (R Z5861 u124 124) u127 127),(R u4 Z352 4)⟩,⟨(R u117 Z1064 117),Z3375,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u78 Z1542 78),Z3840,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2295,Z5376,Z2295,Z2295⟩⟩,⟨⟨(R u4 Z557 4),(R u64 Z2876 64),Z6941,(R u4 Z557 4)⟩,⟨Z1210,Z3531,Z1210,Z1210⟩,⟨Z1649,(R Z4511 u127 127),Z1649,Z1649⟩,⟨Z2380,(R Z5563 u124 124),Z2380,Z2380⟩⟩,⟨⟨(R u78 Z699 78),(R u57 (R u53 Z3110 53) 57),Z7527,(R u78 Z699 78)⟩,⟨Z1406,Z3671,Z1406,Z1406⟩,⟨Z1924,(R Z5020 u127 127),Z1924,Z1924⟩,⟨(R u48 Z2461 48),(R Z5669 u124 124),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 (R u53 Z2512 53) 57),(R (R Z5701 u115 115) u127 127),(R u4 (R u1 Z37 1) 4)⟩,⟨Z746,(R (R (R Z3205 u122 122) u125 125) u128 128),Z7744,Z746⟩,⟨Z1447,Z3710,Z1447,Z1447⟩,⟨Z2012,(R (R Z5053 u120 120) u127 127),Z2012,Z2012⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R Z5788 u127 127),(R Z249 u14 14)⟩,⟨(R u68 Z1008 68),(R u64 (R u48 Z3283 48) 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1518,Z3778,Z1518,Z1518⟩,⟨Z2158,(R Z5179 u120 120),Z2158,Z2158⟩⟩,⟨⟨(R u1 Z396 1),(R u117 Z2784 117),(R (R Z5869 u120 120) u124 124),(R u1 Z396 1)⟩,⟨Z1105,Z3412,Z1105,Z1105⟩,⟨Z1568,Z3868,Z1568,Z1568⟩,⟨Z2319,(R (R Z5414 u120 120) u127 127),Z2319,Z2319⟩⟩,⟨⟨Z618,(R (R u57 Z2929 57) u59 59),Z7284,Z618⟩,⟨Z1291,Z3568,Z1291,Z1291⟩,⟨Z1712,(R (R Z4719 u120 120) u127 127),Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R Z5586 u127 127),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2573,(R Z5707 u127 127),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u78 Z787 78),(R (R Z3209 u122 122) u125 125),Z7788,(R u78 Z787 78)⟩,⟨Z1473,Z3718,Z1473,Z1473⟩,⟨(R u48 Z2044 48),(R Z5087 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩⟩,⟨⟨Z327,(R u117 Z2740 117),(R (R Z5816 u107 107) u127 127),Z327⟩,⟨(R u53 Z1027 53),Z3323,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1533,Z3801,Z1533,Z1533⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z5192 u127 127),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩⟩,⟨⟨Z456,(R u53 Z2808 53),Z6677,Z456⟩,⟨Z1179,Z3424,Z1179,Z1179⟩,⟨(R u91 Z1585 91),Z3877,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u48 Z2349 48),(R Z5529 u124 124),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u78 Z635 78),(R u57 Z2951 57),Z7389,(R u78 Z635 78)⟩,⟨Z1305,Z3594,Z1305,Z1305⟩,⟨Z1729,(R Z4731 u127 127),Z1729,Z1729⟩,⟨(R u48 Z2411 48),(R Z5628 u120 120),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z2585,(R Z5764 u120 120),(R u4 (R u1 Z92 1) 4)⟩,⟨Z879,(R u64 (R u48 Z3272 48) 64),Z879,Z879⟩,⟨(R (R Z1498 u89 89) u125 125),Z3737,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u57 Z2086 57),(R Z5137 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u4 Z346 4),(R u53 Z2754 53),(R (R Z5836 u124 124) u127 127),(R u4 Z346 4)⟩,⟨(R u53 Z1043 53),Z3353,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u78 Z1538 78),Z3830,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u48 Z2248 48),(R Z5339 u127 127),(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨(R Z514 u27 27),(R u117 Z2848 117),Z6869,(R Z514 u27 27)⟩,⟨Z1193,Z3498,Z1193,Z1193⟩,⟨Z1606,(R Z4185 u127 127),Z1606,Z1606⟩,⟨Z2356,(R Z5550 u127 127),Z2356,Z2356⟩⟩,⟨⟨(R u78 Z690 78),(R u57 Z2955 57),Z7480,(R u78 Z690 78)⟩,⟨(R (R Z1336 u89 89) u122 122),Z3620,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u4 Z1838 4),(R Z4999 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z5651 u124 124) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z2668,(R Z5778 u127 127),(R u1 Z180 1)⟩,⟨(R Z942 u27 27),(R u64 (R u48 Z3278 48) 64),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1507,Z3756,Z1507,Z1507⟩,⟨(R u57 Z2102 57),(R (R Z5162 u107 107) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩⟩,⟨⟨(R u68 Z367 68),(R u53 Z2760 53),(R Z5862 u127 127),(R u68 Z367 68)⟩,⟨(R u117 Z1067 117),Z3376,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u78 Z1545 78),Z3854,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2296,(R Z5381 u127 127),Z2296,Z2296⟩⟩,⟨⟨(R u4 Z560 4),(R u64 Z2877 64),Z7028,(R u4 Z560 4)⟩,⟨Z1222,Z3534,Z1222,Z1222⟩,⟨(R Z1655 u128 128),(R Z4585 u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u78 Z2384 78),(R Z5574 u124 124),(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u78 Z703 78),(R u57 (R u53 Z3116 53) 57),Z7528,(R u78 Z703 78)⟩,⟨Z1407,Z3674,Z1407,Z1407⟩,⟨Z1933,(R (R Z5026 u107 107) u124 124),Z1933,Z1933⟩,⟨(R u64 (R u48 Z2462 48) 64),(R Z5671 u127 127),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10208 ok10208)
