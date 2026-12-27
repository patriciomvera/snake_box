import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s32694 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 11677319198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 9371954912317672259668) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568226422340206660) (lf 6936696430122569564182) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1646745) (lf 3506539) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 8855247897879028072492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 6789095450437302304780) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 6125057710773940551712) (lf 1663147) (lf 1663147))) (node (node (lf 1543675923) (lf 14228168788) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 138550679928886) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178579145) (lf 5903651735997144842254) (lf 132505178579145) (lf 132505178579145)) (node (lf 2072825) (lf 7305757426680649449520) (lf 2072825) (lf 2072825))) (node (node (lf 85232590831888008332066826) (lf 126450682544156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665770) (lf 125358687682646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843240088) (lf 7969687075554907602964) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3326217))) (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 1080966172666970142) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 7969786155846221561878) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 112161863598126) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 8560009903114404757516) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 7010591498306157215776) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 16644104312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933445) (lf 7674566188674247294990) (lf 5704933445) (lf 5704933445)) (node (lf 7986798679) (lf 8560226100085774745656) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093878299) (lf 14227767324) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 138553498501216) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389353549) (lf 7231862348601457147924) (lf 8389353549) (lf 8389353549)) (lf 3162391))) (node (node (node (lf 1351813) (lf 3342673) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 981896874993221662) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 972881979761164350) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487591464) (lf 8560226081394077073430) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81604190059559036492267526) (lf 1089566) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943849737030778894) (lf 8855401021365870575662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448523) (lf 7674692288364302270476) (lf 14027448523) (lf 14027448523)) (node (lf 16175194287) (lf 7969876233336327274528) (lf 16175194287) (lf 16175194287))) (node (node (lf 963853893275631750) (lf 981901275925528660) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 9371927876426256826426) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 7010591488410552565774) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040507) (lf 7969930296323065118788) (lf 1040507) (lf 1040507))) (node (node (lf 34636831121423) (lf 1135019264605519900) (lf 34636831121423) (lf 34636831121423)) (node (lf 1135011022429913260) (lf 139654889193596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101255887) (lf 7969822183543728963604) (lf 15101255887) (lf 15101255887)) (lf 3277089))) (node (node (node (lf 598041) (lf 3318163) (lf 598041) (lf 598041)) (node (lf 3154485291) (lf 981902372551442462) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 6936642381429482881036) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 6936804518712649908250) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 981883683739484212) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 131953475846196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 6936642382528994508814) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 7969840206738331500580) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805780631) (lf 1117018060839911524) (lf 10805780631) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 125358150811726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297449857048) (lf 5682272796012252938260) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 8523817057)) (node (node (lf 10805772432) (lf 1080983764853276700) (lf 10805772432) (lf 10805772432)) (node (lf 140200551833775) (lf 9372081008709192351820) (lf 140200551833775) (lf 140200551833775)) (node (lf 794705) (lf 7969930269934786052116) (lf 794705) (lf 794705)) (lf 3440943)))) (node (node (node (node (lf 155659) (lf 3309881) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 12080021534) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9372081013107238862932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 7674566193072293806102) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 7969687071156861091852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501029) (lf 7010501426313609642016) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 14630821978) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 9298077847537477845046) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353737) (lf 7010456380421731205134) (lf 132506252353737) (lf 132506252353737)) (node (lf 2072805) (lf 8560145030894435418160) (lf 2072805) (lf 2072805))) (node (node (lf 119857170497674) (lf 11543085084) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178124557991190806554) (lf 139652339056726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 6493974571253223391252) (lf 1794139) (lf 1794139)) (lf 3260685))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 14227767326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98530627489893313900199942) (lf 855765299705135124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 7674674279463350894614) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 123156980039726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936861435992506508) (lf 7674584201973245181964) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523751535) (lf 7969822190140798730272) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087250813060) (lf 16912539772) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447573) (lf 136351925076026) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 6493992582353198022670) (lf 5704818709) (lf 5704818709)) (node (lf 8121147449) (lf 7969849227131725791292) (lf 8121147449) (lf 8121147449))) (node (node (lf 33537319477261) (lf 15301640220) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 136354743648356) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402709) (lf 7010510426915794632724) (lf 8389402709) (lf 8389402709)) (lf 3293463))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 1135019264605519902) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 6051171644292049518604) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 6789122479731647971354) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783705509597364358) (lf 11543814188) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155279) (lf 9298239972726016966702) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858267791) (lf 8560145011103226118156) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 8560226086891635212320) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 1144030862511161428) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 116561923440716) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384919) (lf 7674692289463813898254) (lf 14564384919) (lf 14564384919)) (lf 1024109)) (node (node (lf 34636696838159) (lf 963886874261880860) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148511) (lf 9298086866831360507980) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114554583) (lf 7305757411287486660628) (lf 17114554583) (lf 17114554583)) (lf 3227941))) (node (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 1035947767908483102) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 7674512144379207122956) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 8560117997202043240474) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 12214919222) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688749) (lf 8265096207105371308084) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 7969660050658608447502) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587536) (lf 6936768496512700645414) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416393365) (lf 1144050653720461432) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974297) (lf 139651802185806) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930391) (lf 6789077440436839301140) (lf 136904298930391) (lf 136904298930391)) (lf 8389533793)) (node (node (lf 123156108083344) (lf 1080987063388209180) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044462) (lf 8855419053356566134862) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332287299617) (lf 6493947550754970746902) (lf 53332287299617) (lf 53332287299617)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3473723) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 1116991671687872542) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 9298239994716249522262) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676901) (lf 6936714444521079078934) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3506547) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448837) (lf 6493974566855176880140) (lf 5436448837) (lf 5436448837)) (node (lf 7315497005) (lf 7010510433512864399392) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 8486466144289054965814) (lf 3959873587) (lf 3959873587)) (node (lf 8855378520966094717072) (lf 6051252710184853962766) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1876149) (lf 7305757431078695960632) (lf 1876149) (lf 1876149))) (node (node (lf 18143888236557) (lf 12214255644) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 131956025983066) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698496154) (lf 7231844334202947633172) (lf 14698496154) (lf 14698496154)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 15301640222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 972859989528608790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857387475110) (lf 7969840199041750106134) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 774698310208405636) (lf 2013495301) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 138550143057966) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027648652) (lf 7969786150348663422988) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927759) (lf 7969840204539308245024) (lf 7449927759) (lf 7449927759))) (node (node (lf 84022336846697872777953286) (lf 954875280114745420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622741) (lf 8855364999165921312826) (lf 12416622741) (lf 12416622741)) (node (lf 14295802005) (lf 7010510423617259749390) (lf 14295802005) (lf 14295802005)) (node (lf 66527500640313) (lf 7969885255928744820796) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1946329101) (lf 16912449564) (lf 1946329101) (lf 1946329101)) (node (lf 68723570745373) (lf 136354877866086) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389402653) (lf 7674638249566820237332) (lf 8389402653) (lf 8389402653)) (lf 3408159))) (node (node (node (lf 1368199) (lf 3227993) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 1117005965339246622) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 7010402336126691033100) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803273) (lf 7305631313796454940698) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837190347636870) (lf 11678048302) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015105904783) (lf 102266661453876) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893198023) (lf 7969930265536739541004) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 6789194542823244169252) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 1080981567373705302) (lf 5972893719) (lf 5972893719)) (node (lf 104465954168998) (lf 131955086458956) (lf 104465954168998) (lf 104465954168998)) (node (lf 1777753) (lf 7674701296663068655630) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 10551816850382935736334) (lf 1080980466318344220) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 69823216705567) (lf 8265123241897275113548) (lf 69823216705567) (lf 69823216705567)) (node (lf 139653010899158) (lf 7231979442191768993812) (lf 139653010899158) (lf 139653010899158)) (lf 3211559))) (node (node (node (lf 1187973) (lf 3424615) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 1035953265466703902) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 5903633720499123699724) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 7969840201240773361690) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 1144014369970962486) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 113261912113206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 6789077437138304417806) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367650955440) (lf 8560118003799113007142) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14564139161) (lf 102258473943068) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 125358553464916) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622493385) (lf 7969669061156398088212) (lf 123709622493385) (lf 123709622493385)) (lf 3514795)) (node (node (lf 11208532131) (lf 1117018059967332380) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8486466160781729382484) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 7231817313704694988822) (lf 15101272225) (lf 15101272225)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 981884780365135902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 9298239996915272777818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427989127207) (lf 6789194535126662774806) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11476787339) (lf 3539321) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 98967723868206) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 7231844329804901122060) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 7674638256163890004000) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980840614172431630340) (lf 15436144742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 9298276005921082507318) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 6936696425724523053070) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7674701319752812838968) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025429) (lf 1080966172666970140) (lf 33537051025429) (lf 33537051025429)) (node (lf 103366643761306) (lf 125359358771296) (lf 103366643761306) (lf 103366643761306)) (node (lf 6510305309) (lf 8560009907512451268628) (lf 6510305309) (lf 6510305309)) (lf 3227925))) (node (node (node (lf 303109) (lf 3539279) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 16912449566) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 846773495223779376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498697) (lf 7969849206241004863510) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891648401540) (lf 117656670355484) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91276186993368266130636814) (lf 8855364992568851546158) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920481182758551566) (lf 7231952416195958210572) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 7674701306558673305632) (lf 7449731119) (lf 7449731119))) (node (node (lf 118207768879251) (lf 1080976069681348684) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 8855401027962940342330) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7674638246268285353998) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711884985) (lf 7969876249829001691198) (lf 16711884985) (lf 16711884985))) (node (node (lf 18144022454287) (lf 981896874993221660) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916332548268) (lf 138554572243056) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389238813) (lf 7010591491709087449108) (lf 8389238813) (lf 8389238813)) (lf 3522847))) (node (node (node (lf 204817) (lf 3440987) (lf 204817) (lf 204817)) (node (lf 15637815465) (lf 1008922871206674462) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 5682263784414951669772) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 6936768489915630878746) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473615) (lf 12080685108) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 117659824472116) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 5903624714399380570126) (lf 16040714383) (lf 16040714383)) (node (lf 7583965233) (lf 7674674287159932289060) (lf 7583965233) (lf 7583965233))) (node (node (lf 3825475609) (lf 1080983766396960858) (lf 3825475609) (lf 3825475609)) (node (lf 104465886920854) (lf 116562057658446) (lf 104465886920854) (lf 104465886920854)) (node (lf 66526963769429) (lf 7969876223440722624526) (lf 66526963769429) (lf 66526963769429)) (lf 8523849849)) (node (node (lf 87046200935750735069642768) (lf 1080981565829988380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216607263) (lf 9298167931624653324364) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843297) (lf 8560145015501272629268) (lf 1843297) (lf 1843297)) (lf 3375405))) (node (node (node (lf 1253521) (lf 3359083) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 1135039055815114782) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 7674521151578461880332) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 8560145018799807512602) (lf 1941707) (lf 1941707))) (node (node (lf 14027071633) (lf 13691297868) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 123157516910646) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353743) (lf 7305586271203111387150) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 7969822198936891752496) (lf 811091) (lf 811091))) (node (node (lf 50029859676187) (lf 116553869934620) (lf 50029859676187) (lf 50029859676187)) (node (lf 1116994424628641944) (lf 138552693194836) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136904298930377) (lf 6936669407425293664276) (lf 136904298930377) (lf 136904298930377)) (lf 3211529)) (node (node (lf 1351717) (lf 1135039055815114780) (lf 1351717) (lf 1351717)) (node (lf 111063963566275) (lf 8486484175180238897236) (lf 111063963566275) (lf 111063963566275)) (node (lf 827491) (lf 8559982887014198624278) (lf 827491) (lf 827491)) (lf 3359031))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 954858784151683102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 8486529211176512684116) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422340206628) (lf 7010483406417541988374) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1646761) (lf 3539307) (lf 1646761) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 102266124582956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 6936669403027247153164) (lf 13893197963) (lf 13893197963)) (node (lf 130857723052202) (lf 6493992592248802672672) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 139650191573046) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132506252353741) (lf 6493947546356924235790) (lf 132506252353741) (lf 132506252353741)) (node (lf 2040037) (lf 7674692308155511570480) (lf 2040037) (lf 2040037))) (node (node (lf 120409073868947) (lf 136347495153692) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 131955757547606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150562459341049888920) (lf 8559982885914686996500) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3178765))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 1144016568389681182) (lf 100617059360931) (lf 100617059360931)) (node (lf 47834058006599) (lf 828740403405979662) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777095) (lf 8560081966206000955414) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 116559910174766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 6936714439023520940044) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 7231952427191074488352) (lf 15906480301) (lf 15906480301))) (node (node (lf 954846693886673028) (lf 16912449541) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363464596172608782372) (lf 123157785346106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5973385285) (lf 7969714093854136991758) (lf 5973385285) (lf 5973385285)) (node (lf 7986798647) (lf 7231979464182001549372) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 14362001436) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 139653010145376) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107537437) (lf 7674584206371291693076) (lf 6107537437) (lf 6107537437)) (lf 3211543))) (node (node (node (lf 1613957) (lf 3408215) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 1008918473160097822) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 5460875833932270125068) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 6051252716781923729434) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81605370651179753903570950) (lf 1105950) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155307) (lf 8855419035764380090414) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 7969840193544191967244) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 8560172043696106668064) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026202252887867526) (lf 1008922873689800788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 8855446063959214129210) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713690646) (lf 7674674275065304383502) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1007707) (lf 8560262135479863541828) (lf 1007707) (lf 1007707))) (node (node (lf 17044242358287) (lf 954876376337989660) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150149804) (lf 8043708269816829296716) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114603735) (lf 8560117993903508357140) (lf 17114603735) (lf 17114603735)) (lf 3326241))) (node (node (node (lf 598057) (lf 3514795) (lf 598057) (lf 598057)) (node (lf 3959791659) (lf 1080981565829988382) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 7010429357724455305228) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 7010591495007622332442) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 1116991672560844852) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 136351522422836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 7010429358823966933006) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856689) (lf 8560145024297365651492) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416393367) (lf 1117019160485757030) (lf 12416393367) (lf 12416393367)) (node (lf 94300641405253634983526424) (lf 131955220676686) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709622509781) (lf 5903633724897170210836) (lf 123709622509781) (lf 123709622509781)) (lf 8523751521)) (node (node (lf 123156108083344) (lf 1117012562409111580) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015844192430) (lf 8043735292514105196622) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510223393) (lf 8560226080294565445652) (lf 6510223393) (lf 6510223393)) (lf 3457327)))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 954862082686615582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 8855419057754612645974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 7969714098252183502870) (lf 15638241477) (lf 15638241477))) (node (node (lf 1812045835) (lf 3391859) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 8559982881516640485388) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 7305649331493499338784) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 8265096208204882935862) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353681) (lf 7231817309306648477710) (lf 132506252353681) (lf 132506252353681)) (node (lf 2072789) (lf 8560226095687728234544) (lf 2072789) (lf 2072789))) (node (node (lf 119859250946194) (lf 11677319196) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559979) (lf 123159932829786) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107586635) (lf 6789122476433113088020) (lf 6107586635) (lf 6107586635)) (lf 3293453))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 14362001438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 792716004433461270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857454854342) (lf 7969822184643240591382) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 81000834017453136398098436) (lf 3506559) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 125356003328046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 6789194529629104635916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 7010609512704666730528) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (node (lf 12685090997) (lf 138550948364346) (lf 12685090997) (lf 12685090997)) (node (lf 14564368581) (lf 6936714440123032567822) (lf 14564368581) (lf 14564368581)) (node (lf 8121032793) (lf 8560145037491505184828) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214830093) (lf 15435874332) (lf 2214830093) (lf 2214830093)) (node (lf 33538661785629) (lf 138553766936676) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510256157) (lf 6789194534027151147028) (lf 6510256157) (lf 6510256157)) (lf 3326231))) (node (node (node (lf 581639) (lf 3539287) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 954876376337989662) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 6493893502061884063756) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 6936696432321592819738) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927820697673220230) (lf 954857687928700972) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131404458762415) (lf 9372026949020989390894) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730831) (lf 7969876222341210996748) (lf 16040730831) (lf 16040730831)) (node (lf 17114718383) (lf 8560262115688654241824) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 1144030862645379156) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 117661435084876) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 7969840194643703595022) (lf 119311441649815) (lf 119311441649815)) (lf 8389500989)) (node (node (lf 10551816850933027127318) (lf 981901273039798300) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 69823216705591) (lf 8043735291414593568844) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114554575) (lf 7674692292762348781588) (lf 17114554575) (lf 17114554575)) (lf 3260709))) (node (node (node (lf 1253511) (lf 3539301) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 1080983764853276702) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 7969660049559096819724) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 7010609509406131847194) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 918834388602028086) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688721) (lf 8412679166894570913844) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901283135817486237712) (lf 5682272792713718054926) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587504) (lf 8560081975002093977638) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563877013) (lf 1144050653854679160) (lf 14563877013) (lf 14563877013)) (node (lf 136901614297269) (lf 117661971955796) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509721) (lf 6936651393026784149524) (lf 123709622509721) (lf 123709622509721)) (lf 8121098337)) (node (node (lf 123156108083344) (lf 1135030259721961500) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796011694) (lf 9298140911126400680014) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510288929) (lf 6789095455934860443670) (lf 6510288929) (lf 6510288929)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 837769590141796382) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 9372081014206750490710) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 6789149499130388987926) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3539315) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 138550008840236) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 6789122472035066576908) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 6789194540624220913696) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801187861) (lf 15301910628) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 9298122883533751631926) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609906966672) (lf 6125039686479826386958) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1745077) (lf 7674692312553558081592) (lf 1745077) (lf 1745077))) (node (node (lf 33537319477275) (lf 12482723868) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466222637226) (lf 136354072559706) (lf 104466222637226) (lf 104466222637226)) (node (lf 6510305365) (lf 7305631310497920057364) (lf 6510305365) (lf 6510305365)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 15435874334) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 972862188551864346) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 8560136009401529499670) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 1089564) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 139649654702126) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 8560081960708442816524) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 8560136014899087638560) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517438318590189256710) (lf 954875280248963148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 7896161328929044070458) (lf 103915996881045) (lf 103915996881045)) (node (lf 118761551593620) (lf 6789194530728616263694) (lf 118761551593620) (lf 118761551593620)) (node (lf 13872496543862660726840) (lf 7969930291925018607676) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4093878293) (lf 17046683676) (lf 4093878293) (lf 4093878293)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389304397) (lf 7969786154746709934100) (lf 8389304397) (lf 8389304397)) (lf 3440927))) (node (node (node (lf 1630343) (lf 3277145) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 1135020364117164062) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 7674485122781442850828) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803241) (lf 7674566195271317061658) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 954858787440328750) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 112162266251316) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893197967) (lf 8560226075896518934540) (lf 13893197967) (lf 13893197967)) (node (lf 7584161873) (lf 6936768495413189017636) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214797333) (lf 1117010364392734806) (lf 2214797333) (lf 2214797333)) (node (lf 104465954168982) (lf 136353133035596) (lf 104465954168982) (lf 104465954168982)) (node (lf 53332287348821) (lf 7969849201842958352398) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902529086)) (node (node (lf 1318945) (lf 1117009263874179100) (lf 1318945) (lf 1318945)) (node (lf 34638307647519) (lf 8855419052257054507084) (lf 34638307647519) (lf 34638307647519)) (node (lf 139653010899150) (lf 7305766418486741418004) (lf 139653010899150) (lf 139653010899150)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 1117018059967332382) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 6789077436038792790028) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 8560136011600552755226) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 12483338298) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914660876304) (lf 116560447045686) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595533) (lf 6936651389728249266190) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085497268139327664) (lf 7674701309857208188966) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7969822190145161576596) (lf 245788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116994424628740264) (lf 126458065109076) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136904298930389) (lf 5903651739295679725588) (lf 136904298930389) (lf 136904298930389)) (lf 3547567)) (node (node (lf 11476967587) (lf 1080990361923141660) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8855401042256591503444) (lf 13356277955) (lf 13356277955)) (node (lf 15101206689) (lf 7305604289999667413014) (lf 15101206689) (lf 15101206689)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 12482723870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 9372026973210245202010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273252903) (lf 6936768487716607623190) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 100067235512366) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 7305631306099873546252) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 7969786161343779700768) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840616371656237060) (lf 16107217008) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538930286629) (lf 9372080996614564446262) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107603027) (lf 7010483402019495477262) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 8560145035292481929272) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946378261) (lf 1135009369000722460) (lf 1946378261) (lf 1946378261)) (node (lf 104466155389082) (lf 126458870415456) (lf 104466155389082) (lf 104466155389082)) (node (lf 6107603021) (lf 6493992585651732906004) (lf 6107603021) (lf 6107603021)) (lf 3277077))) (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 17046683678) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 855785090914435128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 8560145016600784257046) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 25840603766799) (lf 119855693643804) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 7896161322331974303790) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758518798) (lf 7305739392490930634764) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194343) (lf 7969849211738563002400) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782161559) (lf 1117004866834595916) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930791) (lf 8265123232001670463546) (lf 34638441930791) (lf 34638441930791)) (node (lf 47834326425623) (lf 7969786151448175050766) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 7969930293024530235454) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636831121435) (lf 1008918473160097820) (lf 34636831121435) (lf 34636831121435)) (node (lf 1135011022429913260) (lf 139654083887216) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101288663) (lf 7231952420594004721684) (lf 15101288663) (lf 15101288663)) (lf 3178785))) (node (node (node (lf 335889) (lf 3473755) (lf 335889) (lf 335889)) (node (lf 15637881001) (lf 1035944469373550622) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 5903624713299868942348) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 7010555466210603302938) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957263) (lf 12080701492) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 119858847760436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 6124985643284297842702) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 8560118002699601379364) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972959257) (lf 1117012563281772634) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 117661569302606) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 7969885230639977381902) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8523849841)) (node (node (lf 10625756950164884652056) (lf 1117010363385823260) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 105015911309487) (lf 8855473095452583051340) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510288977) (lf 7674728321559367811092) (lf 6510288977) (lf 6510288977)) (lf 3440941))) (node (node (node (lf 1384593) (lf 3391851) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 1144046255204073502) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 7969669056758351577100) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 7674728324857902694426) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 13691314252) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849681) (lf 126456051843126) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573265) (lf 7674521152677973508110) (lf 123709085573265) (lf 123709085573265)) (node (lf 811059) (lf 8560118009296671146032) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 117653515780124) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116994424494424216) (lf 139652204838996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 7010456383720266088468) (lf 136904298930329) (lf 136904298930329)) (lf 3227913)) (node (node (lf 55528894275619) (lf 1135043453861691420) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 9298140914424935563348) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 6125039690877872898070) (lf 843875) (lf 843875)) (lf 3408183))))) (node (node (node (node (node (lf 286727) (lf 3227961) (lf 286727) (lf 286727)) (node (lf 88255274414891845003001860) (lf 981880382318559262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 9298194957620464107604) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134568224772871192612) (lf 7231844335302459260950) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 112161729380396) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 7231817308207136849932) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 6789140497428692369440) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 14362386518) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 8043699250522946633782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085556881) (lf 6789095451536813932558) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040021) (lf 7969840213335401267248) (lf 2040021) (lf 2040021))) (node (node (lf 120409073868939) (lf 138546786844700) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550600218) (lf 136353804124246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 6051252713483388846100) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195149))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 13690830878) (lf 127005875298467) (lf 127005875298467)) (node (lf 47834057990211) (lf 828743701940862996) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 6936804516513626652694) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 117659421818926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 7010501415318493364236) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 7305739403486046912544) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230218758660702340) (lf 16912523388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363464596172608782356) (lf 126456320278586) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5973385237) (lf 8560009904213916385294) (lf 5973385237) (lf 5973385237)) (node (lf 7986667575) (lf 7305766440476973973564) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477269) (lf 14630469660) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 126459138850916) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389353501) (lf 8560027921910960783380) (lf 8389353501) (lf 8389353501)) (lf 3227927))) (node (node (node (lf 122887) (lf 3424599) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 1080976068271767582) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 5682236762817187397644) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 6125039693076896153626) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81605370723237347941498886) (lf 119855827861534) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 8855473078959908634670) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448519) (lf 8560136003903971360780) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 8560181050895361425440) (lf 16040911055) (lf 16040911055))) (node (node (lf 963870386017198214) (lf 1026937272199315540) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730989123407855638) (lf 9372026955618059157562) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 7969822180245194080270) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1007675)) (node (node (lf 34636696870935) (lf 1008919572671741980) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564735) (lf 8855365009061525962828) (lf 1564735) (lf 1564735)) (node (lf 17114603727) (lf 7010609506107596963860) (lf 17114603727) (lf 17114603727)) (lf 3178789))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1135024762163740702) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 7231790286609372577804) (lf 15638012101) (lf 15638012101)) (node (lf 1007725) (lf 7305739400187512029210) (lf 1007725) (lf 1007725))) (node (node (lf 5436088337) (lf 1144013270459334708) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 138550545711156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 7231790287708884205582) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 8560226089090658467876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563877015) (lf 1135039056553410672) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 136353267253326) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043093) (lf 6124994653782087483412) (lf 136903762043093) (lf 136903762043093)) (lf 8389599345)) (node (node (lf 15033704600) (lf 1135026961187029020) (lf 15033704600) (lf 15033704600)) (node (lf 1144019321196298414) (lf 9298113889528636407886) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 794657) (lf 8560262109091584475156) (lf 794657) (lf 794657)) (lf 3506479)))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 981883680853491742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904068) (lf 9298140915524447191126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638241445) (lf 8560009908611962896406) (lf 15638241445) (lf 15638241445))) (node (node (lf 1812062219) (lf 3424627) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059277) (lf 125355869110316) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996997) (lf 6051252709085342334988) (lf 5167996997) (lf 5167996997)) (node (lf 7315693613) (lf 7674584212968361459744) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 15033475168) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 8486457137089800208438) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966728) (lf 7305604285601620901902) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2072757) (lf 8560262124484747264048) (lf 2072757) (lf 2072757))) (node (node (lf 119859250946186) (lf 12080021532) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559963) (lf 125358956118106) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 6936696429023057936404) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 14630469662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 792716006044074006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857454854310) (lf 7010609507207108591638) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 131953073193006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 6936768482219049484300) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584210991) (lf 7305757417884556427296) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830836371475) (lf 17046757502) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 7305649321597894688782) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121032761) (lf 7674728343549600366652) (lf 8121032761) (lf 8121032761))) (node (node (lf 4093911069) (lf 16107044892) (lf 4093911069) (lf 4093911069)) (node (lf 68723570810925) (lf 139653278580836) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389402701) (lf 6936768486617095995412) (lf 8389402701) (lf 8389402701)) (lf 3244315))) (node (node (node (lf 1171591) (lf 3178841) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 1008919572671741982) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 6789041407241773760524) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 7010483408616565243930) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842263877932630150) (lf 981879285827190828) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 100067638165556) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448463) (lf 7674737324360576057356) (lf 14027448463) (lf 14027448463)) (node (lf 16040714415) (lf 6936723459416915230756) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214797335) (lf 981902375437156438) (lf 2214797335) (lf 2214797335)) (node (lf 101717107859607) (lf 119860458373196) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 7231979438893234110478) (lf 14430036119) (lf 14430036119)) (lf 1024061)) (node (node (lf 10551816850933027127310) (lf 1008922871206674460) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 34638576082975) (lf 8265096220299510841420) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114521807) (lf 7969840197942238478356) (lf 17114521807) (lf 17114521807)) (lf 3309861))) (node (node (node (lf 1384583) (lf 3359079) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 1135026961187029022) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8559955859918876213260) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 7305757414586021543962) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 1008906381149601846) (lf 11879456911) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 9298239976024551850036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298454544) (lf 5903633721598635327502) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8892402629997261095088) (lf 7010591501604692099110) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416458905) (lf 95660598870044) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297257) (lf 119860995244116) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 7010438369321756573716) (lf 136903762043081) (lf 136903762043081)) (lf 3162371)) (node (node (lf 1335331) (lf 1035953265466703900) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298414) (lf 9298239990318203011150) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510223393) (lf 6936669408524805292054) (lf 6510223393) (lf 6510223393)) (lf 3260721)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 12214255646) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377247941) (lf 9298167939321234718810) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062977070777794724) (lf 7305658333195195957270) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 139649520484396) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448781) (lf 6936696424625011425292) (lf 5436448781) (lf 5436448781)) (node (lf 16980517101) (lf 6936768493214165762080) (lf 16980517101) (lf 16980517101))) (node (node (lf 83417800140907063963435012) (lf 15301927012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 8486529194683838267446) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906933904) (lf 6493974567954688507918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523817079) (lf 7969840217733447778360) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214830107) (lf 954865381221548060) (lf 2214830107) (lf 2214830107)) (node (lf 104466222637210) (lf 138553095848026) (lf 104466222637210) (lf 104466222637210)) (node (lf 6510305357) (lf 7674566191972782178324) (lf 6510305357) (lf 6510305357)) (lf 3178773))) (node (node (node (lf 106501) (lf 3457359) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 16107044894) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 972865487086747680) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 7231979443291280621590) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046280383705464964) (lf 1105948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 8855355985369596788782) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 6936804511016068513804) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 7231979448788838760480) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546404981246148614) (lf 963882479503720524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148056213) (lf 8043735281518988918842) (lf 12148056213) (lf 12148056213)) (node (lf 1761367) (lf 6936768483318561112078) (lf 1761367) (lf 1761367)) (node (lf 16712016089) (lf 8560226102284798001212) (lf 16712016089) (lf 16712016089))) (node (node (lf 4093878285) (lf 927853678659469340) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021045) (lf 139653412798566) (lf 139100906021045) (lf 139100906021045)) (node (lf 5704884253) (lf 8560081965106489327636) (lf 5704884253) (lf 5704884253)) (lf 3473695))) (node (node (node (lf 598023) (lf 3342681) (lf 598023) (lf 598023)) (node (lf 15637749925) (lf 963886874261880862) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 7969633027961332547596) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063176) (lf 7969714100451206758426) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973581) (lf 1116988374025961518) (lf 1140973581) (lf 1140973581)) (node (lf 131404458746023) (lf 113261777895476) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040714439) (lf 5534689832924518449166) (lf 16040714439) (lf 16040714439)) (node (lf 7584161841) (lf 8560081973902582349860) (lf 7584161841) (lf 7584161841))) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 101167352037526) (lf 138552156323916) (lf 101167352037526) (lf 101167352037526)) (node (lf 66526426882133) (lf 8560145012202737745934) (lf 66526426882133) (lf 66526426882133)) (lf 17114718399)) (node (node (lf 53328528793629) (lf 1135023662652096540) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216672815) (lf 9150566957436944203852) (lf 69823216672815) (lf 69823216672815)) (node (lf 139653010866382) (lf 7674701299961603538964) (lf 139653010866382) (lf 139653010866382)) (lf 3309863))) (node (node (node (lf 1384581) (lf 3506535) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 1080990361923141662) (lf 12550758563) (lf 12550758563)) (node (lf 5302214667) (lf 6936651388628737638412) (lf 5302214667) (lf 5302214667)) (node (lf 109412288176133264657432618) (lf 7305766421785276301338) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 12483354682) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 117659958689846) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858316945) (lf 7010438366023221690382) (lf 114912858316945) (lf 114912858316945)) (node (lf 974947) (lf 8560262118987189125158) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 112155286552604) (lf 1269787) (lf 1269787)) (node (lf 1116994424628740248) (lf 131955623329876) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709622493337) (lf 6493947549655459119124) (lf 123709622493337) (lf 123709622493337)) (lf 3383707)) (node (node (lf 11476983971) (lf 1117019159478976540) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9298122900026426048596) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 7674539171474529533974) (lf 123709622460577) (lf 123709622460577)) (lf 3473717)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 954865381221548062) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 9298276025712291807322) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 7010555464011580047382) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 102266258800686) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 7674566187574735667212) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 8560081971703559094304) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 16107233392) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538930286613) (lf 112162668904506) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 7231844330904412749838) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 7674728341350577111096) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537051025421) (lf 13690830876) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 8389353557) (lf 6936714443421567451156) (lf 8389353557) (lf 8389353557)) (lf 3293461))) (node (node (node (lf 1155205) (lf 3211601) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 927853678659469342) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 972878681226281016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 7969876227838769135638) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43432789811215) (lf 136348368306204) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122169870) (lf 8043735274921919152174) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920480632667160590) (lf 7674674273965792755724) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114734831) (lf 8560145022098342395936) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145171) (lf 1144026464598868044) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930775) (lf 8855419042361449857082) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426780905495) (lf 8560081961807954444302) (lf 65426780905495) (lf 65426780905495)) (node (lf 136904768684216) (lf 7674737355146901635140) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 18144022421519) (lf 1080976068271767580) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150198964) (lf 138555109113976) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101288655) (lf 7305739396888977145876) (lf 15101288655) (lf 15101288655)) (lf 3211553))) (node (node (node (lf 598033) (lf 3490139) (lf 598033) (lf 598033)) (node (lf 8560118009301034123428) (lf 1117009263874179102) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 6493920523659648335884) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579047833768) (lf 7674638252865355120666) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214731789) (lf 918833288956182580) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 6493920524759159963662) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 7010609514903689986084) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5973155865) (lf 1117012563415990362) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 119860592590926) (lf 31339772813353) (lf 31339772813353)) (node (lf 103972048106303450790821912) (lf 7969930266636251168782) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 8523849825)) (node (node (lf 10625756950164884619280) (lf 1144031961552699420) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866551) (lf 9372026965513663807564) (lf 140200551866551) (lf 140200551866551)) (node (lf 794713) (lf 7969876226739257507860) (lf 794713) (lf 794713)) (lf 3522861))) (node (node (node (lf 1646737) (lf 3441003) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 1144052852273938462) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 5903651734897633214476) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 8560226083593100328986) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 13825515598) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 131953610063926) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 7969669057857863204878) (lf 132505178595473) (lf 132505178595473)) (node (lf 679987) (lf 7010609521500759752752) (lf 679987) (lf 679987))) (node (node (lf 50029859659787) (lf 119852807471132) (lf 50029859659787) (lf 50029859659787)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843240136) (lf 7231817312605183361044) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3260681)) (node (node (lf 55528894308389) (lf 1144050653250650140) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336097181763) (lf 8855446078252865290324) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 6493974572352735019030) (lf 1876069) (lf 1876069)) (lf 3424567))))) (node (node (node (node (node (lf 548871) (lf 3277113) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 1080959575597105182) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926090784102505085681668) (lf 9372026969911710318676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 7305631311597431685142) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 116559775957036) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 7674539165976971395084) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 6936714450018637217824) (lf 8389533805) (lf 8389533805))) (node (node (lf 3422773267) (lf 14362402902) (lf 3422773267) (lf 3422773267)) (node (lf 1080961229026328720) (lf 9150503894947532996662) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579089) (lf 6936669404126758780942) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039989) (lf 8560136023695180660784) (lf 2039989) (lf 2039989))) (node (node (lf 102264984453258) (lf 139646432690204) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 138552827412566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9150593986187708924056) (lf 6125039689778361270292) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3244301))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 13825064990) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 828743703551475732) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 7010591492808599076886) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 119858445107246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697860) (lf 7231862344203410636812) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 7674674284960909033504) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 16912449543) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363464594523139899412) (lf 131953878499386) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48933972254741) (lf 6125057700878335901710) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 7674701321951836094524) (lf 2039929) (lf 2039929))) (node (node (lf 2214830101) (lf 15033171996) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860077) (lf 131956697071716) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510256205) (lf 6936723450620822208532) (lf 6510256205) (lf 6510256205)) (lf 3277079))) (node (node (node (lf 188423) (lf 3473751) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 1117004865827602462) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 5903597691702104670220) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803303) (lf 6493974574551758274586) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370723245044590043142) (lf 136348502523934) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155303) (lf 9371981913024715604014) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967751) (lf 7231979437793722482700) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 7969930276531855818784) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870385950048390) (lf 1117009264746889300) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730988573316399126) (lf 113263388508236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384967) (lf 7010609502809062080526) (lf 14564384967) (lf 14564384967)) (lf 2072701)) (node (node (lf 34636696870927) (lf 1080977167783411740) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576148527) (lf 9150512914241415659596) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698602703) (lf 7231970434992514236436) (lf 14698602703) (lf 14698602703)) (lf 3195173))) (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1008926169741606942) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 7305577262904345001996) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 7969822186842263846938) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 12214902838) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 7305577264003856629774) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 6789194543922755797030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780629) (lf 1135043454599921784) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 138552290541646) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441764505) (lf 6493929535256949604372) (lf 119311441764505) (lf 119311441764505)) (lf 8389599329)) (node (node (lf 15033704592) (lf 1144034160575987740) (lf 15033704592) (lf 15033704592)) (node (lf 139650796044470) (lf 9298122896727891165262) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510288977) (lf 5903651740395191353366) (lf 6510288977) (lf 6510288977)) (lf 3522863)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1080962874132037662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289283) (lf 9298185951520720978006) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 6125057705276382412822) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9597722763) (lf 3473779) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 131952938975276) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996941) (lf 6125039685380314759180) (lf 5167996941) (lf 5167996941)) (node (lf 8389501005) (lf 6494001599448057430048) (lf 8389501005) (lf 8389501005))) (node (node (lf 84672462880915) (lf 15033171975) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959857203) (lf 9371900852629469298742) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 7674539167076483022862) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1876181) (lf 7010609525898806263864) (lf 1876181) (lf 1876181))) (node (node (lf 18143888236565) (lf 954862082686615580) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698504347) (lf 7010483405318030360596) (lf 14698504347) (lf 14698504347)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 15033171998) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217821735768226848774) (lf 936831194120192022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127558852591782) (lf 7674692293861860409366) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 112711552868493) (lf 1089543) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 7674638245168773726220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 7674692299359418548256) (lf 8523735143) (lf 8523735143))) (node (node (lf 47832447049751) (lf 927853682484691020) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622757) (lf 7822347331036307374138) (lf 12416622757) (lf 12416622757)) (node (lf 14564368533) (lf 8560027918612425900046) (lf 14564368533) (lf 14564368533)) (node (lf 8120901689) (lf 7969876248729490063420) (lf 8120901689) (lf 8120901689))) (node (node (lf 33537050976269) (lf 16643981340) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 131956831289446) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510190621) (lf 7010555462912068419604) (lf 6510190621) (lf 6510190621)) (lf 3277083))) (node (node (node (lf 1237127) (lf 3211609) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 1080977167783411742) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 6936615359831718608908) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 7231844337501482516506) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927837190414786694) (lf 11678031918) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 96218744414351) (lf 8486322028001467220020) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 7969885229540465754124) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762097385646) (lf 7010510435711887654948) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410071) (lf 981902375571374166) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761685827734) (lf 7305766415188206534670) (lf 118761685827734) (lf 118761685827734)) (lf 16980476092)) (node (node (lf 10551816850933027094542) (lf 1035944469373550620) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 69823216705583) (lf 9298113888429124780108) (lf 69823216705583) (lf 69823216705583)) (node (lf 123159933796558) (lf 8560136008302017871892) (lf 123159933796558) (lf 123159933796558)) (lf 3162407))) (node (node (node (lf 1646727) (lf 3408231) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 1144034160575987742) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 5682272791614206427148) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 7674692296060883664922) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 1116992772206690358) (lf 14026940559) (lf 14026940559)) (node (lf 91882494582086001678942224) (lf 102266795671606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461164236816) (lf 6493929531958414721038) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919390896) (lf 7674674288259443916838) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563942553) (lf 100059182252060) (lf 14563942553) (lf 14563942553)) (node (lf 136901614297241) (lf 123159530176596) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043033) (lf 7674521155976508391444) (lf 136903762043033) (lf 136903762043033)) (lf 3195139)) (node (node (lf 2617548835) (lf 1080989262411497500) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8043744303011894837332) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 7010456384819777716246) (lf 15101272273) (lf 15101272273)) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 954863182198259742) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 8855473103149164445786) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 7674593214670058078230) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 9298194935630231552044) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167947789) (lf 7010483400919983849484) (lf 5167947789) (lf 5167947789)) (node (lf 16175177933) (lf 7010555469509138186272) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980732527781374738436) (lf 15436128358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 9298194941127789690934) (lf 1482805) (lf 1482805)) (node (lf 8855446076609772716176) (lf 6789122473134578204686) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147479) (lf 8560136028093227171896) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 1008908577555300380) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844155546) (lf 139652607492186) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8389402715) (lf 7969714097152671875092) (lf 8389402715) (lf 8389402715)) (lf 3195157))) (node (node (node (lf 172037) (lf 3490127) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 16643981342) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 846773493613166640) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 7674701301061115166742) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891447050372) (lf 112159112134684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770711055) (lf 8265069182209072152622) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551622) (lf 7010591487311040937996) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735087) (lf 7305766425083811184672) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615582834835) (lf 1035940073541779532) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163456660) (lf 8265096210403906191418) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106587207) (lf 7010555459613533536270) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712016057) (lf 8560262131081817030716) (lf 16712016057) (lf 16712016057))) (node (node (lf 18144022454295) (lf 954875276826345500) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021037) (lf 136355548954736) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389304349) (lf 6936804515414115024916) (lf 8389304349) (lf 8389304349)) (lf 3490079))) (node (node (node (lf 598021) (lf 3391835) (lf 598021) (lf 598021)) (node (lf 12416589993) (lf 981901273039798302) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 5534689831825006821388) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063144) (lf 8560009910810986151962) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214731791) (lf 1116988374160179246) (lf 2214731791) (lf 2214731791)) (node (lf 131403384938639) (lf 116560312827956) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 5682263785514463297550) (lf 13893165199) (lf 13893165199)) (node (lf 62129454063665) (lf 6936804524210208047140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 1035947770123173978) (lf 5972893717) (lf 5972893717)) (node (lf 855785096552431766) (lf 139651667968076) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526963769431) (lf 7674728318260832927758) (lf 66526963769431) (lf 66526963769431)) (lf 17114710206)) (node (node (lf 10625473221738958618640) (lf 981902372551442460) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216672799) (lf 9298140910026889052236) (lf 69823216672799) (lf 69823216672799)) (node (lf 139652608213198) (lf 7969849205141493235732) (lf 139652608213198) (lf 139652608213198)) (lf 3326247))) (node (node (node (lf 1646725) (lf 3309929) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 1117019159478976542) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 7010438364923710062604) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 7674701303260138422298) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 981886982408585274) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526737) (lf 119858981978166) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178595529) (lf 7231799294908138962958) (lf 132505178595529) (lf 132505178595529)) (node (lf 974899) (lf 6936804530807277813808) (lf 974899) (lf 974899))) (node (node (lf 32437673631771) (lf 113254932398108) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150418326558640242840) (lf 136353669906516) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 136903762026649) (lf 6789095454835348815892) (lf 136903762026649) (lf 136903762026649)) (lf 3178761)) (node (node (lf 93469629776035) (lf 1117024657037197340) (lf 93469629776035) (lf 93469629776035)) (node (lf 13624729795) (lf 8265123246295321624660) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 7969687076654419230742) (lf 123709555343520) (lf 123709555343520)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1008908577555300382) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167501956) (lf 9298240003512342544486) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 7674638250666331865110) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 8855274920576303972398) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 7969714092754625363980) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 6936804522011184791584) (lf 16980484301) (lf 16980484301))) (node (node (lf 117110136283283) (lf 16644087928) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 116560715481146) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 7305631307199385174030) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 7969876246530466807864) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946378253) (lf 13825064988) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 136354475212896) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107602973) (lf 7010501419716539875348) (lf 6107602973) (lf 6107602973)) (lf 3326229))) (node (node (node (lf 1220741) (lf 3244369) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 954875276826345502) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 972878682836893752) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642313) (lf 7969930271034297679894) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 136348502523932) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 8265096203806836424750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 7010609501709550452748) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 7674728328156437577760) (lf 16175194319) (lf 16175194319))) (node (node (lf 819738705199775878) (lf 1117005966346223694) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772698647) (lf 9298140900131284402234) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788998) (lf 6936804512115580141582) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1024123) (lf 8560181070686570725444) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121431) (lf 1117004865827602460) (lf 34636831121431) (lf 34636831121431)) (node (lf 138551150198956) (lf 139654620758136) (lf 138551150198956) (lf 138551150198956)) (node (lf 17114603739) (lf 7674674278363839266836) (lf 17114603739) (lf 17114603739)) (lf 3244321))) (node (node (node (lf 335897) (lf 3539291) (lf 335897) (lf 335897)) (node (lf 1400875) (lf 1135023662652096542) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 6789068428839538032652) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 8560081968405024210970) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288473613) (lf 954862085975212084) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 125356405981236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 6789068429939049660430) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507191877809) (lf 7674692301558441803812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893333) (lf 1144037459715145824) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 123159127523406) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584074776) (lf 8560226076996030562318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523817073)) (node (node (lf 10625756950164750401552) (lf 1008926169741606940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551866543) (lf 9298276018015710412876) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288929) (lf 8560172037099036901396) (lf 6510288929) (lf 6510288929)) (lf 3408175))) (node (node (node (lf 1384601) (lf 3457387) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 98967589650476) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 6493947545257412608012) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 8560262112390119358490) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 13825531982) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 136351656640566) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556937) (lf 8559964868217642598414) (lf 123709085556937) (lf 123709085556937)) (node (lf 13651140118577370775602) (lf 7231970450385677025328) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 50031738740763) (lf 123151745007644) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 123159664394326) (lf 34638576115755) (lf 34638576115755)) (node (lf 8265118743802991411352) (lf 7674539170375017906196) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3293449)) (node (node (lf 55528894341157) (lf 1144052852273938460) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 9298167936022699835476) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139018789) (lf 6789122477532624715798) (lf 57731139018789) (lf 57731139018789)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p32694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186464a81971c9518660c781a31905162e492807300ee162c30c89170d7618ac82686e906921cf43828901080a23e4281890d0afe413c3ae892a8c33245c35d904d0dd20d246968705120216cc2f288f90a0624322c5c3c5124a1a242fc873f007a010c2c5861911e6233c1d18265061e0e043598d7d90162044451888710ca21fc300888d8cea123423684af11f11f8e293903e8c3300f4020826b05560e344599065007e41446cc81911b05162e82a82e7078a249434485f90e7e00f40218d7d11e6233c1d18265061e0e043598811101e221c44b87e310fe223415d86750c3211b425786ff11f2162c2d6846f121224342de88fc9afb17fc01e804104d60aac1c688b31afa41960898705120135f601f804320a236440c88d7ca0c71d1413283c70701367e039807103c132966cf8e8903463292830c32310d321a444387f4a0bf0f6c82ec3c30725416e01e804105f2099c153505990ce225c3ed50538cfe1bba7e5d0530ddd3d867db88109d473d8437f4d2f8d661c8c10b8fcb057d34b601f80431b220c7c7514d279a4e34bc30d8d2c9a231afc27c86e8991b1b0413883db05c93126646803d0082312406e8d10991b00f40208c8ca0af1af43ab5055807a010437590538cfe0a9a828c03f007a010c63685ff18c9323606b80d51919413e80b854706921cf2826c6bb0c5921c643888971065412e3ae890ca093221c434501d87ae2bba3bdc8950ef601923e1c84103b2205c3e144ed89da4074032504794020f3c50d5045858e08aa3d0c89b0f41410e2bd8084a04b05b4812488b913e222c37f43a7874e2a0c1d18a7e874f0e9c1d68ad0a057076481587a4a07f40fc08b9041909e1e5e44e8796a07f113c2b0503d8f7e077a81cc597207140ee5fb85b317a140e62d0859d179940de0808132a06b40d481b8bd90b362ffa81bc5930b2a2f3a81acc1517ae169c5fd503382ca04fa7d3c2f106ca20143f547859f4e1e12818c57b205f142c04247fd912e1ff2816c897111a1bfa3c6c89b0f1940ae44a87bea0531c8429f8fc10c3920f641e9027913a1e12812c0f70109408e07c8084a04315843bec0650efa214a80ed01d0ef5407e277885190a2407644a883e8f9322543e4418d82e202120c5c18d004a062a80dc2f90d820b823d9c3850f66163280cc35906a204340b181409fb708f410048458d963f6a3d9c8151032217a2a1d0190976179c2f68543039e211444b87b2a03320cc41a8897110e21143da85430bd6073a80bc6c30ead0d1e3928346a02b225c422501390c620da808c819102921ce44388729f7f1d141e58fbea01f020c1854fc38bf63f0a806c22705bd402e07680ca868f04bc1a35009884e1872803c195034e35ea802c25706f5400e27984daa00311dc2534fff88ca02127fecff707313fee3e08ff98efa01927fbc6810b21201644a880490f721ec44f8830901321844044ff58a3a15027f9c6270cb53fc634b86e89fdf21fc33a4fed8d3212042414feb8d32140c2564fe984e21a0a7f3c415094d3f9613b818507313f8e21b81e69fc31afc7c74fdf821a051a2c0c5530a8115f62be80810b010c1e12c830086070c1c03d830289071afc341447f890611fc01846218bf618827eec4771f993f6e1ef875690f30f843ab47758eea21e433a485d84960b1c18047718ee221727ecc89f10ad3f5e04f8183090a00c27eac47d08f200c27e9c02d03113f461db86a105493f3e7e388a69f9b1a8c7c747e78d3a3e3a3b9c7730fcd3f2e30f8fc98fc23f1e44b88709f8b099415d437586ea19d27e1c4270c413f064398887108d3efe18883809f7b099418883889f77146429f4fb982e20dea7dbc8870fc53ed611486c704593ece08481249f63014411486c71ed1201e1b28065100e1df6442877c9f5f0fcc21d4fad808209240f8820e9f570d2c1b840b1807a0a540584fa98f2e3e9e44e87bc84e71b0405c80b10d2e025413986829f4b00fc38287070251131e22d84c70a213e8e2f986ee9f4300fc0b480848c5318a43414f9f83e20834388820a9f3b0cdc38387111f37095432d4f9980a60fdc23b84389f2f13042f7850e9f2b0144133826904553e4e75b844b1d793e4626883f708713d167a28f91087e10f426283f3094d3e4622c845b094d3d162688f449f1f09ac3414e81846e08f47404f8d807a0a7c25180b49f17014412680849f13042c0904f87830e06247c2c3911f07163c3414f81821605a40904f7f9ed602cc7bec2670d463dee23d86829ef305b40f04f7788b6131428a4f7580a6117c0424ec98daa1b647644f73865e0dcc381820e9ee30a6c7b54f6f86f21c1c1b84f6d9ed602cc35182a49ed700f405847c78fd222743e34f6780a23d9a7b4c24900a207c41164f67845a0064042482591362092406c4ff01091ec6406889f0f613d961e680bf03993d8e3a0871f07ae1d4a333c4690109198e33186670dfe0e047b0c88d112e203a7afc0790afd144e451880a8a1b143403e85129e9f17e43468f4e9ebb11ec2c84f5b8d3e1d3a7acc17f07113d5e09781ca9eab22947a9c89f10193d4618783809e9f07fc3024375913e21ea1b9c37500fe0dca7a6c3f308b21c0c382841a9e971d0c0bf83849e93228c4504f478ee222aa0f3c6c7044e18c20f2c1e500f2079a7a2c3f70881195e03c807f0615195632a80830cad) (ReplayFast.packedGroup 6 0x218443b47ef90c21fba3eac8610fa91f3643087cc80272274009481d913a20723b6c89b0ed91f3e44d87ce8dff224c37f488391221bfa440c88f0dfd21f644486fe8ceb220c33a4781910219d23bfc87d0ce901963c080648ef31dfc03247778ef201923b7c77700c9004e3b78012902b205440c88ad0ea5227e1e8817f07061bf43a083850ce61bdc336875310af229444f88570b190e063a2838087131d141c443838e8a0e0a1c3c745070d1d4e3a087528b1b1d0c2c646038bf2180a302c5f90c0940fe029903e9ea301347a84d9f8d32367a819c04f2065402e026900a90ff1a5c43f48a18d2e228280dc26720353ec61248fb09f6b01447da40b181e602c27d9c03f1f653ebe0298fae9fa309ac7e84fdf809e3f7a7c8c0531f213e0601f8f809f1300fc7c44f8d81ea3e32835c0911ee108a6028822884570144115422d80a208b2118c051046110f6029843c8883014c220443b80a610ea21cc053087110fe029843e845f0144117420d8082083205bc03d016d02ce01e80b2824f00fc0934123807e048a090c03f0241033602680cc81a301340684141809e05020a1c04f0285051e0278146828b013c0a240cf809a033a064c04d0191032e02680ca816b00f405a40b9807a02e2092c03f024904fe027813ea0d300fc094420b8082082a108c0410421083e020820e8833010c20c44178086105a20ec0430839106e021841a883f010c20f5043809a410a767c73f1d9d00860208020a0b71a6482d4f4d80863d3243dc87b0ce91db63b68012a0cf039c276c44709d94196064809901361a0a82fc065022a1e5c3bc505d8b7e062a82acbb915620ba4549505198e2358c0cb8de68bcf414475785e71d6141462f685eb1e651f8e0ab803b0fc5413e7748ef7067e386a826c02d004a12227a3c6af0c3d20de3a086b509721d4c7a38836a08703bc2618f50a07f0fdc21d4f678982175a7a8c09b01953c8e13883db05c13bb6026805105bd3b3e3a18745167d0a0634681ff05013b3623784df0971367e17f880a86df0dbc6cf4e4f86de04ec1aa4e15991e17da702c16f03d5323e2bc9042979f323c4e08bcf0b3e2f5a6eac56f0a9d374e68e802b021a08ac1ac4d9f86da02126cecbb3084e2e1a010c06d0042083a6c3cc970362363a6becce31baa12d46e94d279d6e346c25a8eb89a3b013c0288358998f347470281c31c9d329600e801f0311323e64785b50b462fea647c9d50b362792624ca39174207544d8487f8d7e13cc377480b8d7e13f437748078bf61acc39182170c3d1a2634485f910ca1fc43028529064d00ce019887e8fb312fc31440679a5a35e2019c03320b61b04492873f0e0600fc01e8041062e244c4648689075a07fc03383bb11e63674651830f04c61f64451880b070e065c45947d98bf221943ec8603050218cc17386ea80cf00cc03388451255019e18b803320b6249446483ad0e06244c0ff8c4911ce019c1e180411dba0f5c46040678066249418b87031226416c46481ff1892005c0398067027e01d41b888e7075a01c40208077100e3d9c1e18ed71c220cfc7664c4984e2416c82f48078d82191c31682c7100d228601e80430a0612c2019c03310ff1c1c46c403380ce006403a8033045221fc4508073062e01d41b88067003208a401f8041119e239c48b83d5042e31247768da9063e3b3a624c75107d5228603a8033008601cc038803d002a006c450892b0d7a415c0f48fa30b7e17cc2e28301096212247c783e2914300cc450892b07c6415a457c2651ea122860338075003200cc114887f062e24943818073002e010448988cf1256239c48b86bd20ae085c09f88a111920eb40ff83c31d992286460803f007a01041358f8f05560e3445988a1121a07547228c8f032e361a450c06700ee170c2e289051f2223f409784271c2921fe323904c8067367c01947db850e1a0a019c7031226249418b807100ea00cc18088070fb60eec01f803d008223241d681ff1d0e328c6ce81a311651f6e038807506021a242fc83170b1624ac46483ad03fe233c48b86b704c21c6c43f83c520ba19fc37586330c06219443388a3112e21b43ed861f05620a0243fc6890e7e21fa446c6bf09f21bba43fc9170e36233c35b807500ce006411585f900e2005406488c110fe18cc30188a110c921fe48b80670036010403b86eb0d7e23f421d80bf1a4d201e32386bb0dd5162e1ee9056806724942c58ca50066201c46783cf11e5201e34485f90e7e00f402188cf11e61adc1d18265061e0e0440588111146221c432887f111a1812019cf23124a162c65286890bf20ce439f8071006600540338727078a22bc46788f30746099418780c90702312440588a310ca1fc4302860306460c9c2288155048e201a652ccc71e46233c4598d7d19493c8e82b892a994b00fc01e80411949331e1ee892b0eba22cc486903f0b72140c47c458b8b16415c4958067003201d44598cc70c8e08ac39b8350998f233c6638d7d87b22302664ccc91e5520d64438834999317fc7914cc7807e00f466385ff1bb233240d18ebc998f00fc01e80431ba23ad40d18cc68b17162c32389170b1618cc1e289250d1217e439f803d0086233c359904f11e60e8c132830f1afa0e02827c03d008209ac15386e7207e22ca450c8a311421d4a81fc03d008616e425888f89a5b)) (q (ReplayFast.packedGroup 6 0x4040b88ea100fe453475a915122963ae42508d8722a613cc259853500c2018c22184370cba197c75b86170bfa183c744831f022a1e543cd88250f9610c40088204a297111c8a55151a29a3ad42b3853502ca380c0b58d8f020205c4750806100c6110c8a88eb9088e115475b8ebd07e63ebc20d86270bfa183c7488e89067e07bc18f8135040a1f343d45151a29a3ad42b5856f02d605c40b2807900fe110c25085151b0e45448a9c5471f2545462508c97093e126437386db1d2e1a0c368848b0a8e017403184430c1645141a9865b005e18c411482af059e0bc468d87e90112409c053514f8ece2f0221bc43709e61972219c44322a610cc75c91511d1244ec8a744338886111c22684331d6d454e2218ebd1f261144219c433082e3ad28a8c4430a2e1b44750831f0dce3a5c3e3914f9d6a4536222914b8a8e3ada3e3c443083e105c2fe80290f8e09e413e80b5192d1f1e02e8063040e1f1c17940c5811203128a4c05d00c609fc17647ad8886114422784451d7a3aec75b8547087e191c2c24105820a060409987a50f59451e2a38438a28b182c295841aa287023c07480caa283024c07a80b2a27f16842d289baa27b07bc102821d0bfa185c32d4fff80863ffa89dc60f083d44e65728a93073e2caa89bcea3112144d606c80d71d3144ce04680c2a263039406d8d149b4300dc01d80391b4144be07682c91ed944b61a58144a257099415e4f7f88b23dfa894c2890601449e0f78200a24b0e944c64a8395060e7c1d0898895072a0c1d589929ecb0ebc4c447b1879a09947b287b10709448e3ae8bb8a24309ac1cc511f82d641a2603c16f214e15fa5eecc070b6a2f72876d0ed1771447607880b8a23705840a2511981d6033a88bc0910311445604b8188a2270f64888c6b70ea5443e0e18d1aa21b19ec1cc510b82260c92884c5bf1721441e28c90c6a1e30f7487890f28c0b1a2c30251058f121e6a881c079061144061ed90ff84e20e6a87ec22706b120f641e80a8a1f704340a04dd39ba608ac0138188a1f30c341a250f784c2430a87ac12f068943ce1ee8756a1e319fc1cd50ef87a22c9a876c75d173943ae235865ea1d307fc30150e78bf240b2872c6f70ea5438e1d18890a1bf26b41d090dea1c31c2c5ba50df8e1a2b8243cc6cb10f143761e682651129436e13382a8a1b3099c17050d7821a0d4a86ac2670d050c8e0ff83228c0b101430250d388e61ae425e50d1817e2d8a867c767176d433623f86829003200437f50cb900a0d9a451c0bf1145432635a8f62a18f04bc2a0c5550a81431609784270a8904fe0af813e9f2f1ae47cb50c3817e1ae415e4ffb9ff6075a860c77b0f2142fe041807f0b0d42f605f86b91d9942ee44185408b0304bc39285190b0142e634082a897e7147428d8bf29feb04bc3928ff4a16f11cc05f86b9097142d61888382a16705940a250b188ee173a857c07b00fe078a856c7570cfe0e4a855c6cb0ead42a61c88682a14f01f40f450a58e1e1062851c16d06f1428603c8516a13f05dc1c1509d871a062a83ec51920f9426e03c8586a133098c1c250978d9a1a0a84ac09901a1424e1358392a123024c7b5508fa0921802846c4210a7d422e210862aa1131b1c315508787e610e2441c84911054216361845d08d618aa841c6c30c6218ac127865ea103093c114507f880e205c032507d8aaa14fa83dc74107a20c3c3a9888b114941e604b80c8a0ef04340b1813ea0eb095c1b8487588e6147443788751fb2404c424858d097a070c2a2507385c20b8c137822ca0e31fbc3bc506f84e20e4a44fc3d1102a227a836c30f0705419e04b80d0a0cb18dc7edc68b1fb5411609a87a10edd3f9e34d8fe6a06f025c065503181de033a814c83510b540962a38584a033043409f50098ef21fbc1794fef84b21c0c32c4fdb880a18027dec2590cb93eae41990150a7d3e7e07680ce9f2f09844334f7f87e610f27b9c04b20cd13b602584ec8f671d143d94f6d809a41927acc5fb20513d1e28490309e8b347480c4273807a09ca697c0411f3d22be01e8f7e8ccb00f47b646638cca198a451c5fb1a5d227639090089137014c7a2489784a63dca44ac7451eb1224e2fd8f468c33069430c48918e8a22ba447c047206d22260289044910f095c812488580723f6a43ec1631f5521de1e38fbc825300f4094486d88ce3e5a1c2c745070918062fc8600822b00dc08a461d8bf61872101c0390405081601c8204840300e4100440980761022203c03b080d102e01d840a815300d405440a5806a0292053c035014d02ae01a80aa826b011c09a4133808e04ca098c0470261046601b81188183011406040c5808a0312061c0450185031e02280c68437012410d421d8092087210cc0490431046e01b811a881b00ec20642078072081a10fc049043d045e01b81168857012c215442d809610b2214c04b085110c60258430885f012c217461f8bf6187a431c8a310f920ae451886c8ff3228c3fc4821910a20823e5c8850f951e2644287888fdb22143f64829910a20aa40fc895103d1f4e44a87d28f4b22543d24799912a1e6240cc8951051200640c88008fef20643fb47dd90321f723dcc8190f71212643188488f6f218c3db4867910e3fba3f9c8970fe5208e44b8866902f205c4114855902e2152420c817108120be40b882e90c3) (ReplayFast.packedGroup 6 0x7cc75d82f10886106c38185470b05081e13e81f31d760bc422182071d7a3e4c22a84511d723ad41f982ef0836105c28287030b0d0bbe0778d1b01120fcc0f98ebb088614b43e8915d1b1e04042fe8e030832152c27a9086840f09f48b48eb5089a3ae40778d1b05de081c1fe916f1d6a113475c84451d6e07cc75d80630886080c0f78e910c4e1c3c8a943fd840e45a475a844d1d7203bc68d84451d6e09f40f98ebb088617f420091530c2e189c74881ef22bd081e1778d8f22d23ad42268eb901de346c04484451d6e01ec13e81f31d760bc402e8443040e100405487870f161e0c3e487ef22e6003c08088851c060c7c2a58ea10e76160a103d1691d6a113475c80ef1a36022413e805d00ae015403182070406459c3e287c901fe1db43c383fd0151081e1778d8f22d23ad42268eb901de346c2228eb700f609f40f98ebb05e2018c22181ef1d22189c8b78207063e3a8439d85870a1619728b7c089014201743e487871b0e0292177d1691d6a113475c80ef1a36022403d827d00ba0bbc07f800f22de1f243c380a9080245c48b3516f80f645a475a844d1d7203bc68d82ef001e03fc2228eb704fa07cc75d82f100c6110c4428203062e17f4200812522a6185c313915f1d21454e03d86590cb613f42b2843e85df02242228eb704fa07cc75d805d00c6110c8b780a50f0e1e2c3c187c90fde1e348b98203040e07b400881ef062e3a44313822b055e0314177915309661b4421f85650cb9454e1788443024a3ecc0168e03087a14d48a95173888a3adc02e805700aa018c22185fd07fe1db40f681ef1d22189c1158659055e1b44177516fa2de45c60f9852f1d7545be17881230216067c726516b8a6a15fa8b4d1690112346c0778eb9088e45ac75b516d8216048a8b5c44303e63aec1f99144a2d307cc75d852b0c1609f40f98ebb05e2018402e80630886106c20f802d07e6122c75b80a9088e1e1c75c88050a0a161c393873b1d420d9c18b831f024a363a8b3c27d01420bc402e806304061f243c380a50246361a8aec0a103e63aec02e80630a5a1f446c3800f22b3029410187cd0f151f4605081f31d76018402e851f0a5a363c6c38435814a441408b41f388a6112475c8eb70fa203bc68d81f3098a10d20f9c4531d721f4407a8c9701de346c07d8e9700f6113c75a84491d6e0fcc22b8ebd0886122c24c849f09ea10ec30b86230c4e1a0c74881f322be07b40f78e890c1e083c389841a83e709e413e8e890c1e07cc10647d1a2ce380c2278eb508923adc1f9805308a63ae422b8ebd05e2110c7ff824f04aa096c12c8e911d123a8474b81ef067e456424584a10932127c64b827d0fa2346c264843b0c461a0c04c80ca8fa3017403182b301121f4410c515987e6457420c443588ae3af42278eb508923adc1f984430832183c74485fd08a63ae4031843b22b2185c31380f501f63a4464b8e9703de0acc21a51678886114c75c84491d6e113c75a83f322ad10d613e821b086a080a8afc05d00c60acc044821b0fa302a481387d0a2af13142a6843885e30bc475d8449089e3adc75a915722be058c7a685dd22cd457e22182f11d76113c75a84491d6e0fcc8af841b08a63ae403c84571d7a455c8b48627098a145432385dd22ce1c4c1ac8372a2d30bc475d844f1d6a112475b84531d72110c2628faea2cf3a843978b9ea2cb10ec3218514a2c7361c2509161812202ca8abd15705e23aec2278eb508923adc1f984531d72115c75e807f0886457c20c85030e0a197a8afd15705e23aec2278eb508923adc1f984531d72115c75e8079088610548aec4c522b1456e04e8188a2b310ec3218510a2af0bc475d844f1d6a112475b83f308ae3af4221914d8c16106a3e3c06100c60814218811a886b1f3c3e244318f9a1e72178c4310f8e3ae42268eb5088e3adc7bf84551d7a0bc4221843522891f1e2f782f10f8e453421891558e6a15f28a9c06100ae01543d0876d026a07bc19c822d1d2145461f98f7f0c8a106a3c7c0890186029c813878ea29b13147c9514b9b1e018402e848b0942325c6c38089022e441405347c785e2131475b84450aef14ac75a44378eb21d845d042f1886205c475081651c06110c2198eb905e23ad422884451d7a3adc21f86271d220d5c19f84370aee15d480b8aff16061d8457c4437886e01e43e385ef0a291f1e28186470af910de0b58d8f00f2143c2ba852915e50bc621884331d7205ac6c781711d4201e422190871f260bc428785110aea1b44373913b1d2e3a2418f87c685e30bc4017843108663ae40b28e0302d6363c08081711d4201fc03084a10822361c21b87870f32045418b831f041e3a2221bc16b086210cc75c84a11b0e325c178848b005201e402e80a70112032c68d42f1888610c48438f9308663ae40b28e0302d6363c08081711d42018402e8063086e122c2508c971b0e0bc420d85fd0c1e3a2418f81150f361e243e580a700160812178c16b086210cc75c84a11b0e325c2458443210e3e4c0b28e031b1e040403c807f00c20174031851f082a15dc08b865f0f361b4437387ed0f123a5c053808701120bc468d82af019910de03c850f0aea105a219c443088e113475b90871d6910c60b58d8f02e201e422185670ad610c4219850f1d72111c2268eb71d6a0fcc20b44318ade0594701816b1b1e))) (q (q (ReplayFast.packedGroup 6 0x3ec28a820381060c220f9c6c7044e18b208dc6790d020a92088c49b09461a0a050c157020214e409a40878b0a0086382857e8017110c02e806105e207cc75d800b1d2e008407d80ed01e63ae468d8c97088e11340448eb71d6a0fcc04384170a3e14b46c78d870222125405387870f32045c07f81010282380a043c44303e63aec0058e97004201ec07d8eb9089a3ad422a8ebd088e3adc1f98087014203cc25685471f31028630486e3083615cc32f40878916002c74b802101f63ae422a8ebd089a3ad42238eb701e6325c0768d1b011201ec0f98ebb05e2018402e84430a8e3e442bf85850a3e14b420a873b1b1e361c2568ea1014e1a8c3c3879902360c5c18f82111d1100860058e9700423ad42288445089a3af475b8eb90dce3ddc0108eb5089a3ae40f985ef1d7500860058e9705e2010c0108eb9088e115475b8ebd04b23dd2010c04300163a5c178844300420964042844303e63aec0119144804307cc75d82f108863e4c1f9820301423e4c101848b00163a5c221804305e2014c04282511d12092c74881ef04ae3a840108c971d7a07cc75d806100ba018c28f852d1b1e0bbc18f87c7023618e43ca879b0f9e1e2410d80a7055e021c0448d1b09920332101c00b1d2e110c02182f100a602141288e8904963a440f782571d420fcc0f98ebb082e106428f852d0bfa363c177832c8017080c75b84471d72002c64b84451d6a128407a802103e63aec17884430bde21b428b850f0db61b8426686831a36024c05a828d20363aac3a7874d12522ac47ff82b3049e3a42196c31f0f8d0bbe6c7916303363932101c1f31d76151c101420790e62202101c207040607cc75d82f1088615fc7bf8eb5089a17bc75c42078406002c64b8021007a07cc75d82f1088604442c191510c9a3ad47ba844d01ea3ae2101c1f31d76080c75c82070a8e10ca13fc6090831081e0f98ebb04063ae42268eb5040e158c7bf800b192e00843138e910c46113475a83f305ce110c26b8d1b05c60acc36c8aad0c8621fc20c420784063ae42f082031d72113475a800b192e00840f98ebb040e15947bf86470db22e72103c1f31d760bc422181110b09080e26281f31d76151c0058c9700420bc401e80f51eea07cc75d8443087e19342f785848043110c75e8f9308aa114475c8eb509420fcc20c870f082d002e0f98ebb05e2110c010800b1d7a3e4c22a84511d723ad41f984170143151c007c57f09e210e2005c021001e002c7448041014207cc75d82f100c20174031844304aa080c75a860f227607b4011802f07e60214107820d1d6e0c5c13c84471d7203bc2828d1b1b0e161c04480a50e4e1cec3c390cb1d41080e0058e8904aa008402082e705e211142268eb71d723dd40778d1b040e080c31186271d220b8c1598aa308062aaa101c20703e63aec010800b1d1209541788041088a3adc7ba844d1d72080c02984430cb23d1c27e87ac840f002c3068e888407111475b81f31d760bc422181110b0507b6307841a804307cc75d80211d7a11442bb41258202045a088c1f30a8e3aea010c00b1d1201040f98ebb05e2110c12a87350e1e14ac389865b1d6a0084108820f1f5a185c2268497010a09e40f68e911d7203bc27a400f83e63aec297800b1d120bc40078eb508a23af4091805784aa00ac19a80558c1a083a007c00b1d120bc4221800f1d560ccc092802d0c26106a007c00b1d120bc40078ea1065a41a2007c0551c9a022c02e819d04fe02943c587ef0f0e20140058e8905e20184031914905e60abc007836706ca0c5c19c8fb3024a380c015833f1d220924114400f8da2110c393800e80ab0bc408591710245003e31f8ebd04aa183c32f400b83e63aec178800b1b1e003c726810b0a5e048a007c19f001e3ad4177827d040e002c6c78111049e3a440f7805d00c6125c05587870f061f244428203062e0ffc178805700aa04847c480ff0eda022c726400f85de09f4103800b1b1e04441278e9103de07cc75d852d05e201740318443024641a4016810b062e105c72682010916022c3e4800e822300fc0f98ebb05e2110c7ba80851d6e007c2228eb50a5a048a005c0a10222361c005400f8f0e02a2005c2ef040e09f4178800f03de002c7488051049e3ffc2948eb4801f003c177820704fa0bc41fe8435063e3a8412d85291d6a10c47ff443580c2017403182010f9a1e743c5811500120292218c05d00c6110c02680231a36106c04485fd22b10ff6007811105de081c13e82f108860ff42188eb7088e111475c8eb51ffe013c02680231c06346c20b81012295003e177820704fa0bc428f83fd001610c475b84451d6a3ffc027804d1c06346c08080890fa1002e030805d0016003c21a4431840e0bbc178805304fa0ff47ff8eb50886021400b81f31d760184218879b022e0404701854b028113d68af8d1a8863017403187890f9602ac200820287fb0184031824f04b63a4475081ef063e046c218820085df081c13e80a103e63aec030805d00c6110c75e8f9308a23ad41f982ef0a3e14b46c78d8707fa1e1c05280ab0012002c245811708321e6c2fe87cb04050ff605081f31d76114475a852d1b0e363c28f804305e2018403184430f321f4c08b811b01fe00240078101063e45747018ea10c72152c7c581431d220ce410e42ef9f263af42288eb507e6) (ReplayFast.packedGroup 6 0x4246d6806300be08cc07f802b047208fc1238ee91da63c1c11686270c2e3c041f891dd085a0c5c8bf882680b708cc0849227066e00ac388820d04f200b49118f070e2607b477f8ef704723ba438383171b5a043472c805f00b603fc09b834f1dfa487c74a818f037604547d481d6a43f08e47748ff31e0208cc90f84cf803e005c042865f107a03ac07c86d1195a34d478184b5099d489e9118f070466489c1a68ee9243208d4769522782c608cc7b74101820234d2912c0f11ed5488e12082471da60cbc77b5221819634d290fc06300be03fc012807d08be11a423584651e023c0c7828eff0a4e04643cd88210c7248762458493243702cc656521980560cbc02a421584661e8441280ff005614e409a842f0672185c10a87bd845a3ba22f5c157005a485407f81170f2e1ef402d85eb03bd485e0de81b91c36043472c52158a3e149c20b8efea427038424980a6a423022c053520f888e10a2815c14d036e40ac099520d8b9e17443648756a397118c042410185a63bf2006c45d087100262f88e950bde483c2ec851f001214ac7818cad0356039477f844d001a1ef40ef40098202396400483ee820317c474a85ef1e06039490785d90a3e47e470d87c3020248323e1c1bd07df3ddc69a41018202472a004c5f11d2a17bc78180e5241e15c42b185d90a3e06e40ca81d900121ef425984b5103a3c0484384391dfe0fbc2268491080d1e4e04780e90165030e25080b2801b409c40e800c8013483c2f88e950bb2147c0ec87bb0f261e3424880c31dfe002429691cb1b591e4e90785f11d2a176428f8793018600248e587c31b5a11342968efea41f17c474a8153241b14bc6d647938f261e3442087bb09d201840ec520b84b60dea006c4970356101c00680a685e3012c1785209802e007c0425207802a00740425205892e029a901c047036e3fea8b5c04702961dbc8df87a10a3e45ac09a520187ea1062437c88b10de18828a3c467098a451a83fc04b07e241fa8ffc6c50c5947f61948f80a3f7024c04a8682a3f3152481d51f788ce05948fac5490afd47ce307841883db11940f6517d849245f28f8c4b5018547be0e19132a37f00dc8df51ed806e055c22991bea3d70fc430d842aa3d3022424980a893ef1a644fb503b82ca43ea81cc0e91ed520f601e80f10109133e22680db0926022441e84ea8987130c2678682a06b40e481a4d118d26344281ad035207616a42d68bcaa07340e481a4bcf979e479e8f391e90b6e16cc4dc51e9a3ce272c2dc8bcaa3cf16942ce85a1136d0b1616282cd0d054796221807d103618e424580b2a3c714e4099410382060c7c08a51e180f2020428a86970a1d477e22f8627207d47763068faca3b705942a48140a3b3134c7a85033821a40ca8ebc23f067a0d82853c4d708713d7e03e8f5e86cb05bc8538364a3ab08d40f78204a3a7135c81b51d190523fe40008428a39f1a5c25751cd81320b1406651cb834e07647d48116a393116426b90868ccf03ec33346198076113c7fc40c1811a03020c9c61918b2064c63051c78e1a1c2410751c5854a0aac07980b2980718ec60151c38c762e928e0c34d045946fe7fc879b022d46f6074808f019146ee1a490d8a373007403480b2a36f023c06651b580f601e41bd51b38102020c1bd51b182c207828d7c16720d146b60858126a35718d45d849ed8c7618f44f651a982be46a23c2c78503b146a60848120a34f144c3f851a5804a02ca8d1c14d0265468641087a6a33f16645b6519d81660094090519b93e618dc4f7519984aa0a9a8cbc4cd228527de17f86ee93eb118420c49f193e227dc31a89f4a32b05a4834519388c203d42508516a32322947a98382a31f08b416e5071a0e20bb28c6c0f50a1d462e129820ea3130be43754f73896a3dca8c3c85f20220e0a7f9c45f1fe51df63be855aa30b19dc33d82e0a30705942a5845d0b053fce1278ff2a3030fcc20d517f8f2e04528bec1f1041545ee0798f6aa2f309d41c950818c62420431551778d460aaa8bac16b1f1145ce07980fb095545c634b850701e212b28b7c6e50dbe1a0a702c0f71c0945a628e858c8de71aec32386e88de31bcc33b86f0a2cf1a5c28186e8913b17ec44e5163839234628afc6d3096d40f63bd903ca2bb409c3f4515990ce22028a9c465083d45461868862a29707c4114514989e2400289dc47b090a1062881c3d71ead0826104869d0549432e0b780f903d13ece2fa81e2801f003c20b4f93833e070c3c74201863e08027bbc08f01d23dac0599143019211dc36683fe9e8f057c555c1230e26048240cc0db014e1e1c40c84b50851221636382dc90db149c08081188fdf19dc33e84aa8faf18c432c44b1896219e425447c381ca1f0c27447d184ea0e623e3c11506c220243ce43fd888a0fc408b83fd080d1f160b381228f5b186c10d842f105e1f5a304c03501c21dba24fc46509861a0c304849f08311e2e06e8035008e04043bb87970f151e6633d868109591b8637086db0d051e2e0d181168f0707f4205427f88ca1a5c13f464d8d26196a31fc82f0f5518e629383f1080d15de03f858489fb01e42c244f581ea145221fc1110a2d10d603f910288670c2412b82590e7910c622f843e880719dc33e84ac87ff1a8c86a43fd902e1e7a1b2c16f0b090cb6041807b0a290bc6225877a85df)) (q (ReplayFast.packedGroup 6 0x11c01b805701fe009401583f10a4e02f44368317041e17f4205881b103a20943d080630eed02f629c804700ae03fc01287950f3620943d08ff900c710a48f180d3096602f4910405f83ae017c6d6814b008e00dc02b80ff005611ac0318eff07e204043b78609104a083c389832f1f3a185c383842d0a6a225a080c3390256007c00b802b01a602140b8816f1dee413c74a833d0452035c08046098bfa0fc419c814b008e04ac01b805700561dbc0328825102e1024205848b0a3e182431f822d2466413a31fc46b0c2e191421685350b0518262358339025601e40b88ef7209e0cf411682291dfa185c32182d3085634d425984b50a223c0a0ebc449088a3c140318efe80bf36b40a58047006e015c02f8f0508d6018c77f83f10c12019440b81d70bfa14a420541d78056075c1074609804a007c00b80d3010a05bc74a80e501ae3c0c1aecd35099a032a119c46b008e015c07f81710e76482491180d30a6a41120ebcdad00be3c140318eff07e211ac0a580ff00560834389832f1f3a1c1c30b865f0d321aec0eb85350afa17bc37741d7826a18fc2164063805a14ac0f6405f829603fc015802d01421e8c3cb805f1dfe07b4307851f041e0c5c08c405f81421e8c3cb814b234221b42fe8317041d016e0a5804700ae009423484651e063bfc30491e51959015e015823300c6016c70d81d71dee08fc1238ed31e0e017c22f846b08ca3c047828eff00ae36b4914831706ba083c2fe91a080af075c77b82471e0e08fc02b8ed280bf075c77b82471e0e08fc769805703ae3bdc1238f07047e3b4c119802b00be01528d0c52707e202848d0840a842b05bc41e405f805a075c77b823f1da6091c783821503da3bfc6d682391dd2016c70d806300be03fc18b8f9d0e0e185c3138f0107e248a478288970a6a10b441387970a52046244bc5830afa05bc74a8529034e0ff424885ef1e050856389802b03ae3bdc1238f07047e3b4c119805483fb189411586c10cb9075e44b802b03fa075c119922d1b5a08547808c0f1dd208d4769871300a948b60b4811f1f4a0dda10ac215062e48b210ac1fd0a3e075c02d8e1b00c6017c11980ff004a04643ca879f0f4221549178eff246e3c1429c821523c6157425987270e260ddc03c816d01963a5490b8d34a46f11940169144a46b183c32d522f83fa075c02d8e1b046648a47828713245d48ce39d8378a4530fc4031805f245221b429385fd0f36208420541fda466225c91681fd1e02075c02d8e1b005a36b418b82330e2248ac77f92291e0a05c47b75233866248b2914c53900c6017c43685270f2a1e6c3cf8825104221542ad855d0e4e48a2918c0251ed548be0b8873b06ed48b60fe81d7005648b439b8372a45b08cc783823b1dd2489e1168fb50c5507f60fe8737112d303e313822c912f075c00b802b1e0e090444b8ed2905317a4781845b098a10e20fec1d703fa0dca3d5c2291dd11e0e8e98d348c0f077c0ee853183461f0c65641fd865e1c44769823504823ba47f98f0683af075c76982351dd200b41208f0703fa189c91387371fe6182c38786070e12117c21d85c70b82131426884a7206907f60eb8ed304823c1c39b8f0103ae3b4c1208f070672016c70d806300be08cc07f802d03fa05c423592230a6a04d43d3914510523bfc1f8842d0c2e196c388920a83fb3c040eb8ed304823c1c19c805b1c36018c02f80ff1e0a14e409a87a30f4e1eac3cb881d105221543c1851f0ab6153c387870b24523bfc2988dad0232045c0fe85b1181d48a6031823307e210a421684070c2e137c32d84691e051e0e07f805b1c360ce402f8539026a1e8c40e879703ae3b4c1208f07245a48bc77f83f12452018c02f886d0a4e1e0a917c02d229b11948a65211832e4842916c1d71da60904783805b1c36017c01683170e220cc46d6886d1dfe48ae232841aa45346546d6522788be10f2911c17108d64774308c0090b09075e19c805b1c36017c11980ff0056075c783832f041e1c0c3098eff0c2214d409a8fb90f56215429a806300be3c14291921f8e561572308c1d7005608cc197820f0c263bfc2fe87031e0e08ec77483491dfa0ce402d8e1b00c6017c07f80251f723c1490f8f010c2204c40df81c91d2a34d407587d989ae032a308c02b0466083c3098eff0bfa18441058063005a1e8c40e8523081a124424b8f03195a116c145843d0fb210e290fc3f10a7204d43d1881d0a46102a0ebc32f03ad47760b8873b08d6160a0ebc2330056015202dc23303ae016c77b834d1dd208ec11a8f0724323b4a02dc1d700b608e411f82471dd23b4c8ee8f0683af08cc0eb8ef702c6489c1b85023803e005c2309022a2ff101c65685eb8916133e07880b283af04246d6810d1cb2017c11980ff005600b411c823f048e3ba47698f07045a189c78091dd0e2607b477f81d7010205940b08f051d2a149c0c783fd091617aa0ebc2471e0e08cc01582391dd208b43138f01005a08fc76991dd0e2607b477f83f1062e185c0848dad00c6017c07f81d71e0a149c08c8795104a10b429a814483af00b411f8ed3048e3c1c119802b04723ba411691dd0e2607b477f87070c1a042469782790c4e3c046d6810d1cb211ac2c184cf03ae063c74a4fa98e720dda0ebc233005614d40eb8ef7244e0ddc39b87031e0e083c1208ed283af) (q (ReplayFast.packedGroup 6 0x117423184671e023bfc78180bb0bd6016c412883b0da613aa02dc3f123d610ac7748617238100266d6801f017a00240a981571d2a08547824009817a075c02d80091da636b401b805701fe007c00b81fd04363c1423582151d2a0874042849f01a603a407a85351a6a3c0c90b8367111e386c086854b1cb23c040468447218247c21b3c7a30f421e5c3dd811703b2147c2ec8586843b007c10a8e9508d6075c01b805701fe00ac0b281711c363bdc18f81150f2a1e6c3ce878d0f421f3c3e588091f3a475c7808efd043a0d9c19c810104523fe415782d31a6a485c0638423111d0d9e07f8ef700ae1f1a10ecee9209e44f210dc1fd017a075c02d8dad00ae03fc00b8525022e1e543cd87cf10420ff420c848b06ce3bfc22786190c7210342038f010bfa004422f8f751fe6196c77486170436087415786091d2a035c0728d351e0613248db460982c205b482744199b5a016c0eb80bd0a4a46941fec05701fe034c07a91ed1e050d9e07f8525022e1e7c42a81d700ae007c2508f0323da114c06d85db01a6039469a855b1ffe3a5429a81611c3614e48e48f0083fb016c0048ed31b5a07f41fe872700ae03fc32141fd9b5a0024769805b01fe045c3ce88090e4e015c1b340bd80b600247698dad00ae03fc65687d903fa3c140ab81170f3a202405e872706cf1cdc77b831f06cd02f66d6805b03ae32b43ec81fd1e0a055c30480ff022e1e6c02b802d0c221e0c05e91bf23da18642248f031dfe3c0430584390cbe13cc20c40bda4123c140ab805d01ba038406a8e951e0602f469a460980ae03fc22184690c1246fa3c1c535195a1f6402d80ff1b5a07f47828157022e1e543d08611241204e470d810f026604d42a783390056474c6078d35209e485c0b68e948c2303fc0ab81170f36075c02b802d01a647b430c8f031dfe182c32f8507083107f60eb805701fe007c00b802d08d61cd48a28eff03fa386c0a581170f2a1e843088085093e034c8df84450a8e3c02308c14b00ae05bc8228e951e0211143c5449f8c22160a0fec46b03ae015c07f801f002e059404280d303fa46fc2228f01059f152c308918283fb043472c808b002e11ac00f8165010a01840a981551d2a3bdc106878301d6488c7818d350a6a152c78083f1103102f60b0816d017a468478040bd9c3611a43cf88550f2a1e8401b8025005600b429c80a1017a157482783f10e4e032c06481fd059e127c77f51a1804a459626480caa29b122c22185fd0802106477f47d99b5a00b428f87d91e0a149c8a68efe83af011c0eb8e1a8fb336b4016846b0a52451477f46438e763bdc18f81150f3a20241b3463f82e2482a02dcdad00b60ddc156801f042a0ff62928f04842b11ac10a405b9b5a016c1bbc1a71d29016e6d6805b00be386c0048377055b06c465640bd889202f2151c2a30cf60ab21bbc14b1da6015c07f8025003e00ac41e80f11ed605bc0b6866504f23c1477b8267063e04643ca879b0f421f2c8938ee904523e5419c862701423c0202fc01f021a39640c781971d2a32b40b0883c80b701f4221845f08d211ac2328f011e063c1477f815700b6017c70d405b88d63c142328eff08be3c041f884691e06110c03e80250a72016c412920f017712cc25a922080bf00dc02b8025021a39640cb8cad1eee02cc69a848b06ed00266d6805f1c36043472c80bb033600221bbc0db20fd02ee016851f03da14a477f40099b5a017c70d837703ae002474a81610176015c07f8025003e005c31f91bf1dfe034c0428f7508d23c0478183fd01c2122c90d437782aa486477b41d7805600b4025804906ee3c04774813d08be189c21e4009805600b43218dad00be386c0868e59031e054c05d805701fe007c00b802b03ae00247818469010a059409b8f050a4e0ddc8df856b81ba035c27dc3ef19590dde02580491e02303c774400983ae02ec02f8e1b021a39646d680e5065e3c140b2846b00110cbe072818f02a6015c07f80250a4e46fc02580451e0208ce3ec8d3483af36b402f8e1b021a39640c781530176015c07f802d00fa01e406980091e0a149c8df804b008a3c0469a854d214d00266d6805f1c36043472c818f02a602ec02b80ff0e6a075c28f8009237e1614025854b1e01075e02f8e1b0e6a15242c140bb80be386c016844303ae3c0431f8eff089e11347828f0302ca152c904843909f6021a02fc02d00be3c0431f8eff0176113c2268f05228e3c0a106c16f01f2482205dc05f1e0218fc77f845f1b5a052c023803700ae007c01580bb0ad601e4069876f0ef61e843c382331f3a3a5441e80f901d632b47818d3523d209e41058711041908ce39d823306720cbc1bb456b88be052c023803700ae005c015802d1eea05c477b90450f521e9c4048ff9020215ac107831706c141160b78e9502e23e7622f812b01fe00b42a3843d214e189c69a904f242e04c22b5c16f1d2a117c07280d71e0634d426484390ad6459205dc0bb1e091e0e03c883d01f232b42498f028177183402f8f010c7e3bfc22f8dad0296011c095803700ae03fc015820f062e21b43ca879b0f421f3c7fc80d3208a3e7430b86271dd2413c0878131043e02ec3c150458056225e197820e8c7f00ac016863e80bf36b4015802d03ae017c78280630c873bfc31fc1ed0c1e1c4c107460981c23c0a031c5390296) (ReplayFast.packedGroup 6 0x15c07f802d0a6a14e478084590872031c25984c50ef646fc781883f0aa6485424584e88143017c0048f0700b63c1422b80591b5a03fc00f80a11e0211640628cad107a05b42928ef70e620402062c0a11e02116402f8e1b008e0024783805b1e0a115c02c8dad006e015c07f802d05ae3bdc0b6920901a603ac3bb91bf1a6a409c06242d788ae03fc39885250203045c820855c8143017c70d805b1e0a01646d680ff020202843d187970a4a045a080cdad00123c1c02c805b1e0a386c023805f0202115c01b805700560ce415682d7195a102469a840d1e0612d406d842f105e0192206c0250185102601580091e0e0ce4156805f00b63c1422b80591b5a03fc204904f0c120dc418b9143022a12cc3ca8825085d102619c8009084200ac91342d780560024783833900be386c02d8f0500b236b416b82290812038406a8f031a6a408c169816d1dfa0cf477b4409808e115c02b80ff0a4a46fa16bc33900be386c02380091e0e016c782845700b236b401b805701fe413c304902306e23c0c18b80e120bd0ab630b861b0f79040622b803700ae03fc016807d01a603c407582f1237e32b469a8787018b485404480638916029a02fce1b008e0024783805b1e0a115c02c8dad006e015c07f802b00be3c0429c81a71d2a018c77f810101a603c407580f905e21dbc6568d351e061e4441287a1096a03142178135055e186c19c87aa80c7016c782853900123c1c22b80591b5a149c1f880631da617fc205881d109e487a080cdad004a040478180c3055904060048f0700b63c1402c8dad05ae020408043fd836236b216bc45700ae149416b43ef8e56157a02fce1b004a017c03e845b08b23c0c77f921d043a016c7828dad0a4e011c0048f0708ae016401b805700563fe43bb879b103a21b420683170bfa17fc1078ed285af011c01b820d05ae3a52106c0e504190b5e0238037043a1df42ec81e2843b038406d84fa80bf36b40d3805f1d2908362f4877c80bf017c29a8e1b0203011c0048f0700b63c1422b80591b5a00dc02b80ff004a007c0158525036232b47bb883d01e234d40b68f6b01663bdc398855d109a214c3d08ff9026a036c19c86091e063ed4114849b07fd017e70d804700123c1c02d8f0508ae01646d6803700ae009401684390966040402f820d0ef620fc26290a71e0634d490b8e950362176c65685eb09d1083601680c6820300b402380091e0e016c782845700b236b401b80570f4e3fe4063c439098a429c78180db1a69017e016843d08721b142598e1b008e0024783805b1e0a115c02c8dad006e015c07f802b02620ce426290a71e0634d406d876f0f1a031c15782290c59016e02c80091e0e36b401b805701fe00ac01680871d2a016c780845d02023c0c0728455041a017c0d18e1b195a011c3e1876f0f1a1e8409981310a6a0ce421c843d09661b143168229055e031c1f7420d80123c1c0808f0308aa021c74a80e500b63c0422e855100b236b401b8057005a151c21c84b3041a386c0868e5909ae34d40229217218244ca106c0e51e0200dc02b80ff005a30e461b80470ede3fe48df87a10f3604548538d35242e04cc09885190e4a14fc18688828203016c0558f00817b105c24584a10f1e32b2055c02d228d016e0438e9500b200247838dad006e015c07f804b0896016c7818467034e02ac70d81652412034c17891bf0f7e147c10691f6815700946d680871d2a016c78181a708ce01640048f0700ae03fc00f80170056086c05580d301ba040406b8085195a04c469a81710f521e8c77b87d50f2e045418b831f1da63e34105828b098646dc157821d05ae02f210ec46702221bac28840ab810e3a5402d8f03043636b40d380aa8437009490b8d35042b133407780ca817b3ba430d821e8157012c02b80091e0e112c02c8dad006e021c7fd8e9480b7012c02b80091e0e112c02c8dad006e021c74a80e51ff21e6c17887870f7e03fc01680bd010201e40b281711c363bdc10a8eff034e46fc055851f00b502ae0438e9501ca01646d680ff0056045418b831f1da6082c13c80ab195a1f0c2f181d8842b36b401b804b00123c1c225805700b203943bb881d004a085205ecdad006e012c0048f070896015c02c80871d2a03943bb881d004a02f490484631dfe08561f8921d0812012c02b80091e0e112c02c8dad006e03947fc879b01fe00ac2fe85ff1da6083c18b81a7022902f602b80091e0e01646d68037010e3a5407282f10f7e01f405e85d9041a181c70d420d8bb2021c74a80591b5a017c0ef40bd8096015c0048f07089601646d680871d2a039407f80bd1c36017c8df851f23e902f6025805700123c1c22580591b5a00dc0438e9501ca1dbc3d080bd067236b402c80871d2a0024783844b01ca012c01b80570ede1e8405e812b084200ac7b79227209d02f601b805701fe04c4298916a810f17c40f2406188ba05bc2a385f1010d016e245841680b300247838dad0056052403081530296055c0aa8e951c363c1477b810d1cb201646568197011602f477f81d71e020fc402d8f0303fb119c10641d788ba152c09ec739093d02f601684630a561ce420d85830e2204f47d4405b8926484c3c3881f081217f42ff88971da501666d6814b1c36055477b81571e0a054c74a805900c205240048f07004a007c01580f1107a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c9028efe8157001c781805b01563c1202dc08b00023a540308d350006042470d810b1cb2016c78080d7029a06dc07f802d032a177c0ec902b0f7614d43c68439096644ca02dc0011d2a018469a80d7000e3c0c00181091c3605340858e59036e011c02b80ff23c611243d38ff90c3200d477f8cad01ea016a045c0011d2a018469a80d7000e3c0c00181091c3605340858e59036e011c02b80ff08b6119c2308f011e0a3bfc8f186190f4d01860038f03000603bc02d8eff00c63c140308cad01161e8c40e80c11e020fc43c9844f0916148c20340c181de0094016845b09921e4c21d91b709361b1c1ff8f6a8117000c0038f0301de018c78281091c36000474a814d021639640db80ff005a04cc8f18535018a3c02030c003000e3c0c0318f0500b63bfc0848e1b00023a540a6810b1cb206dc023805701fe00b406e819100c2076430c87a70266478c29a88291e01018e00f801702d6119c042406180b63bfc01d80030212386c0008e95029a011c02b87bf0f821dec30c84431e0a05ac904405b800e3c0c00181091c36000474a814d021639640db8025005a118402d92091e0a065408e85df082e030c2458cad01ba022c3c280a680b7007c00b816b2395001e00380011d2a000c0848e1b021639640db81951161001e01680030012000474a80e50212386c0a6810b1cb206dc023805701fe00ac3b7878d0f4204c409983390a6a016c78080071a6a44cc06084b3055e10e41148081209e3e941bc40078006042470d80011d2a0534023802d0012039402b876f00b63c040858e59000e32b400f801701d20184782816b08ba0212030c0570006042c72c81091c36000474a802d0012053402380e5036e3fe43e085e9032a076202dc0030212386c07f80011d2a05340858e59036e1e8409883390f1a209402d8f0700ae00b40048007195a039400f80170056478c1568f0502d6017c69a80e9010a118c77f83f1085612cc8a1405f811a47c202dc02d000600240008e9501ca042470d814d021639640db804700ae03fc02f876f0f42016c0998f010a6a478c782816b08d61cd424f405f800600ac016803b00723bfc76981ed0c1e047c107405b88be03fc02b8003021639640848e1b00023a540168009000e32b4072814d036e007c015878d0f4204c409983390a6a303c21c904f09663e848f780e91a690026221805a800f064401a80e5029a480a000c003003e00b40b380071e060004904883d195a002402dc455089a114c02ccf071dfe45147824009821639640848e1b01d634d406980591e0212d40044059821639640848e1b038600d4023805701fe00b40308f0502a21dbc3c687a1226604cc25985350871002624a8f92800301f4001816703d600042f88f048003110c03e80071e06000c0b381091c36011c0858e5900ae0094016815100023c0422f84591e0e3bfc01d800900b214d40638ff910a61cac0f185d90a46158202cc03b0212386c0a8804700ae03fc09987a7043a3fe2004c1c30465000600181091c360544221807d000e3c0c0858e5901fe0094015853900b63bfc2328f070012000402c88250f42478c09a81c3067234d415680cb096610ba02cc1091c36054422180588013000c0038f0300b63bfc2328f070212386c29c81510886002442685db07dd016e0848e1b0a72110c03e802507e2016c41280bb0851016e01d81091c36054402cc04700ae08743b740078006059c0848e1b003e005c0fe80f920463c140428eff02a2110c234845b1e0e3c0429c83f10012206c29180068013000c0848e1b01fe00ac41287a1085a04d419c82ac800f000c015840b0bfa17fc7698335041d000e02b80ff004a007c00b8dad006e0024783805900b63c1422b805f021a3964106806302c2000c78180f92046021477f845b0a4e3c04025907f237e122c0cb921a800736b402d8f050a4a017c0868e591b5a066c02f806302c208340048f0700b63c1422b80591b5a015c07f8025003e005c8df81170096011400180070f363c0469a8789104203ac04284591dfe484c8bf4063841a017c0868e5900123c1c02d8f0508ae01646d6805701fe3a540c780631e0617a409c8eff0a4e0cbc3f191bf00f21c9c39880491dee3ba41a683788273043472c818f08ae015c07f8525237e012c0228f011a6a15348e440639b5a017c0868e591d2a063c10680091e0e016c782845700b200dc02b80ff005a0d74656808b0812118409c8777237e409c03192148273007c00b802d009601147808d35099203bc21c813901091026106805f00123c1c02d8f0508ae01646d6805701fe00b477f8527237e012c780845b22ad0d766d6805f021a396474a818f041a0024783805b1e0a115c02c805701fe009407a835d1dfe149c8df804b008a3c048b28d3486bb03d4206420d81a6017c00f8017041a02140b0856b1d290836106821d1e0508360408025041a32b406991971a6a035c74a82d78be6078a106c0d301aa0d72062c45b099210e2050c54d018d017e0048f0700b63c1422b80591b5a015c07f802d1c36011c02f80a11dfe149c8df80c50a6a14e478080c7818e116c78180e101b632b469a84d72285031622b872b0201028602f8e1b008e0024783805b1e0a115c02c8dad006e015c07f80c501423a542928117041a1e5478187a10436223a062c047006e) (ReplayFast.packedGroup 6 0x36b40868e59000201fc03d805701fe003c0088d35008a46fc0c781e11d29004601680010106000c29a90a6801f00b400380a11c35000e03080071c3604246d6800101fe000c7808009001e3c1c12a825b00223b4c77b8f05063e004c08c879f10aa1cbc2ae4013801e3c1c0018f0100223c140038e1b021214946d6400f801e3c140038e1b021236b42928063001e3c140018f01001201840038e1b021236b401b800100ae03fc016811702021e6c3988ef7049a3ba402480a11ff1003e31980031e02001c70d81091b5a000403f8083005a075c2a58ef7093e10e421e86c50c5a3d34381870704923bfc76985ff063e2baa004c0071c36000403f8083005a002478180131e0e115c2288f051dfe152c295800e802700b40038e1b00123c0c02e8061021236b40868e59000201ec02b80ff004a093c12a825b1dd23b4c77b831f00223c1429281190f361e243e5912723aa09e48a69211089e32b477f84a1016900460038e1b000201fc0418735059d000e0008083005a000c224844508960162001c0071c3604246d6810d1cb2066c0038e1b021236b401b80570096018400080031dd20924769824d1dee043472c81030f363fe403d80250ad63a5400880bb01563c0a008c0071c3604246d6803700ae012c030879b1ff215ac74a879d10121f2c3ca88250002000c774824d1dee0924769831f049e3c1c03f807b004a10bc214801107e2081477f8637018a0d8c69a8339019605142e081e88007012c03080071c3604246d68037000201fc03d805701fe00940018d350196032425982af00263bdc2668f030116023476982551e0e186c2178827105a20943cb87d510c221343b78115043e0d7c19c8641028a139c2a4855f1e0902360018d350096022c000807b004a032c2668f0300263bdc2598061000e386c0848dad00ae03fc18f81150f3608748e8408b800e386c0848dad021a39640cb808a8027000c69a8025000201ec06482af019612cc02b825304b63b4c78381ef0f59000e000807b004a004c25980bb1e06018c0038e1b021a3964046804b00c204246d680370002015c07f80ab1d2a485c06b8ff90ef601943e087af0f0e1e4440b81d900060602009c0071c36012c03081091b5a00dc000807f00f6015c07f8013002210a441388250f2e1dbc06b80db1d2a3c0c03181170a4a3ecc7824063800e386c0848dad021a066c72c4013809601840038e1b021236b401b810d1cb2000403d8057004a004c21784290c360fc47838eff04aa096c7698ef7018a3fe43bc879b0f9a040c031819719590316000807b004a036c06a80c48027001c70d810d1cb202340258061021236b401b800100f6015c07f8025104e2094009876f07e2036c06a8eff018b3c0c0618cac80c3001c70d81091b5a000403f808302ae05547828ef70e72152424f4007800201fc04180070a6a01840a78151018a3bda030c0070a6a0004041807f00c23c1424f8735000200b404180070a6a047406082491da600e421c84b31e0e04140308f05008e015c8a380c7214e04c47818d351cb2115486091ee823b3c1c08280070a6a00040308f05023e092408e81319da63bdc000808300fe127c016810b1b5a0cdc3828703063e106c77f85ff15bd047e0038f010a7a14ec78381051dee14d4000808300fe0184782849f025630e461b8ee9209e0974317861b03f2047408583551b5a1c1c38287030e022b3c5868b15162e0c644318688823b000409580070a6a020c03f80611e0a127c383870520d2043a082c0070a6a0004041807f00c2031609e8f04818310e48ff843c80c3001c29a80470002020c02b802d0a723c0421c84d5087a031c85384b3098a34d47818453018239640858dad006e1dec3c3883f00c20314126825b0c5901860858dad0002485c0308e94818b3bdc00385391e0200b400080830a6a10e42628f0308a6015c02380c7018239640858dad006e3fe43d3879b025603fc098904f0492093c76983371e0e0c7c3988a1110da3d3477f40c1800e14e4780802d0002020c29a8439098a3c0c22990a71a6a12cc06380470256015c07f81c322661e443d2877b026200e476982530492413a05ec70f0ca902ae000807f00f60b5a053c28b0d05022e7bb8cac80c70c7c89382791ed501860308cad092a06c404480a680c301ec8b090af091617642744007800e3a54000805f80fe01ec0f04007808e04ac000807b00ae03fc012802d029a017c72c810b1b5a00dc0308f0301ca00247fc876f0f4e20944478135037e485c77e8d3520f20b4c06591d31dd2413c2598f0104b6001c217406180be39640858dad029a000403d808301fe0094016821b034e468c3d190270f2e045c28f80610a523bfc20b848b094232b406e80a701124882030c14d034e03fc3d18797022e147c3d3821b006e011c000807f0106015c01684b3099a34d406b80bd1ff23bfc22784511e0a3c1c39a836680bf03fc0db91a30f421eec0ca814d0bca076a02dc1110165001e30d8f0680071764046807b0106017c781850f0916029c65684a11dfe0fc42228593080d000602b80ff0006042c0848e591c36000474a81b7029a001c78180611a6a035c046808b00b63c1403180f5195a06440558f010182468c082902b0f46409c2ca80a6818303d4656803502d614d424f87350bde3c1c7af82f10a5a)) (q (ReplayFast.packedGroup 6 0x2ffe1878265070d0a2e17c828a97ef02dc29f80950b2113ee0f6878b0ddd108e18884230a322274421415f82be13ea58bce971c3a06f469b489d8e8a3d4c44e485389e6214c3e04ab78d6e2ada58ac6c11ef92ade35a8ab6961b1b047f440a98112035405444a98d8212a2575c24b0601080e03e820295bf1b2c7be4acf8a02106a537c8850fe1284661f888493cf21fc34b874f0f820a541dc49d5a34e113a4e5c1770f612136426839a91630e3c341489d9092222a3e0c69709e61f0244bc4f308ee12aa230c461083d224e0bb8e4a911f06bc63e488987ba181e1db9092843f09ac10f421b843611ac30348858e32454243bc6c30c5521d635090d490df118c20f45418a321502111c5eb04463f5a436c50310c71a5c430c47b0959215636083ea90a7023c26d484fa3f602da3e3c4ad0f8e12ba426c26b07851f6628c87d8909319c437d8380908305fc0bb89e6905f04ac1098358905b16742db89e690531c9487a482788de219a412c6b910cd208602880530c61207e34082a6903b07c41aa481b83e208aa40cc69b0c291e060bf879a8abb1c842fd8473084e15743c047d98bf61f6240bc68d0c0120360ba83869013106c25847fb844e0d423f6c22706a914f60f9853d03cd1f8e65e849119711f7e040860780fe197a2fac17b14dd0a2e13386070bea0a2c15247d98e4240b230fc2bb1f92187a3eac6c30c591f463a2885910be40b4808867107111f3e23184168f4b109c43a83788f471e943d147b382fe11cc3d947cd808200f415147cb805200b40c345418e2e15023e3c4ff08351f0e27887c188ee12b23dec6971ef51eee8da8f788f5f01fc03c83008f5b03cc05a47ab8aaa304a3d4d0c30f363f643ef46918d22219a12bc25706011e9e1fa84888f4b14942948f1e8f4736ec2918dc08f4305a48b6479f84d60ecc1cc479d8766424a3cdc51b08e616323cbc5291bad129624e84a50d0507f62fd8723042e07f23cac4350c311e4677c85251b551e3e8fd80b28f1b471404882aa8f1703cc05c47898cee1e1e33e84a68f0b0fd420e478388c6106a344c69f2291190e32181a70d111dee1ed906e8ef300a47e9477787ea105a032c065108213a23b7c07d0e6302040f046898c86066c72346679b0e069c0d58c628c8735d40ca8d888c830934115463981ea0082310c1650281186e32b861981ee078230bc2271109184604a8f6a8c13027c04884ac8c0f0aa43c980c08beb0aa43c990d88bd70b7480582e48bd312141cd456b896212b40218fd48ac31ac421388750c41157642485448a9721cc310453f812202da29ec25b08be197a29dc6990ddd14c610b8343057613f67db87fe8133419c0688099073113ee084814089d711ec34b90a884df09bc11181f689cf11ec7e644d78a0a2032264c4850fa1130e879867f043d12a613386990d05127e22f843889271a642408fe080bb1adc05f805d0ea51216013802b0311116605183ab1945115e284902e889f0c3c1d0909e887f18f4601443d9ba608ba217c5fb10dd10b607a843e88571c94863442982123d1a211c725220d10661248d2e84670c44119440d8d86420202cc48500b1080611f82008817167c4c544098ec6448a1cfc39f2249101e2cb913e87e30eb47b2420d81e608320f5c25503d5075e12a81d680ab095402a43ef88ca47ca1bcc6b111390d9e1db912086c7036c89a435d81ce44c219ac16322590cbe38d88928633092c44442e38e8a21da094c1670251023e047903885b709248a542d782ce45b2167c0ed23990af622c918081d303a48db42ad88b2421a145c1f11f61097622c8fae8467098c1e58380843f0f741c9421d85f2436a10dc46b0b0d063612b818c841b0944148830a840b11a437382590cbd07f644587fb068507be0b4833120d107b607a80b883d7119491a41e9810601f418086c10615076e041807d0d9a1afc18441d981de133481b41d78c1e083a0c0c0f3004104f6076907882731c3c32f41358da21442099d0830ca904c62fa90ca824b008c20d411f8cee19fc152411d81f60c2a08cc7ed0f81045e00489df139616a44f2411584b2199a082c09f013a1a0a061c0f50185040e35f84770d2e1a0a080c183006103fe339866d106a21cc25b86d30c39032e0768f6c818f059c0f040c580fa13f2060c2e30cfe0b6a05dc6ad057902ae1ec80bf19c5028688187b9115a3d8a008c011094d023625484ad0d36460202ec05d0399022e075903680c70584030d0fb0b2101763db88aa80b300a401681870b21015e078802181223daa004c0090b2616642cb89d48027277c5fb85b7182900463518f6b0961003e21386371eb1002600489eb0b3a2732004c5a50b3e2ffa003c14b0249000e7fc88530abd00060048007001e3c1400185350002020c03f8021093d00260078f05000614d4000808300fe127c39a8f0708960022003c0111e02012c2ec800f1e0a01840038e1b021236b401b80570be2018c74a856b207900460078f05000e386c00185350002020c03f849f0e6a00b421e80c104420512007c0071c3604246d680110a4a003a008c44900130024780400f80c2001c70d81091b5a000403f807b00ae03fc0078f010096018c8df856b1d2a07a40038e1b00c204246d680ff00c6045c3cf8855000217642b0872b0e5e3c1c12d8ef6801f01840038e1b0212) (ReplayFast.packedGroup 6 0x19a45dc876117420e0c1e5875106fa0ce44d883e714720a2c23d85bb22e22e1c88d81e1025e059c71681b31ad936ee3af87590cd22ee43b08ba107961d4438c831106fa0ce44d883e714720a2c281869708f616ec2de84a7095a2d9c1569143101a06b4693428b8cd21d644d881770ebe2ee43b08ba107060ce46dd869905162ac41719011115a16f48648b669b7719a43ac89b10ec22e8438c831115260e942de880d16cd1e1e34b850308d6118c3c39166913b1a2c3014669870619a43af8cbd21bd19a6386872706720dcc1c1875f07961d441be866915c20d7c1f38f0e8cd31a541c1874e85bb099c36082f905b90e0e1c184370eb20e0c1ce83cb0cd216f46dd86690eb20e0c38c85bd172a0f2c4d8817b113a19ae80888ad10261dc428e87530cd616326ddd0b518772e540bd89b08cd31d641c1871906220e745b38669136121264448b668a271d7c5dc42df8d820b7a1c1c7610a2621241c18c338e162dba1c1c75f0a260e741e58719062230ec61986a10e1626845b68b7502f60e0c80888ad11122d6444682870206168c5a44c33862e30ca61dc70b0e1a2b5a424c7610a260e7438c83110e1626845b785bd16b2203451445138a261d644248a11972a167c4d8489d8b822e1a424c513073a1d6421b89b1109216f45b348498eb21c641888669901a28e2289c6690a261d7c5c8859f135919a633487610b7a02aa334c513073a1d7c38c831116c626b44068a348a271c34508872706720dcc34a839d07961d441be8c330a261afc44682f9050e0f940818683090219a41af8c3b1092203c85a8891131605ec55348498e320c443a287f3205a21a428d89a48cd32b6c2cd8ad28a2719a434a83cb0e32212444e88690fe23d242898fbf0cda1d4a44ec9a5113a267a424cadb113a2b52334c5bb07961c6418887450cd23efc424866d0ea6229c3f9902d0a3236ea334c3cb0e320c443a2880f20221fcc45686691b77268c4348ad898670df41dc4a118ec20d0a4f3c6bf142119a628c902d0cd21d4a444c6b50ea521a61888dba902b099c16f48078cf219f43754285850a0a4c34147f98a061bc2103c5fb040e201a3facd8f035a3712208c2e921ed0d1634d8fd50062104425340ab81562be41a1c869078a1c644f38cb918660f7c5178aa9102a0e741da89a715ba0d7c1868113064a1fd43f8883510e61fe4444834506862e6c09782130d862dfc31885cd0b9210845af8b8b017e434a40accb9134e3d6c40a4c3384c62e8c3af8c3317393bfe1af90f89dd309ac1804c3393ce269c43480ab07d61b0440a84eb1eb9279e4d389e70b3e2e2a4f3c9a719723ba45918869078a28bc2e481771866203c4f34c33945e0c443a2871901561c9c28f857d16fe14642aa812f205a30c47ef8c329dd321a405583e69d4710dc5d14ab788ee2ada731c6cd10e9374e289889094cf05ec5334dbb86be34be08983a10649328e34c86ea98c7010c01e84ae84670e941194c418056061a44ec3cb06222272508c4f31fe1152e2a5884691131c6410b88070e5a0d0a434c0ab15f231044348ba307ae28ba434c72710d2222413189a70e1a2b7408980ab15f20c341af83730a3e42b480b85c9073a2e6c2be8b7f064a17ec28c855514221fc2620c72710d222244d3870d15ba044c0558af906be0dcc28f8c411b720edc8d791ad024e41a47508e63004a01e40c88f6b196d310639388691112269c0558af90a3e1c3456e837306be044c6dc91ad0729098e1318b8a8d2311bc348489d8a361ad43a988a5113a0e743a749e7889e3102444ca2f16461d140558af90e4e147c4f3857d11122dfa4f3ca2f01562be438c8b2313ce2e8c44a8b8b062221a44d38c630b8e2d7a631c80d074231063868adc93cf279c5914c39849e08ba4f3c0ab15f21c645178895171617243a287270a3e15f44f38b7e912b0f2418887450a3605fc415858d0cdf19cc3378ea3112921a65d088690eb22e8a4f3c0ab15f228bc444c3110aaa146438c83c908563104441486997421d9461c482b87920c440bf87d0815702ac131c59f134d02ae055875f19722e2c131870d10d202ac697863d0d0a2e8c5918add16fe328c2e5888916be2a2c874886510560de480b8b9a84c7279c3a28869015634bc31e86850bf22e2c4d38ba315ba2dfc08983a1061e146438b82630dfe2a2c80885b5169e2b7c5548a2f079a2242434c0ab0ebe2e2c2e48ba285031a1417490e920b20a02267c091099d0c9e3af8ba284c707fc8748869064d02ae6978c631716098c5ce8b23015632e41db8cbc815732e434a89a70bfa147c4f38add022616d45a7847b145e1d3c55b8b5f0b2246b41c68b0d1552419c0554ab78d7e13cc42982bd094d279e3868cb8901b1ad40bb83d123221d4a131c71519722e744d38263101a20562da8b4e901b269c3868add07420df458a89e715522adc1e788151121098e5458263134e0e9465c870d15ba044c18785b503fe0c9c5a787f11eba144c4064c639a5e2e2c6318b9d1746162c5914c638e8a17e465c89a7174621e463185c915520f145bf85190e2e1c3456e83a11b0f0c3c89b4d75820a061a697cd2f173134de350874e9a5f1c2465c4cbd8d2a1d3a65ccba10b6e269a651c3dd16452096239882498c72e8c61cd057173930de33f82a8981f1a64153432f8c6e0cba601c6990551))) (q (q (ReplayFast.packedGroup 6 0x229c3a9866d0d6a28e47a58b67208316f45ca451386621d64289503987a228e2289c70d0a262a4c1d289b08a270cc4386883b0a261c3441d8a3907a20cc43b68ff501561c544d881771362284478281ad162a16f4558805d16cd40be35d908a9ff71a8c2534ff58e261c3441d8b789fab0b9c536483b8eb20cc23b6c761066111d623a876c8fa31b0417c8a6c8a4f062c8b0826b055113be079916086633fec383871316ee16dc4d7432b84d613ba0f9cf590e0e1c4c0f986330c021fec7ea832b06623ca42938dc489df1a643cf83b30f190c4e132882482fb1f442c64107817e04bc392851b0e8617e42cd8ff5108e210c42588351fb2222c3dc90b721a61e6c0838313039e0394223842502fa1db441d84ee912b1c9444a502b89e611dc35f86970e221c4c15e84db019621fa811c65b0de1404634c811f0ddd33266648edc87031d0435a846f10ce204445490e50701152e2a5854494ef18d453b500b8eb62eda7ffc5190aa63fe27fdc7070e1a2ef27fcc745062204bc39290ba8f4b1c843d24ff384063fae07d85109fd31da45cf4f598e0e1c445d48f590e261c445b84c3b8d5a02fc20884e318753f8636087bc9faf18c431590810442197a7ead0fd2306079a7e6c6e30d053d667ac87111f9a1d645d64fd3a4561bc27e6cfcd01563d6438885bf0b3a2e327e6c7671eb31c347ac4fc9972618f45c64fbf96ea2dc431e8b769f672de44d085a516d9284650885b70b3a26927d4c08100fe196439e4f9da2f61bba7c6c097030d3dee07b830a800f44140034f6f8a0612c2613c30d1115309641a84bc851f0a3c8be4899852a0602442c1671f111fde05b80b90a7e1e2c88e802500f2048432147f1992606c46c543b588ee13cc253434386862f0444c8b7b076a1fc47ad8b568fe316d44d947338e662dea1dac89916f626cc1da87338b3e2e5a1dac89916f626cc1da85b516ad0ed67ae834317820e7444c8b7b07ca2cb41da8ae713661ccc186910b0fe2044c19c872706e646b46128c270b5622143fb8ba29e3f0094787c079024122661a1870b17810d0e4d98899068538661389096913322642db8f7a986b1a5c5864899986a1d1c44c83c30e660ce4393837307ca2cb42d285b9172e2d5c2dd847b0b7a3d745c48feb1476450c1c68fdf052a04bc80d8e191c4e33c415a8ab291332b9c1d7873306721c9c1b983e5165a226461ac7671745226619c85a5172e3ff42dd8b8914763f7c0978e2487cb1c9c19c837d03960c441048b7b136630d45e083a91e3e2e8c3b28bbb1f1a0dcc3998ae7077a0f9454a8f9d0c6622643878bac87cb26cc1d48f6f06fa0ce41f28ab3078e3c3a7cec9b30b4a16e45cb8b571eba11ec2818697095a06043784f8d839608247bdc71316f53dbe34c86c105f21bbc28185b916ad3c7e104914f186b08240e5870b16f529b634b8fa88bd309d42f44a658e3a222244bc697112d275e34690e893ab01ec32f48998d1a43a40ff906088471a5c37543438eca2eea0e5c1cb08463c7c1a144239ede16fc21147f78a3216ec5c444238846072c28f91e68847226421185ab0685108e4ea8f7b0fee28b42e1842316f9275644c8f7b07422e543868ada91333dec4d248698e1a2b9a3fbc1cb04122e5c2cd8b568e670d7c573450f88ce143a338c76b1775072e7b781cb0ece3e7405541cb839627543388c35136119c64ea8f6f0ce21af47bd81cb06be1c644c28a6d10d217243fb8a651132155439985ab0c66459c05549d58396275c61a8f6f1ef626942e48f5b13aa268a4ebc6711ede072c18b837d0d7a147c7c683430b5625ca4eac39d084519c60e5867106861dac51a8c35135919c67bd8f6f039616fc2e186711eb628b41ce83c913aa108c4eb4fb18ed62ee27c6c6970a063d6c37783b90e120a544414f7b8e32167c44a89729edf072c1048a3b136630d61e489d49107140c25684b1080611e491591668397220c7b78c351ef60d0c56d8a09131a17241e4817703aa072c56c4f7b986a3dbc44185bf15b53dbe4418719112a282261ac88304122b9a441cf7b06863e347b787670ab2147c38c872706221d140f28fb10afa1c3451c8c49170e30d428c888308553ec62e4870d17293e367bd859306853dbe7bd83430ece3dba0e5c519085604bc42587b903953dee7bd8f9d1f193ea628186ee9f3b16747c9c5bf0b6e26927c6cf7b04123df62db89b29ef71c347b786718ce221662df8b948ce31c642cf889513090e1e42c885f205a404433883869eeb118c2c14f6f8e1a08245e0442387921c642114f658b3e16d45a64f638b2616ac4d24d538102354a7acc71117553d2684688769e8f16a45aa4f059e0a16dc2d9899c9e3f16ac2d3899c9e0b2d542da89b09e0301e42874dbb80fa426a6a9c0790a2127564ea886890f711bc43d4c3b8976404c3f24a999d7606f46a9489d86be2a62424c31120c5209e5d6863d177519ae13283808cd31a6436091888713457417643838d8e3df2171c6bf21990a2e3478826846706d40d68c96841319a43ac828b172a1d845d083cb0e3230ec10490110cd622b45c385c1109108263348759051630ec4d8875f17721d845d0838307961c64188823307120b8c85a8a9304be2ac41d086990d820be4572888d054a1bac3778209109207e43198503175622a45aa904911390a2e6dd875f0eb2) (ReplayFast.packedGroup 6 0x2e434c91fa897f116c2638511097e1a0a09fc14b029a35ca084c109027d19863b18bbe89fb1a0433d8c6285830d1c27e82c08c97090c7d343a5874a4262324c16321f50afe23b84f109b50ae615f866d05710aee35982ba8c0b1c743a943698e420da22a0c26521863d847a5453d8c6218b41fb849e85770f1c42482171ec20aea23ac275073510ae8fd80b0884b35ac0de8ce08843351c75581bd1c590dd669f81bd1c490da63588fc2866346b41cc432b8d62109c2fd877f06ea3f1c418915f06f107ce1a18b02820f041c2c486050a6a1a34389833103e61c443868369065602ac3b5859b17722d5435e90570d2e173c4f3887f08ee13cc081912f04b20b0c26d82bd0d5e44a444b41078e1a0da45ca8369020e07cc38685cb16cd0da634683690661041e198868d020e0da63b3854101550c566e685291e5d04b669181c91c15041e198868d0e1a041c3c08fb10155041e096868d066207cc38683150156041c2df858b167d0c560f9870d062a162c59543158c0a14d40f984b30bb2173c1988f590d1a155428c800f20ae0f1438b870d1f2e3f6435c8a3916022ecc05f812f0856150c4238421106a42f429e412d86621a3438681cb0f022c043028535096607cc386868d06623d6438b855501561dac28c800f0f522ee42e786bd078a1c1c389857d0e8a21e451c8929124a249c4918ab1176602fc35c826510f619843de9095025a0b9c89587e1202a3d243738d5d0bda0794691412d8d2e099435c80bf03e61af41e283310c0a1a340e587450aaa146438b8f590bf20c5c37586ef1a76192c32484dd0a0e02140a483691a8a090c1b088031096084c1a78627058233f46ad87e10fca04b4212902d20260c5423a84b8909718c41aa84210256150a3d4d01720ae307a3c0c1f30e1a2162195c54103e6041c43c85c50d1a18141988f590e1a1e0435e90570b160f142cd884b0cc229b4173832b156228e4132817f0f51212e0f9870d0b8a15045b3478194722d9c28c8555001e2ecc361884b21e6216c3c08b2a801f1ac4007484b88e61d0c43c86c321e62ee42fc86850d56219c5588265165515067be85408d2316dc4cf454183e63e4c346410783e6171419881070e7e1d944cd8ff11fea15042df8b5c8a8307cc7ea910903e62114302868d066204bc2a0884b0f72211c7db8f590bf21af42df9057154e0f1405f86b903a205d43cf869115113f563468331039607cc2df8b208d23098434890c31faa19827fac1f30b7e28b27f8c1071efb1674346499b83e6041c2df8af70b4a2642083c1f30b8a17643468605066215547ac870d1472249c4918b671efa2c047ec83d3025e02fc2a0884710963edc3dc81d10b7e05d45ca879f020e1044549453d83e61af44cd86310a7a07d43de4fdb8c7a18dc5d746058e1a18145c381f306621a343b380ab0c0a16fc2ce8b7c8c0b07cc198868d0c0a07cc34683310e1a170c2e480ab0b262e527ecc68d03e60cc43868ab11f2f21147becb2b03962c02766c5c3170d0c4e3a283129b3b1af47f84b0b8b62045a577c51d02fe163254bca970b190c4e0bf84730626204442d8aef21b921ee2fc868b10f63b32577c6fd0b191a36386871316f22bbc0f985bf06621c4c3464aef8e1a1c4c7d94a9790be1ee40e8468d8ece2dba0f9c7130d1a07cc5bd468d8d1a07cc7be499b8d76420210ec6990439227e23d8825095e1414010483b8d2e140c412c47b094d1fee144917a8edb1a0425346af80fa3e648b9468d8e1a07cc5e0466183e62d5c29ec3310d1a14f405586610b7e2d32330c53d0b3a1982346c6610ece0cc2330c70d16a918163b385c3015514f63898b488a270f3c1ea8aee870b1d6451c432f966e082458541f98ab202aa0f9c3310e1a20ec3af8bb9107607cc38681f916550cae2cf899a83f307e435f833110761db47fa80ab0656040c43f8fdd04ee09c48bd902b112d0cae3868b550b3641020fcc32f066220ec7fa87150e1a07e44549113065507e641d870d1fea07e4195cab11e0a1b04138870d1fea1ef450841f990760cc43868b670d6a0cbc3b68ff501561c543a08f592226229c45290151fb207e45aa851315261e7c0ba879b172a0e142dd832b09cd144e5aa87152226229c80a83d91f6e1d042fc868d04c220948618b9505ce0e142dd8a6d065741f435d8d9c83f341241988f590bf21c34245868b20ca3f6c302863303f20cac41a846f017e3e5c25e902f152d0cbe41d870d147107ce1988759066208243868b010e1a0cc43b68ff50156144c822901506fa1c543a881f307d20cbc0f3842120fa14f451c8b87172a3f8c44f86b516cd14f619887151fea1c343b680ab0a26411480a875106fa07cc1f4832f03ce108483e83858b762e1a197c75106fa07cc1f4870d06621db47fa80ab0a26411441187151eb21d7c5dc8a3917661b043579065113e2d545ca8a6d05861ef20f9c70d06621db47fa80ab0a2641147e388230cc207cc1c283311eb21c345d99065065e2d5410985bb1e8a3d721c2c3310e2a1c3451c889f172907ce19887150e1a40e4330876d1fea02ac2899045104607cc81c8753114a3d4c51c8ab104ca0e140bb89b083e73d6438887070e1a1fec0f982270a7a1a3416e8a928cc31c34198876d1fea02ac2899045104640e433086af0d6e1c345d981f31561411681c8715101e)) (q (ReplayFast.packedGroup 6 0x554182c31f06c10a0e0618532819b0db41a8407783da02cc14c91fa80eb187443884b680e7113422a8f3e80e3041c43e404386a60c641aa4041937e16945ea403fa16e40a43cd403d8b8a10e200ac1070029006e68a82b71d1d00666378017837a311200ac01b124a005447c80431192005c46788d9075a010c01e8633091a005c038807500e60c2401f801b003201043ee82e9122618d40ff89171da61b0c3ea875707760f74114403d80e6246c46e803d002a2364039801b00ea01dc49288f9008623241d684050c2a19143b2891e8087005c038807500e60c2400d8283077a1f3201ec01700e201d40398309002a236401e80410fba23e42468913060a232435184fd054d00ce69e8f09056e3baa00ac03311fa2374038807700e600cc2458511002a005c0668819008602fc460481989c21f76039891a808700f40218d57092e314a247c681095500ce019892b00e6246c24785c50ed224323a0c769219d1a3e0e081c91bf901ce019892b00e6123c48f8767121a22842df88f90b422422344c5c50b8610e2336c3dd06a1123e00d892480e7006c4928705091e01cc038807500ee16cc336448f8036239c47c401b80361c2c039807100ea01dc24742bb84ca0aea247c90d116616ac3364405802e233c48988d911920a0448d4305802e01c4020807504f20ba40ff83051da900fe019892a80371c04817801b006625a42df895b117a1c2c2cf89468037006c039807100ea01dc385866c803700cc495870d003610142cd85bf0d1e22ea00dc5c30b7e006c45c859f1299006e03b851f00e6160c03a87090e82197c00b803d0032006c02185190aaa00fc34f8689095e10e433e8fd711fa003c48b403f807e24e4247863d1bc91d0645088f88d1f1c2c3478073007e010c03b85bf0b8623842c1894d022615546ee468f806625242df89408ceb1a5435e86ea806700cc492807300e201d403b867511f21c2c80a866c8ceb19d448d870b11421c044104675806624943af8701123d123e45b8930891b010402188188507005c038803d008201d4351826b06120a9a019c84b020e1d647fa8017091a1c3c01982830e0a2352019c7470d3200cc42442838eb20a0c38288e28507232435b87590e820984141870512c10a0e1d6868f0bf20a0a246c7591fea1a3c7f187470e82005c46988df128e1adc3818033128a1a642fc88cb04c20eb4141c1ff05063d3c24684971efa19d2141c3ad0d1e219443587750fba123c14147a98d761ea27fac84b11f222848254fe3909621243a38ff491bb005c46748b7916e044c46e48e78d2e00ca00bc8e70e023f8c4738017124a212c7fac0330d2e16cc47c4fe39fea1c14473c0171092249481588f9205a24247f1807300e201d403b88e70cd940b634f803d008640b2817c709122540b623d84aea0573f8c7fa90158b6a22ca410c821123d402e16383549fc7005c48f8759202923ce8808fe3044e3d1222cd00b095d050e0ff8458802f050c49580171181019e6cb8c9f032e395200bd0150e8e01cc0388017002a07844598705108a247c479818702ee0ea403383bf20b61d9448d4067807e00f403350158e162492618ce8506423a7a482ce4d221e380a0a1c92b00ee01cc03a80710cda050c473c59f1165050e48480730b7e01dc43c88450b9215fc0398017028623cc4738905118230c448650138d460a9a805c4770a29400e6308d8d032235e27ffc1591b8130c6097855318623ffa7fac07300e201d403b866c8c2b0104021869b0c2a1c0c32e4ff180a20134340867d05c93f6615982ec9f6b3ed486c82289fab2acc7e3c3d115392736083911e840f041c834411792862732009c723040d002608b800900253f0e572875915c53ece14a83c283bf038c0ef4fb181da3ec27d0c0ed206d2146368830a8ab7114c27488510ab51df629c877c95d302ac5744bd98daa2f625f5c25b1f412f663968bb68cb31b4432c4bc981e2031a5e1cbd9179216945e14bd98b4616e45f5459582c243ea203c4070b2a16642d18bd88b2b101c4f5859513812166204885893cb27942d689b897af16bc2d88bd69f630b2483c4faf82da18627d3c29506052c3e2db8b0e930f03ac0634841871a0ef22fac8410bea261a751cbbb1d462e8a7cbc32923293e4e4168bc083e707cc5df43c7965a0f1c5814f7d8fba0a0a7b1d2071ed53d6603e850101653d2e127822a9e93090c07182f29e5f00e411f903c9d471da45e04d5d80fa01ec32c4d5b95660ba454a46618ed619822aec51d0ab935166dd8ce788ce1452585cb0b173d0a06130828099cb3d7423d8697094e12bc283802098c7044c5734c0197822eec3b28bbe967f1d648054b0b81563002508c761133510de21b8ea3173d10de21b8bbd0eba2efa21bc437229d266e0558b6e84af03dc12b41179616002408b85ab17f5250e0558b9e924f1d745ca492396f21d745b7490194223eca44bc263134221ee8cf8b6e84c73d8c1314867954e0ba45444859973a1d6c5d0484d909a0e52112c02f044a10ea425c75b123521263ac891e90431d84055894286ef0ddc6d648038ca2194c04247e58d7e014c026847720051f8636188208f53191c3154781964e2cac3b28b28849b0934114477f99ce3ebc67247118d464522357c11319c51a361628f6c80bb0f6402e466d9202240c04244c78166) (q (ReplayFast.packedGroup 6 0x29ce6da91c317510476196811c81bb038c06e40e781ba039c06f8c9c89cb138c2728b46928b34944a28e0c94e329dc539863b14e1117622e9024928b072475e4073888e01ca1a0cd631b1e072466c433b86763c6471b833f1de50cee1a08e290676385a1a0c33d06823bba0e3c945038d29de31e8a768edb19ec3b64db58c7a46aa685c07b0271241668581bd1be113f667d84fd1c6d0d76071835c838f24140e38d010392379a6b0cd611b292c46588835c86c7054c1b14d71847a090c7424b1181ce2c4255bc259156d35b611f82471da935866c486d71b310fde1fb8438802f06dc00b4d11808e34426abc05104960212618cc31063a0c7c7434d3d9a8206fc6784cd59d3239740db8e1e978f33545e34d11808a33b267fc9311ffd02260aa8153029637fa003cceb19a633fc04480071a21238e02688e299d732743698ca099ab33ac0dc81b719a933ae6b181c319b125160e38945038206fc6754d2f82ae052c63d4cb39a721b4c69e4caf99661b4c65740dd9a5e03740728cae9a5f32440708e989897312c68a80d5192134b66968d571a5d28f627284e31479336e66d8d209aaf038406d8c469a5f327406a8d209a5b037407280d718a5344670486d31c19340e72b86d31ca533fe69086d31a49336e27e8eb899a736543698d9886c705640a68d6886bb0d8c1ae8d3899533a643698e9c93c736d43698db08797286c1e58a3a92d3278c4b48cd49897037406b8c4a994f24a43ad892c97af2f5c647c7651fd130965b38bb30f4a2e525eac6d118492a163688bd49447288c488445988b2145a45ec8bd1509311654882e9155d30966008b3f0ebe2ef260ecd691b1606f466f4c15945e1da451c48f9829e23e25efc6d110b23a8a5ebcba10ed62ef25ead0550ed2265a4f4c15313d12f1e66b8d73037a358259dc4e116bd2c4606c8d20956f19743f08084951b343c533c1bd1be9288e3b48928943f09f45464a19808a33e2509c0d901be311a3bec0470ef927a60ab814b1c15279e0a6815b1ae1278e0de81c11ad927164dd8d55137f06fc67f49bb837a070471d499795160ba45544969837e338a4b3c2b1056a336a2a6c54d028d258636c8cd292bb1b646f1495b8a262aca1dac697076908ee4ad823b048a08dc778423b92b63b9c11d8efa92b708e412382431dd525360ac8f2e8353250c5fe4193928e06a40c94949976e13942718bc6833b346472581c31c0106660cc819d18b5251e6969002928b37bc72681bd1a1123ce47981c7928a071c0dd81c519d9251648281b9036e33d2479ca1311e625ba052c99312e605fc4d24007800e02924a0c529092e06c44db42c1842e109c1604939935a1ffe4d3876913611a763b589a68ce70edc7ad43478d3a1a0a160c0bf0d720d1c16087ff0ce63092166cf9f0baa0b3416487569263055c0ad815d1b1524ae01280c8924b014c22f8bea8aff05bc2bf491f9a06391c0de8de89237093c0fb4917889e3d5430249138a321c94862490d884e222c4218fba81ff03fc1954909814632a42488ca691fb3afc24b8c9c91f305540ac8d6291e705ec50c48e78bea288a38dc71f0e361c7458848e381da0212470c8e112fe299c50f48e191c2265c0bc8b3a91c305dc0bf89de89b711dc36284da91bf013c028835680270c340094837817e20da26fc4e509be271a46ec9e9137613844e248d991b21b6436a8e7c91b339743698e5e8abb18cc2ae48d5810601fc2bf48d39bb20c7c78d42d185a2410c34148cf8a0617da3eec0d1019e009c03d82288bd744343a742e58d8e09c41ed822722021f742f5809705c9232e04090a091930c3c87348c18aca158c5cf427b84f60c6c53f48bf8d2a1af4374405ba3f6016a205c8bf118216fc553870b08162a8a460c76b155122fe3af8ab28a27144c54d83cb153922f65a882e91541088e138910107b63fc4111481b879e4442124c249103522ee35d86950d0522e62348516916f3dfc26d48b38122061a450c4870b21221e0ba8f5c9107193c688455d86b61cf21eac3d50ab912de39084270d6211cc28e8fab096d200e20388191829005600a880285c700541714345802a0d1226bc01509ad115e00a8456831b00540c64115802a045243ec0151c290dbe00a836e90e30054647486b802a221a23fc01508fd215600a8f8a806300540184085802a02123bec1510ef9214e2dc85a31729157610b855c90971af442a4489813e12222aec3691f9e29922adc1510a7212d42ad44198d62157216dc41905b5212606c8fd88a830f342a0432f81560cba31ac6bf0c69040604e810090430f647e348198b322f5a29ec67d0a791e9635887a48ce31d8433847dd87b623ca02ac10700a91f360b4816b0e791e6e0828f868c8f1a5c441463588ee214a1d8c697156d0a2e39f828a86670c3c697428f86660a3a148c29103010db61b683b1075e29fa30ec51d0a8a434c41a8846844700540c2867d0902088a30ac92d12221d8449089110eba1c0449444fd8382072470444bd9eee136a080c01504ea040225dc9e710fe096434b86bf08ee1f040798fdd161a0c0220ccf690c8e19a420c448d89b2134c3414455820e0f0a065cf9f09b2032a202c0bf0d5a12f425d86730db2430a1f8c52f1399010602089fb183a168c5ef4041808216e42d089e286db0fc44c6436192ba22fc2d289668633) (ReplayFast.packedGroup 6 0x16fc003870b0da21c142c28259059a1e2c079820d05320a248e28ab7004a18840c642cd880e01045e1876509c22d520c6c705040e16fc2e285f10aea15c412c80070e161b442c282cd0f1646e4079914305320a246ab870f0f1e0fdc3aa8395038e396c538818d1e5638cc73983571e2e0cf447942598da21614003836504b2476c016870f001a04ca12cc70b04b2101c8a18a410641101e62e82cf993a06d47574259880e450c520825909c20b3a203c6d91b050d96654819511b1081e38281398e162f5a003c00702d604e410342cf94a61d9452842cd859e1b4c16682f5832a06ac64542cf859a06540d58c86859b33ac0cf8d0284b3101c52341398a5e001a00bccaf0daa2582003c6d1198e24ac003857d010639f42e28139002e3e7c7a886cb10ea0c2a00bc6d1198e1614003857d0be224ac0418e7d1dc604e438490eb032e16fc2e2886f147e005c5e38a8d128226dc6438ceb0372314a09cccc7000e15f42df8bce802f476c8268e52800f1c2c16685710aea17144958ed5000e0b3c7cf82c911c60bd472e40078da2331c2c2892b06ca3b8c69682cd0ae216fc2e285770272147c0e387550082382413c8297050e342c003870f0d06480448280170eca270209cc6d1032e096409c457793062f0c521804109c2101e3b28a48859b1c2c166419794861b4c0cb42cd998e0d9420385cb13d6331c2bb80c512561b442c282cd1485101e3b684068d1b134c346492b998e25ec2be85bf179e331c4bd870905a71b442c2808321d623642be85f1195206542e285bf1cfa15444ba81b905a6476c85988791256279469c42d39952261452089e3019e0b4c3ea49e58db2292a4bdc70b12f5278e46c84b712da06dc51e86d91c450d962f88364930b29dc654458588ce17bc465858492bb278c36a895c9307260c3b2898492f733dc2f785f10b7e331c74e804112ef1d944d844b792ee27944be897b096e260253bca770daa373a4f5cc8f13f61dac4f54cf7998e2f5a00bc491092e005c63c4cc78e023b7a546ccc7120b24140dc81b719ed26de2948491136d28fe51f8ebf1afe25d2520c91f1bc637f47598a8c92eb25f44bc859b12e928fe4f28a3f0b6a167c5204ee3852a1e2a525c8d9037232ca51fca4b09c228fa76fced30b7e3b663828bce8a2f119c28b4ed5a16643c43ed4e5386160c2414b82870d961a0a720c6cb10e928f672088d8859b0b343688a3d1ca6137a764cec90ead394e1858309052a21e48598e529da71c047694ebf9b2a32744a08ebe9da71c142d34de38db2247a6afcde309bd34e669c86d51abd3b2633e85909d6706e40db86d919f537f636c8d20923f247c6fe81b9036e33ba6fecd15038637f274ec6430db2290e6bf8a431b29394e5e381b1034e066c63e4e09860621141df4d219c1234840e18e529c8306dc7204e9993c61b5c4ae4d7f834e06546bf4de38db2190a6d8c8d9195236c40c786d51bc5290e0d38a429cbb0e6c1df4db19cba36c40c78e9899533b246544e79837e07046794e3b834e06b40ca8d789c3f16a44d04df987860e626e7cdf91cf206dc71d41c59d7238240e28e529b07360c0d681b51921360e74a81ab19592b365688ad7159a072c5714cc1812202d249cc6d112de24e2247c2e1230a123a62ec1ad1c3d2f460d081b518f929360d681ab198127c66e781ab034e31724f2c97709c225d24efc9f11d6520664d589a5133e12dc4d1427784ee00c2203c40713ca277a401c98905d2262a3b6c819100616e42d28bd086c721dc1b182ad0ed90c861908a36897b11dc6c182bd0979290e0cd8e5286431d9451c431d974a0c8418e8ed08b4f169c5a78f471691169e2d38ba10b662dba2d3c5a70b5a2de251eca3d148613845264e85858e0c224a3c16b22d9012e023804a8107020c4a34e7d80fa01e42c14e5f88d619744a3c07f0b05223e10184350b051f6e08383bc83330a5c3ed41938326251c0cc888f1ae5396e50d83a9147115de04185769c3f06ac0ca8c829c3b26bc4c6835f1321385e0d88c9c9bf306ec0df8df89c2b069c4b44df185620ad46894de9835631a26e9c3a1075e2caa6e7cdd31b11360e05680af0021331614482990d05328665081ab035a3312650cca1036a3aca61bc011016527b64f681ad034e373a4f8ce950dae3aba4f6ceb3036636624dac679217125c633b8c3692df25c44b781b3036a316a4b8c1ad034e06ac630496f992a06c46c6496d8da225b246ec1a7032a360a1b1d08507ed02261b1808889bf1b4446e84df09c626d20cbcc6d1b3232840cb8e5692db27b44f842bb8c8625b44b88981057625ba314c52b09610fde3ea887707ee18a26ecc6a3095931b60d381ab18d9342e2b885751a162ada04dc09b01a1374e0d88c909b6b06c46504da387a240725d2ced31dee0c7c6d64b818d9641ca469c3dd06a50a7e4698ee2814f0a7c053481f8cf2207a2ffcedf1e6a17fc7964b618c02374c432427b9dca3c8413d8f0a929325245cf4451974a2e045b084b71719112e228844b1e7930c66188d851b160c6c6c640e79b46039c6e5831f1dbd368e073831d0636368a073ced91b7e0c84789403b806e00ec01a8c6481bb03740734a19837e06f46a8404b80962862044c0891ac6053c6c54a7794ee06ec0db8e1c94ef396c0df8de8948728f4521445d88d6197c099807f08b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2a447c5990b5e16ac5e5487798e206c46b14875988e06c466c44af8d46207c25747e399ba34cc18f8d288f9f26942cb89b08ec725047b544638e12118c305886e8ccb25740d880168c5335c4741823f1d2517fe0d385fe89cb450c8de8793011e11dc73144db8fc6125424b8f1c818b031447e40fd87320fa201ec0fd0079065e26d81971c7606846b944db832e38ec6c642cf949a0b3a203c4e5080d114626d84508c1b06044b745ff8356319a2c2c9050b0a31f40d88d728b0b067c0cd8c5a8aa3154470b8d948aff26cc3b189a68aa3069c6f444ef928218e225bc107042111760cd88e283eb009c0fa866488a311dc20188b7096100660d58018874f0e9c89c444b8216445a20ac017033e23621b1c95d0336236219bc02908350c6e6368db51b310aee1688f6c84f71c2c1de42318b462bda09cc1a30031046e4798c4a81cf3d7c67340bd8a52366201ed1990109001e01e800702d602f48b640c5892a124464c40bd8a5e00f2039cd49037a38ba01ec6d1000e0aec09c803d0afa020c73e91dd1cbe16fc2f790eb202e42743848073017a0c2c3068337018a039c36c831b17490316571876515c902f672f90170afa16fc84e86c3010643ac13d860d031612dc08d4073827200f436882bb0afa16fc04190eb0e122f3a01ec6d1000e0aec09c807306c602f480b86c3007a08c404881891ed616fc06242318d461e6a01ec46b005a1c3c22e803d04610d8e36882bb0272001c039916100f61c3c875413980e60aec0038363027239f4010413986c6001c039809122f61c2c09c85ef0be20aec20a4363889604e42f785f10b8a16fc003807305761b443518363031619cc2288415096f211444744518b7e062c33985ef0be21c3c20a8899041a29cc4f64415995210544ae444b800e01cc15d844b000e01cc09c85ef0be20aec2778ca912ba069c385820c889739f48b04415834e083213dc6a31f1e062a116c22d10f208aa039c139000e16fc3bc85ef00e612c413d86290f0509ee09c85bf0e1e1c24480423188d604ca039c073000e417409c4073827217c42e285bf0bb21b4415d8585000e47e42a884850ef2003413d83dd071a0f7c206896f20ce08c410687090e9e1c3438586550d420dcc04187cf111e082c044803b047601ca13dc139000e16fc24285f10b8a1b4415d858523f2154480b827b082a1c2432a844b0afe29cc4e2444b8da2195425b8a7118da334c0d88cea882b1b4410683211c2a15fc66d846b1f7a105213dd017206e3e84833807b10f21b2c138918e82730aec09c857c80e721dc025835d195240f4039844b04f61b4c2ff84508da71b4c36c8f0685771c044c182ba90331c0c3c1457f928a1b4c66d44bd89622f3a15dc4bd05761b44003846709ea172c3648757085a0e440c544bd8da20aec3828f5f19ce1b242e584670afe001c0c58757071a21d215dc7350575105636c89f08777269c5a785b516dd0cee3b48af885830f4c16042bb8e0a3d7c46a83bb12c2001c15d81e523f2105438085cb22861c0c39c833b0eaa12f40488c370f961e0a25ec4e700410cee36890170eae0d4c3658309045e32a42f2881906762be220ac7051ebe0eec15d80070b9e1b2438184bd00410eee00382bb0e0a105215dc1e5000e3b4c4b082bb077621d638089389033305436c8cb30da606f471143bb871a12b46ec869f020e0eea296c107108110567af91608577100c3ab400787e2001a103c52d1ee902f605e8e5e832f06cc71d819b1c95063680b88791701001e4c28197040e17bc2f885c50b7e001c36882bb0eaa06340418e7d082a08347ad869f0e1247ec21590eb1ed623641b380a4882b39f404186d114863a74369888f1d0a0c2c16180ad052a12944f68c370a7a397a0c6c985032e081c2f785f10b8a1b4438585750ae206348ed8ed5005a1c3c0068133041a290c36989ec831b1c2c8a186d10642083428b8a410da6063420a89ec8577261410385c5032e450c2f785f10b7e001c4e080831cfa0aec8ed81652412118c43a42bb8da2405c4e080830aa2071c1908f5b0e1a0e747dc875706a619fc365839b111e0aec74e86d9103127062958874930b081c38089838ae616fc48049778e6a27b220ac2951c11065e00382070bde12c423185c50be2105430589770106065c106460b89621a7c38484ad08f2106a0cbc4b10da2065c30590ea92f71c0c20d4977800e081c2df85c50be217bc20a87011201105625882ad08c61b443858573082a04cc0cb820c92eb1c04004496188f642c24a0c6a3051a1a0a103c2070afa1c044a08f5d000d25061038008925732a446c8db1031e3a6218ec10707710c6e18e8dab0636366a482c1a7032a06ac62c48f381c6284a471c1b10366320a43ac7890ead0aa635182a886bb0d74588476d96561da459145179a42145c0dc8a668a2f343c0db8cfa880f2cec5a742d39a4a395c0e18e0c84db34d472c81c31c3506360798ab6800f001c368818d04da1c243a787010d42020c73e830b05a509b613685bf031a2f3a136c26d031a15f438087fe84db06343b689cd0b961b447af8517080e001c4b78a43016602e46af8ec904da025414c87550d051db60c6857d0aef1c045e74407831a17c460342cd9c5e35240e18e6e831b1c14385818d041909661648f9e841b25dc4d7418d840e15c42ba85f10b8a) (ReplayFast.packedGroup 6 0x206e551881b15ad32be556840b88162aba654c75f165132760e58b9299331d7c5bb4115886a0452647c5b70b722d22636c51918d90ade15b90d299171d645c94c6d8e8a361a633cb2d18b71d645944c538eb22d4a625c75916c931063ac8aae980f0a2c4084bcd8e0a2dea5e5cbd517712f0e3ad8b9090370e8440d458d8a3a004a1c3c3870b19250e4a18c32974b19041ac4b8187560a0203ac42700e90e1e3a2838683fb15740fe4979898e1a6414a876312f2249a5a2c0b91ed62a7c2528697167702542534adf84560d62539c2711dd1119e23386ee864f2e7c1938b9c94b31b0417c853a90370f3c40d8890932f265c5ce427588f6473a0fbc27503ed287e33c867d0dd119c63388efc8e77278c2c844ed896a13b2122c73b048a3b6c11e8efa93c719e433e847b0f1d12ae5eb84aa823b047428648cba25e1a5435083028d9b1ac44f48d96848b09144f1451594e62e9c7ed8bb687e700dc01a8c6087df0fcc1f742ef84a6082a08ec11d15be0bba0e2c08100f214520ddc1bb038908be1a9822e8ce3332476e8a1f197d0c2e21a86cd06150ffe8058352861701fc07d830b086a0ffc465412d94b204b2330c6610ce12c5e1e88b1c85630b0c1f44237856208dc83841bb962e06ec0db8e36962f39dc0df8df4962b06e40db8cf2962332540cf8e4a88a302342284315862a148c2928dc68f2f1e5c79c4ab79c7a06f46ac42f181f62ada0aec15102b9091e12382f0953f03d454f81ec82bb05746ff4b0b82b205347154ab780ee331454fd091022129fe7ae8bf694ef1a7c4304a6788f6120428649d5836606b46b045e381ea458226fc07d13a9080e26f82028bbf178c2ed85df1d71038e53380e301ae34ea533ce9b01b2348a52cc1bf038233f2529c0f51981053e0a78e0a94a33d648c645e39e76178c75d48c98e162dbc38089428ab31d1446445538aa62dac2ac8b84873f2a0c1cf8a7e949b09f474345578b5616bc5a445538aae154c5bb4a4b9742269c524c3af15b9291e3838adc8a0f16dc3828b6e86db0db44d88a9307562b92280c5070a020212520c107074d28fe0408f00947b17942ee8eba942717842f285dd1d8d28460858d7489e713cc08187c10cfe0a2429d49ff93fe16c42d58b7893ff387c4d849eb820e2b7242bc47310ae2222092c651024927062ee85e51d6126fe4df89a689071a6424149bf971616945d04979851a463424d868292eb2edc57e835f15c1259e08886ee91e714bc88f44df91e60f4426f447592ce36a41598ce288cf1aec233427784ee1d9c3b089fe84ef27ec3ae89fc821f043c23a82770735119e23390228ce319c45db48c191820d4a471c6bd0a7505c60b89004918305c41b991b5236621541ac456d8ada28e22b7cdeb1a0a06f4724446788d6119c378456d8ece28da2b2caf106be2b52255c741177110263808409095615bc2b6856508aa24444a0456591c610263808409095615bc2b68565020e23042e48614918325041e145658aca0022204c70111821724204494185fa0bfc04248f394420f3c503440988123a8a471c117173912ae38084ab0aca238c35e85c90e6a108c81a48e389561724460c565022e238a255c701095615945b784ab12ea15945bd44ab8e0232e42b285a71282230447989bf10fe25e43ae88f3020e15944e681e508f6230461a887f0d2e2d9c5728c4913622ac408980bf19b2450c0689031095600a440c49798eba0e745958b67189226c41df89cb162a2ac24a0c5a91781249e33c867d0ddd23ce2b2897911e61c042b289791282249c5c549418b2625024dfc75d147125e65bd87011f2525d62b2875d16f125062ce8ba092470f4459548f38e02159449148c18e022302471c26316e9230608b90ed1d45206e7aa881a901b0c3c406457f804e310226fc3d9153d049632781250029080e5a28a7b079a2b2a08bc2031282045a101c1170b9a25d4471411791e61c2c2bf85c90a9223cc4df81170da2273470288c11dc625d46dd8a1104060a5c14383b70d961a0c0c591d90b0a137c28b897891831b4408b88f30afe26fc34f89eb085627022bfc8c111e626fc08b89cd1c0a284c14a89c10afd284e47981170da21c04508497d85960fa22bfc57f080e15422c3c7830f110b167a882c4840710d4101858688f311e425648f391e625f400449eb8d9627aa508c6571b76403c2c3447988f220224f5cfa70805279e16582c70c610b0e16182cb0d05256e380870b0b0d144e5cf80ab17990f1e28983c712b527964f28d1f1c0e070c72849e593ca34340de8df293cb06e40db8cf88273063c09c49e38482091c11d8fad1da1271608691169337266c5cf49c18e1624e623184b08437106c22c4117822e25d449c8bd6822f25d40f289bf17ae1b44384870b043632a44ae81a70bca045a4dfc97517ae1c2c3688d450b9a238a4c2cb9f0156296220cc7430831092e1258e849307054c67f4319847e0c62424c2371091158639085608e77090c6b6463f8e7618fa358c15313cd01d635880748d1f2c5c3478cef037e34524bac9830aca25d24c1c70112f925fe6d18b0292fb17245ef48219faa20841e68b2c928b25144dd89be8ec747ec3b1497992f225f42c9897e92831734460c5650cc20c9c46049398e16273247ec75f136523ce2b28bd6865f2e7c1978b0a91c7198445bcb9f1422)) (q (ReplayFast.packedGroup 6 0x204016841b04c6038e03c85911eba47642408a3f1426261428980ab951a124428b409d8d420a54146809d19121b3429d91fb12ce1304528409d82b61642032c09d00ca0ee40f280670e163d6c8d6853f12dd027603283b9031615fc0f28cbd0156042c7c491751a52061c03f809d041610dc2e586bd1aea1ef434991e11426050a055ccbd0b1e18344b7853f0c7210dc34b8bfd014f1af434140658316163c0f2806502163e048d691751a52029c38583a900ce061c04e86e31805029e032827b2359019603280a71a6e019a053c18b03ca01944b780910b1e32f421b83a90b92172c053857d1382266a053d14303ca32f421b86bd0d32331425480a720221bac141863f015615b40ea85b118622b92055c1e5145e2aa45af8add017e30c40d38ce080cb09d41de818b0b1e15fc3e581e50e161c2408e88b3052a0a6c27286cd021a086c2e485cb0eaa1b2c361857d0882012c0328a13130a2cdc55f80ab0d1e190423a40658afa019413c919301ea13d40e2832d1b42110c8d98359193602ac32a85530a2a08040718f0d046e3bd2055c655173e2cdc43d80ab032210fc14f421b84ea0c9a08ec275077a062c2c783271c820ef4385818b04ea079419385c90afa172c2c787cb043627c40cc811d0eaa284c59b86668437079410d85511bb2284c20381911291086e0f2821b038a0cb41bd87f084eb062c2c783bd09521a842bf87cb0e1609d44598091052a0a34366810d14f622ec35e843b0baa0fa42a790bf15be0cbc0f986b10b56206a13ac3bd0e16062c2c784a90afe079413a828703320bf48b788bb0d7a25f445b866714260f1c8fc8ade84eb1c24385818b0b1e12a436882790afe1f2c257845b0b92172c33a88e3245609d401d81e513e2076408d8a3f08d2482c87d84390fe2011c2ff804b0486402422484451d82069c6ee445b83ca0fa445b866708b6208451d44af8e121a842be90bf1b761e0c2e391c7095e143c7e54ca18e561cbc78b46e3813a45bc5098b9f0dc61cac65046e38dba1b8c082472b8e5a1cac78a4d5586ea3a7a4ddcd5513763af26abcded037a341a59bcb371309343e0d98cd888eb11d40d38d0e9a8b3d7451f4b37973e02ac55f83cd166d34ee0688f1f019d1936378864d0ddd326e1a98fb498c31174630819f1af12c2e3778acf8de222e635d865a84371c245ec831b08d2137c45c869f0e16086a2ffc5ff1b2606c464d4275959e09d20adc92701ea278a0a7c15b1616053c7544d39848608f476b4d3383aa0672013c02700563c3c0594d2d80f601fc8ce4d29821622ca08bc117000d348614a8acd0781347e82b85d299131af435f85d29887062c5cf872f125724ac64481ab1ca924ae0ca819f193d06a6509892b035125e64ae8bb712f21cbc6214a7b9b3e21fc0594a71853203cc3c78961198908265388bb715fa29ec1048a208da71b4c79a86d51e0532ce3af8ae28abf32cc5bd445388a6407c2af4d1595622acc3ae8aa89a1f3a441598d1a83e307c411547c38d3e1f0a686cefb0e563be24bccdc10e56370a358c6b103e5117e1c683b888b71d8459483cf155d10ee22f80f508b610ec4bc445f8de21bbc22f843b8d7610ea330c70b23590c9e3308326834334340d081b31aed32d61128a4c990337140cd8e6a980309ac8484bd7977a2b941af8b00979703041e344ab98022cfc5e5406797ae12ac5ce40498092019a62ec1c518b31c2c83447d38fa61faa62bc19b1a01310e3968de497fb19ec8294bd18dde1bc435d8c389623409c0544acd8e1624c20a1cb4f15ba2a2c0a18b98949b189c7a549e99b7206c465b498383461c2c66e4931a0d2049c03c92308f4f12743d3489d9b6e06c465a483f8356069c621405b81ea016a3f7c1b5034231623e4cb9f1a1e2b7238fc037006a317a358c7150e3e2bfa032c6b100c908d67408e8f046a3a0a366c28d05421a0a274ca9b113a2aba247c48f033e066c62f448f990206c46bb420186e62b3428a829e834731745e88b10832302ac5fe418f9c9a066c6c7415d8d421a7c29f4157834e06ac62b4151835a069c6b54039806e00e46c2406593d21b340a88d628093012463581911b0101260d1818f1911011e4c1893102ad00162748065107e012402380050f92383c6b282011c25056e0ad815c82b31fbc24741579d5205540ac8d9682a7054c6c681571d61054e0ad81531b9907d664a8a4d1d2907c60f881f49a1f0d7c57c4ae99d3e069c6db4abf973e02ac55f487b95d22e7a2b2c56516c9157e229855e84c7098c43d4d0d9cc2066c6db44ef893613ba685c1671f49340e252853291bf01b4035837b11bd33fe6f081a71d8d33f664f81b11b2d33ee3b08b76950746b47ae439f95060e7c568486790ce2e4267cc5b10b322e521d4cdd315a20ea4572481b90362c7a660ccc1178133de3af8b5299e7147428d8b6a99df2b5c5bb835f15e50ba61748aa299d702dc78f80b89923145418d4c7f992206ac0ca8c7e9923391c0cf8c9090ab21540d581951901215642a8e4899cf339c0d381951aed339e724819b1b151fc63f881a70356317a42ac19f19250d661ac83532366215266ed1ad12dd334e2c2838d0ccd33263ad8aac998f2b6c57b835f172533061d78ae6997f2e443b28b9281ff109c07f4cb9875e2b62256c5030d2e12b264ecaf7193a2db2659c75f16e9) (ReplayFast.packedGroup 6 0xa7e6a08d31067e33d20c8c29f0322286a305caf515ee1e9457d45eb93260f944c84445936211144d945cf977a2c041f28b2a8b8f1a4c37645018a0228a21c2ca3b070a28da2d5c72b19423cda07fc72101fd15be0bc88e6858b21144c542599f3e03b416241bb8a2e09640dd456d96ee044c571456987ae2c022b3c2970585156e38a871d13b5152e61087ab1811144e65c8b868a0328dc2aa8a2a89ef25cc1e8899289eb28e41d78a0889cb0f5c54d44d1887626ca266cb7b16f21d6c5ba44af96ae2d543ad8b5083bb05340ee41158dce045224ec0950f4d1206390854a88ff036c2ad444988921df223ac60d032d116e385860a88b30f4448b44458eb226ba204c5690811110e4d289ab12e6268c3d2899e888323d446d83a3125110fe5fd8be5180a2fd43d28a5e887726b43ad89b083bb06f40ee442d821a22ca1cac01f00d6048a1c5c915124218dc48c432f8d7a193214fc17902ee2c8213fd0310d960b443ab42638e1a009a04dd0950135086e36e8fcc84031a4c34b827f13ea1bc20c6c50117f9057633f867b1421032e67c89be813b041c013c09d0402032c2f58026813b080404e8027076e2b340ae8201004e0edc065809d21e221140c6830306e6079467387c912ea098c321418d8d2a1af40c6884e82bb080401383b701960274193869504360574082421b909e2fdc64442018402086c0658027013a10dc1ca875500ce0a7c0798c0107310a7e34b89670dde09ac54f4201813a032c10d843703ca065c1008cea84370a7c04e83c305420a54013826b086e0e2c033418d8d7a1a5c54f842b0ddd057634b86bf085621fa082cf5d0ba5032e04e832f02ba009c10d874f03ca02447bb838d11320edc010863900fa01ec03c832701961c2c0c6895b1426041210dc32f197a0cbc34a809d004e0e3c44c83b70a7e086c1c5c6bd12cd086e04e8027065e0edc010807b00fa0e3c29f863911321a5410d849d11761c24811432f80ce0cbc0f2809d004e10ec21b86bd0b160e2c1b98a13085a292c3e48181198a2ba4085811c8877027401384370d7a0e2c2168181198a29c42c78a1f194a11ac4a08567001110b6377853b0d2e14fa1c5c6390bc609ac088432f80ce009c14f838f013a22641e182a112ce1af421b429f80ce02741e181a9086d086e80084a70b1e174a065c10d21f617240c4409d813a032c0138067064e0d9c42290f106060dcc0f28855053e31fa071c971054626d43f3820e81371a0c246809a81970794071809d004e162c1b980cb03722152065c42d004e038c422821b0d2a032a10dc027013a086c33d86991bf1086e216802701c62114065c21b1a76032c2668bfd0919086e01380e30b160dcc21691a9013a07940db87c911e6177449540e381c6027410d41b9941228dc1af8a1481c706e4071809d004e10dc216870b20d201fc03c8a73073506e6071809d004e10dc216832f0ba61c2c5419069147e06e2197d1a9086e1a5404e802703ca1afc197880b0dde1bac1388f6d09ee071c1c58373087621521c5c8df17d60d4a071c027071610dc34a80e30d7e1a0c24084d10ba210b48d488f30a9d10ee0f987c90ec228da216c1e5013a1612071c1e5013a174c38585910b0a1c247ae9069223e46a43c280e2865f1afc34184c10ddd06e65fe839a836f15bc0db8d17038637fa0dbc1b9036e33c2196c4cd20610a7e4cb897504c71dac6224143974a0d4a082c303132e1a3c4c2409d83ca04144b791ad013a04140f28983086e415c0f28105086e1af44b78f8900fe45d4085879b0d261a6434b821106da27040a14105804e0414131838d064e079438490170cc209ee32a8c9084c70414033411d813e163c0c44105804e0e3482b81050d2a009c1c6838f03ca047465284851912174c45887c1091a11fc086810b046e1c2c4478984823b009c1c681050c0e1a541c781e50b1e2c34458811d0f5e45bc0f4870b12b6284c45b411d804e041434a858f11621afc586818501a2079438591ad19a601944f882b502390416013838d07861a6421b86bd1162163c68f83c30d32009c21b86bd020a22c42c78189021604341c6838f03ca123413a823780ca199c0e081c910ed019641f8874804f009c032823704c61c2c0f283b904f5098e131806684f724c40cb4263846e098c6448237004e0ee403281e5032e33ac34b91fb153e3e72131c02700ca29fa11bc027077208da04ec70b00cd009e01386a1013a1d3a0c8c17b1459009e013800904c6009c0c8843700ce46a464481a90a5e09ec2e690570a9e02bc34c832d0512331417c805b143e477c14f432d815e1a644b38ca304d2099c526829f924a0d541f1427b9912173c538887e84eb15b451740278322009c093802520d201e403282631eba02ca131c09d046f019410dc1e50345080603381a98d321af43c780f513ed009e0328f5d013a079438781910b22068c33c8681090e34b4013820f2389064604e806502b707940cb411d916e2abc3b08ab2813b0ef4350806503ca09ec384809d023a46a44799069024e465404080790fbe00b420d80e302b6348414681a9142623845cf88d9032106a621684cb18b9056e42a84591426310a08ec09d077a09ec03281e50b0a0a5419382630b0a1c242c885c914ce278c2be84df035102761de870904f601940f2809d0b0a46a44799069024e))) (q (q (ReplayFast.packedGroup 6 0x85e10b89188d6316fc2e285c30fc21ac236ec5bf0b8a170c3f082250d6222d42d288c48d6301a403581e1003a007c0c4858d1232241c21388fe8c0f0144026804f0d61089649488b5003e181c00e818700d201ac0f08701013a22d4011806f0e161c241ca841b0b0a08948dc46078e1a01ac034806d00de1b7437186071ec51b8e45a86dd00d6007c090806903c20134027823711851b76380806b00a2013c036837b06aa22d4013884b0d2a01a400f801d085e02cc3cd806b003e22d4090806903c2161235cc759118d1ade653891c8d6337ec68981c31c891aae13382f90d823bb234dc9290eba2442348ca231239194e1ee8d1c8c3f1d1c31a8907024a187c4884635925a1d64490436b80a2013c1b546238fca23ea30fc9290c171d74496421791d2085c46845db8bb604b21bcc5bd0b7623fc1bc89068c0b1a6c430436b86d60d522c6c053009a013c4f2457998a62d5a296c8b716f5144e7668ba089fb11dc351868286bf2b6457a835f170912761d4849d136113d635e87bc89e71adc302449d875212741d1899289731aac23784e10971135636f8970893b0ea44c642b784ca0ada240cb1716ad10fe66d8a1909f910c635d842e81c31b4419340db81b60384680914318f90f8e4d98761135d0b2616488ca87ab172400343af89aa0ab214fc62309aa10c212ec6951619095e2cf899c827704ec2a741258b761c143808013179d03f6391861e819b1a5c23b86bf10fe47ec662917a80271c141d785030bee004c12b80cd0ca2140c358869701e2170409284a7207e03f40f0412584ba049407ec1611ba9004e34b85030d62226c00984f30c69004e00985d708f616442818013075e175c23d82570d6217dc07e80cd00ae296438283e3053e0f521f1c6dd19890a7e53686a701fa140c35880cd075e17dc12b805714b230e40ba86970026175c4128f77223603c40e98701024a05b41f583e3053e2acc0508aa4853f0f4c14f80bf16ce1a445ac43e396062bc454d871b00b90ebe39a80cc8027140c066865304ae1af453680f3002621f403585bf0ca23d8c65282890bee12942b989cd044a22d2009d0570d7a29b412b80f305ce0f1434b91fb0b8a16fc2e180fd019a18cc28186b10e02074c2f88bc9020e1c147b5842b14b20a2466283e3094a11b41cc817500262d6418a844316ce0ebc56a40138c1610fc2408b950e7e004c55e8a5711462fe2009c6e3002512068b4885b10be21cc3dc837916e60c547ab84f5130110fe240843f17dd120618a8513134510fe2c68abb11462fc207ec0fd04af0334328864f0a061a5c3828478844b140c34b8789032e10ac53640fd819a140c07e81f18e6a17da07ec0cd0ca2194c28186b10e0203c421f825714da21fc49386bd01fa02141b7816106a60d547a581f1044a14b46ea85910bad03f6066873701f910fe07887d104e5095e06686dd05ce03c40e986510ca618cc28186b10e02041c39a87370e0a3ecc09480fd010a0c040b08cc509e60d4c1aa8043207e11ec24e83c5042613246ea85d704ae0ea42404257862a10fc12b86b90b4a15e455e46b9964a2ccc59a8a1d0f4a2cba2bcc5a517c6272c52b4257820e262c4c9898f13861ae43d340fd809e01441aa40cd8a061a5c50f84a70e0a0334037802312f503362818a1f095a1c043fc857904ae041c7d980f30d2e1ba4360867f1b3a2064180805715d603f406648198ff2140c50f84ad01e615e417e88711031095e2bc87f90a06287c25680f30d2e129c37486c111161c0c083825705fa21c439e816d20e9095e0f482570ae6106c0149224911715e43fc8503143e12b40798697094e01bc0118703083615cc40ccf790e7915e62818a1f0d2e129c2fb85730af2008c40c45798ff2140c2fb857b0af2250450f84ad0d2e129c2b98703083600a48bd42578e7a095c2fb43cb87960f5c1e48b2c8beb17d45a0461f8d66085c30f4875a4560c52418c12f10e91e9e7e28f6121c51c4e1db8f5b0f4d0ade39082b68cc71c4c01344658e16140c53687090c8e1e2437886bb24561194014865b00f63daa217c70b0d2a3d6c53687090856191a15bc4270bf61d1428e8473111610bc8ac8831056e198a1abc35717950e7e1cf8a408ab7156c4ee871713f9236e5588cc915961d6c559401b9be2006a45bc75916ed22ce3a383848e731ce41a9488f800e26b21eaca27140228545198a2b07aa28ea305ca150c162bc243dc6991f1d004e5308a0d14d2281428c801290ef29642549043203507f664e8b20817702fc7db8835216e1b6405d4013861a07f400948758e323bfa2f5c5eb135d213e4d9883f935a20de3af89ae8abf157c5bb41a98d7a06a427d481b8fe60cca1cfc70d073d202e3848b708f931c044d747a7876e1e9a3d5c75f146d1e9e26486a104d60d9c3c691c70a4f01ec128852682f705e40bd8a1c8f0b04bc58040758e4201d23bec3d9106d1cae539916e85b340c4168c2d905a11bce07790368ddb0f4c58146e3971e244c7e083788b1b1d0c52a8a1714b6280c2c68a0a8c8321e487990f107ba1b0c2428f450c821b8a375c1131af91b8e7a5873c8d631a5c37946938cf619fc374467587d60e6a330ca3b0c7f28d43ad8a3889031af42e186990c7e1ba2160c6b3084e0b040978217090118fe319844289031bf424046378382389a306cc25170d) (ReplayFast.packedGroup 6 0xa961a282a4864f09ac3c684c90a4e083a164c2cb07d50a9640582c916f62db438688450d0a17f42fc86d10e862a1c55186ad04c21c047df8ad7064e0a04432839d0eea3d6c15242e985d22a1a193ca8713ae2b5a164c70119310aee32785c6844b1a5416482250ddd063e0af90b3028e0514299802d01024292056c327031e02b42dd870109160aec385875f19320dbe2cf8b92815b1c0424582bb0da220fc385870109160aec05680e18e2a1c745c240ad8e12038423d818f0d4202b43e3867300b102b6070848b015a3d740c1836f0e0232a415d4379904a1e0c20d87310bed02b60568f5d0ce6061a1b7c0e10e1a1c0424582bb06f2221c1b7437986fa1d7c1a1436f8d521d4c4528f5319660e8483640e1891603842eb436b851a1e621b3c28d02210d86385911e868728dc1e88b28864f1c04245883705770384193834506861c341b087010b761c2c5968b69176a2b9c5bd8bbf17121d14187855505750d86386832913650d1635083b70e9d0c9e193867316590ca63808026864f21a44d9870106860e0c38583170da20e84193832906fa0fa42dd8a8316f6044c6148bbf15662e2438b8c6c868726cc385873286530df413a42bb8a3217ec390890c831f1b4419440e185761c040704129a00e063a070c0e11eb60d0c2de87010da220fc1db87c303161a8423b80af0ec61b1405680b109e21c3438086d10e161c2432a836302520d921a1c6a10f8611dc0578f5b0ec61b1405680b1076e13c438086d1136616f41a1818b11b21c2432a43438ade17d2194c701064d0b8e0b68f790c3203ac8dd881485772d5c3af870116a50a962388b4880871fb402142759042411c51d42499f2a0924155426984d22074152423595e62c7c1f28b76844b03bc15d421782fe0c3c1d1918722d1078e35e887a831b01a4326413f8e4e09d2002c005031904560028114821f00140874139800a250201ec0050079048e002856a8203001408040db800a2faa00ac0050029021600282e280df00141a2406b800a135a034c00508ad014e002883c80a3001443e404f800a0dba026c00510d500c6002803080930014042402398021e6200fc0cb0f9d007655b8ec0800b230c45a8005013a00140f187010d210016091821700d2007c00e802300de01440028ca5023a16f438480490bde1c2c1ca841b186e036a024c70903c601a4011806f0e1617dc20d85110d3e0daa002c0510246001429a8217116a01ac034801f003a0134027858d027e1c341b381211ed60122028c123000a14d43588217116a01ac0348051003e0074026804f030e071c09f85f700a613c4059813902420f9c1aa8329034504fe035806f0e161c042c14139916a007c00e858501b6061a091c6b103c61ada024cbc7009204e429c9050800b001409186b1194d048e0f188b512a225942dd85a512b1036e45a804d009e01b62c2896f071a08da002c217116a01ac034801f003a0de40028367020e3dac0908584800b0d841bc81230e02122c10b858d009e013428b84470d62176445a806b00d2014400e806d00de0d0c2dd85c10e1608941ca8585178e065c7b18037034e02c47b882790e1a379c68080db046a0dec09f84b500090d0e0f1895506862542091c217116a01ac034801f003a02cc2c2870b02450de665285bb120d0d860f18069003e0074011806f0e120d8428880530e161a7c0c38ca508360dae339889e86c322d42de85c109e2253c2d1893480a717bc35881e300d2014c027806f0a22153c7ae85d686871d7c4a94225916a05e40bb88f6842f01ac03481e083c701a40f1806b03c1078e10b8ca503c616f41a1822506c20dac3ac893e86d7078c2dd8361044a0d0c1b5875912a50dae1b0822506861ae445a801f042e00740f1818700d2163c1b0836b095a300441d84a50d7601bc035806d1ec608942db834307161e741e28a65115221cc1bc438b86861c7445a801f042e00740f1818700d2163c02685bd06c20dac2568c011076129435d83fb186a05d4035806f02420e2c46b8963017e017421381a70efd0e2e112875906850de6481891906f21c3c1c5436b916a08942dc844106850d8645a82250b7216dc0f180130e0a24ca0f1c1e30c290d0e0f1892c842f078c11288b506c2085c2dc893c842f078c1b083bf12be085c4788013068625aa1b0c3bf042e08941b088ed06d6004c3ac88ee86d7085c1b08225116a16e44754361844a1d1c34d83611eba22d411288c306c216e42dd85bd0b1216340298b4b125e109c1b587a908831d6449d43618882004c11287470eb20d82220c225042e230c026804f038e007403480b30c0e182c3ac81e3088224ec09286230bad182e11288b50b4a2332303c1e30d560faa220c22503c622d402780a30c3e242c097817918dd0efe0f1860b04490dae4ab8f5d126d085e10b81e30c6a089210bc06b003e22d41b58121009e01340f188c3178e085c47281130e0a252a10bc2250e8e22d434d80130b7223ea0f1c2250e8e22d403580690dba230c0f1809d077e085c329836b0dc623d41de844111250efe45a86dd00d601a40f1809d20ae1af400f801d023a061c43d838d0e0a3dac1ca896e842f1b7446186e300d601a40f187e1077e085c30346e3916a075448843bf91861b7403588b500d2078c1128747009e415c02683df0d5629041df8d331221)) (q (ReplayFast.packedGroup 6 0x2dd4146805b038e1d540564095820e00345a4870116da16644cd82a503161a7c3a7809514520314482856b06c103167bb82950c8646a448f4095820e00345a4870116da16644cd82a502f6062c34f874f0e12391c14a86470b0a46a40f79069024e392421a802b008633ba006c48b0e1600342da80e5099e03c40598095018903963808107004e041c380870b01ca00ec2da800d0916168c5b685bb1cfa458439d40e58b6a06fc350874f001a0a34385848b0bc6016c33e80c58b22168c5b6403b8bee009a006c701020e009c2da8107037e1a843a783b702ae15fc0c5814d0e021c242df81ed001a27c401d826701ca0d5c153403b87d200ea006c00d091606fc350870b0e121d3c1db81570f961074062818b029a0a1c102858f22dd07b60df86a1020e1d3c1db8157031616fc385857f0e02017c3dd91c70b1e16ec2ca8209056207b2104c2a704ce0fa40f6c3530469055e384870b029a1614245876f083e07940ab869d0be6067c24a8e7a82af1c24385814d0b0a07943b7848b083e125c34e414d8e161c042458107235e07bc1f891ad20d2049c03c8025016621542da892b01af1cbc5bb400d8e161c04245810703a600348d491ad20d2049c0138079004a0d84059821500321a6a006c1bf0d421d3c1db8701020e07b4482818b0afe003407280d70b7e009a06bc1d307d2035a072c66900aa11c206bc877007709d4333400d83da122c0df86a10e161c243a783b7020e24143e5841d0076062c0e98701041215442f680e5133617dc2de91f90b76055c0418e7d001a05347dc90eb206e17fc3f8831b00ca091c3df80d6841307b448281d3037e1c040838511004e08160df86a10e021c24102831b0e9e0a1c24580fb097e041c1db818b0b7e16f46a986f31fe616ec2c78567211243ec11b83590411144608386a10e9e0edc482857f0316074c380870913e20d5c1538267195e0cb401380650b7e0ad41f4866686af01548c5831b17b21fc20f6c1d3037e1a843a783b70e02122c0838295051a07b401385f701ea016c35584cb0a2211a48d985e3049f074c3218ce717b223720f6c701020e009c0df86a10e9e0a3414a81071eee074c38583b70e02122c38481ed03521aac23386f114b201ec03f8083049e482c1f491610a920d5c09446ab8352074c2f1805b0d82117e13a83e9025107b62f7848b037e1a84385874f052a0edc38081ed031645842dd8e7c83db074c385864314861b642da8b74837f1c2c22f81d3091607b40df869b8b6a28a20f6c1070e1607b466e81a283db041c29f8acd032d06fe22f81d30916041c0df853f03da2b343fb8a430db213ec2da90e089f71c24380869509f506fe18e845f03aa074c34d890505e206fc0e0815700ca47e40ec85f70d551a6e22f81d503a61a6c1b086ab8b6a30ca1b0c10706c217da34dc10708be1c2c2b5d1a9235a049c2b58019832a00622d7cc7919a214e4666445f8b4616d42d7848b020e1c2434d80a30d561c2c5b78b6d08be1c0465e8695077213ec35b886f223e1ac406246b78d2a32f438081070bee327c28586b1235246b48ca8c710b2231f442a91d90e5e311c0e18a5c8d631614178858f03b20e3c8b78b0d00ca27c415a8aa288bf16d42d7848b0b461a6c355870b16de2db408386b10bee16ec0f685bd1aa641a44b7858508be076487d823714511ac62da85af09161a6c355870b16de1c2443786b10bde0312358c48b0b4616d45fb8b6c8d57041c384805f04221dbc0f2848b223a16d4385841f15ae2dc40ff85f312111a762f9869d033631942488c688d3b32142488c868d3716d43858a868d2317cc013468d820e3162338c07d00f603e407b8b0a89f707b43c580b909f61bc403e807b1171198e54f80b901e217da329d15308c21bc231ac7372415188e06786bf1ed917f60b685fc803f176400f461f867225d230acc8b17290bc6669896e81db136407640a58322029203bc0f300ed077607d82f081af035c0ee460b854619c2228c47708a1181e3b1878e81db03b434645fd82de3ea22facb0f1635171e8488b4488bb11743f78c6085a30b44196420782d6081a2c6c705146d15be0858aaa8223342c3dd4077953e01dc144811085e31b7c263849b05e101c6038807b1ef115ae01282148a9f041c442452f8fea069c0d98eaa8a4f041c11fc705235908e611f82391d110a3e29789468473090c11c8e97051e3a4226bca491741002638280088993269c26b85c90991144e4d386631335135e46485350a2513263a380ca83bf200c4d641199e9204640ef44ad89921c14256820c899326842d989b1095b12b43e4869d0b7e132438589a08993166c4d244ad91fa1f22162c28105890c4e771869f016211f401480f3052a42448b7870b094e1c2420d417d879a11cc0bf83130df21bd437d817c88e30be41338c0e88af140c0098acf14d9110688f91af0bed0f966578bbb177e02b431e8b8115290efe5bd859f13650e865b48b5d0b7e2d7a1cac75f14690e2e67b8b5686471c34152c2a506462dd21c1cb490b462682191c9a10e020c8c1c18cfb16dd0e0e389870116da1c2465e85a316920df621784650a06191c0f48789066e02c2191cb7b0e020c8a1a2c7af0c310c8e1528b6d16ea26843848b71197a17e456b858b15e60c346778b770e860e741db8027150e170c1918cf314dd) (q (ReplayFast.packedGroup 6 0x11e45e742e380be07943b782d30b763ff41e185f1040a1cf42c887030cfa3e4440f8fad0fad0aa633090d111b5044600b805f06f6078407c876f00a60aa4088870103ca08141698ffd07860b8c20184e685c7079438285bf035d0aa602f837b0e0a005c0f080f90ede017c029837b0c3241a42bb845b05520b4e1de83a918c10aa6258879908b60e641e186a32026184c23c401780be0dec0f080f90ede014c44280170ef20aa412484b10aed0aa6382897a82b3114420b4071854a2d8a00bc01700be0dec3b7805303c203e40f2820500e21c041e185bf0e0a060c08e8dd9035d01c638083bc802f0b4c30c805f06f61dbc02981e101d603e40ac807103161c14442817503ca081438082e3055218d400b42e383ca25c417180de85530f141ad80df10f22a3c2668b27074a16dc407881b15d901c6169861900be0dec3b7805303c218d403842039a6a1b646a4407181f2221400b807082970ff4656407181d603e40ac839107ba1dec038888503ca0814069805f0ede1c14380820305520db42f88705099a0fcc2ec8703096e0bbc23d808d0b6e052c82a8dac85df1de4404420387ba1c040d7c4cd0b6a12ba0acc88503ca08143b7873702b245e4849877b07260bbc33f87030eae1c143cc841f002e1c041b6860b0cc22f741ec8aac82b31dbc0f288850e6e081402f818b0afe1f2c2df87010e061c141d48661041e106c00b860b040643bc0ac8bdc802f257400b81af0da50b9667081b1189d0b4e02f83708587062c2de808a8567276460585a518210aae0508bb8854f1d6c57340a196022f0451c8b870d520282152cb670eb62da2143cc4d19be06bc69f427d92da466c5db427b8a2a2e0c5b18a3517221e945d74277a0ba269a127c31f04fa2a0206fc5bf07d102a606f82b5071202a2124c1e50be214ca123c57916a9091688e92250d3e2cea05ec0330d3e1c247ae889f00b200ec05e841a8483041c569423d8d32296412441ef947207bc5144235879628520b4c1691f4908be34c82aa8433067c24a82099ce239b46f6847f1a0d081638281e98e0207a45bc81e90026323c4d0414b8a4a38c46a58ee11e623cdc799814b048213b20fdcf290a4a37120f7c5b3144907b60f68523037d07b671a8d4d037a3ad20f4c0130e023c120dfca991c7105ee6288c77037a325a0a6c5730bed04064d2814d0e16269c080870504ed033606687c0829b26940a68ce508261c3c7ae886d0302008403d8456829b1c2c4d284d1020316fc4d387050e1604043a0814d13f5040638581070b7e269c7ae8ce509ea103c2958101074e0f040f289c082af1da44d6414d8ed627e2098c767135d04a60c0846481cb1d744d340d79d76380c29c8eb6818b18c424f862c81831a6444688e30bad02f634f807d09fe3dac01480e523f500ee0c587cb08f61f1a019c095020e1c2433980330076161432381ef07e241a409388550102195c3ef802d083631fc5ec82f51d86148c765403b8d3e1d3c339803b08ca10bc0f48312807700cc0838673159a3ddc34f874f0e1202f4014802d01623dac07a91b509be00ec1b28ce7049e476c5db872d05a628d205ec033020e19cc566869f1eba025438480c10736035c33e80e5094204a432180c522021b1c1b9865519ce2f6405e412985860c0a05ec8dd017a3b0a072c1070e12161c01d40d78066041c3398acd1eee1a7c3a785d90e1247ec54f84a508563dac01d8a430c8601ec8da84df1cfa1b641088ce7048a093c2a48547176e368447c872d1d8a3dcc69240c18d3e041c384867f0d022a7c2538783007500ce34f874f0ce602540838709071a0e3c0608f771132008431c846500fa01ec03c91b509be00ec2c1854723f216ec3bc841b0f120b843158caf045e145401980c58b3e219a060c69f0e9e0e3408391ad0e12191c06085bf0eae1de433e87c68183041c38480c1177e2eb457381f3104e0f9418d82e50ca9030617880c1146e0f5c1ec8aff195e0b9413d40c185e21d7c5d38a3507ae0f6457e8caf05ca3f6c32a831a812b0034083870916921c0404a80270b7e0304323855e81830254083800d16921c0401385bf1eba030431c8503015a2dd2060c00d16921a7c04a8f5d012203040838701004e16ec3a787090076209473e87831ed60edc3e540c1820e00345a48701012a009c34f8f5d0e9e1c243488a7701e2226483580571fa201641bc4095820e00345a4869f0e9e0a941dc801b820e006c8d7800d16921c043dd876f00be2db42cc899b054a05ec0c5869f0e9e1c2404a848f052a115c7df865f1cd102560068b490e022ddc083801b235e1eec5b6859913360a940bd818b0d3e1d3c3848cef0e5a1cbc04a861901ee0a540b0864706a6092c1aa40958ede017c22b8b750cbe0d8c0988e7e8037041c1528b6d02f6062c0068b490d3e1d3c3808709012a031400d81ef07e2392406b8e54803709e41528b6d02f6062c2c28f770536390c11e8d011ae60b9c5148ad716e20c7c0fd8e4906e60ce400d81c70692391415982190fa6212200dc34b069a04a400d80c115450316083800d16921c045b6859913360a940bd818b0d3e1d3c1ce8709034e28a456b8b71163e2ddc18780c50b0a3ddc5e38cd70382113c40787f3064a1ca439785591b02152467940c5820e28a40068b490d3e1d3c8d4812706c20094281856b042a) (ReplayFast.packedGroup 6 0xee47e48b8d108a0a04553401b80ce02ec3b589430b7e1c2c38980a502423d6c384839d003602ec030859f1f9207f456d8b21171a21e43a2830f0d0a2a9c1e68bff16c2203c29087f3054a439a05dc067041a2a4438689af01762d4c0568027135e1c2c5bb85bf06dd083603389af04c609e41068b93135e1c2c2cf8b76841b26bc36881070e1200345a9870b017a2a0c2b6876f00be186c2f9865f12b903fe5a980bb801a26ba033c6d10956019c05d876501fe17145b240ff8da2019c25585c300c202ec36884ab00ce0c9405d8765170a0b8c57f812f0e4a0b4c36884ab0a3a11cc07f8bb1202e0f141ef8aaf017e083207fc4730a3a1a1c39f842701fe0c6e423854485c70b4c05d87650da2019c25585c50b860f74878832116ca2e142df90171e8a0c6c5d882130ac10b4e05d86870eca1b4403384ab05a621e42e28aaf064216fc17142d381761d9459486d100ce12ac57f82d3170a0c8418f83258b7e32fa18fc7250e7e0bba169c6d100ce170c25540bb8da212ac05d85c300cd02ee3688067095617143688b8700ce12ac1699017078a16fc18d8321177a1d0c38b8b6708e60c7c3c08aef10b602ec558887905de2c0205dc26501750c7e3688067095616fc18d901707ba0c7a169c6d100ce12ac2df832105a62ef218fc6d100ce12ac18f85c516cd0c7e190831f15622c041e98b870a3a07bc05f8473041b2a5c0bc820c863f1b4442284aa86371b4465f8b948627148c2948d9685eb0bd47a185291bc90bd629282f486171d6457f42f58a46377a177c311079214743378aef0a3a20aa171cb93165205f45b242d3976618ec30642bfa1f601fc21e42b39a7a06f431b41df83be214c45e42ab87b21bb2154c4e515650a96394833284f7288405f8b30847726e425689e083df1e145c340efa08603bc586862283d7174427c85d6838b13042444015802a1bc2030c0610e1607120f0c1390a75071651c80eb145a05562d28972827f1c1404e40eb80c203ac2df870b027e1632075c06101d61c2c51c40eb91661c14030c06101d607ba088c16d022103ae0308a25001a25ca030c0eb145e28a40aa870101d601820aac5a9147103e660a89730e020272075c155147203e40758a3a82ab055451a81b101f228ea0d8c6bd085d055651481b1147616fc0aa41b18e021eaa07cc0f914520556516859f12e503e62dd815501f216f451341558ea218fc009838481f328ac51485190e0228dc28083950e0228dc3848a31001e10c451940eb945216fc2ce8a2c81a70c2c0e24061813a25ca029c52516dd011630c876f00be078402980610476011406980f90ede116c384800d09be19945a840d3808a01840f080f90ede017c30c89270de22ff445d87090cb502a605f8aae811b023405f8ab30eb22ac2046cb690eb22d9a022c61903c21dbc02f805300c2023411d811103d6011407c84ab124e45c407581e504f6067c0da81b10be236046e68de11b6621041e184950486375c13c80a8808b03e4255892722e203ac5fe86f117aa034c0f285d90be20114127872f196233446358243006e05540d98f731986333c1e18279181e40241f7844d19950a1e5b48c4b16cd03ae07c84ab124e03ac0f2917104f60a1c2f88c54850f17c40d88ce884f71cbc127cbbd0b722d4a0f5c0eb03d6337c0d88c4c83d712ac1278cab18be03e45fe86f1124e123c8b881b3113a0f0c4208c0f0a76296465b86bb056a07ac26d8aa0849f03e4255892722e2093c24a8246849f06c46df423b8d1a2214046806103c2186407c84ab124e164410c84ab01f2249c8b885a50b462d5210cc615172d02360f080f90ede017c02981e50b7e023422d81af801a1c2c090cf65169102360f285bf120207942e285c30b7e17c403081e101f203ac3b7805f00a617640888619011a14cc15681210316121487d88d3108a1034114832f0cba08ec3328bb715fa187c38f89791a1a0acc0d88c4d0b5e34bc7b98cba82430b4c24790f117ae1694663408d8a3e07942e285c30b7e17c403081e101f203ac3b7805f00a6176430c8885235204840168689011a2ff406083c306da0e640528e6f0432320a046c08d082a1c3c26f408d8e1e420c13d406183c21dbc02f805303ca0444030870520d217c40f28701035e1c1407c876f0e7a1c0c2df82051aba1b0c12785c3011a189c84082f50c82062a127c02f083612f2046c1e50e061cf438085c50e0a03e43b785bf040a357436186310a7a02345e741af908a16fc0c582d280c33e94030876f00be014c0d781e503a61c04382845d02ea081448084cd0b7616dc15541af8ede017c0f080530e0207941e180f9040a1c143b78703035e1a8c23c41af8e0a06ba030c70100c21c14834406183ca17c408886190552017c03081e10ede014c1278ed880c30444154870303c2079439e86190ede017c029824f0b76163c030820506aa0d4c6ae8fad044e210431282a307d21a947c2424f81f203ac0f2876f0e06093c38284770806023415f412390c21214091424f81f203ac12781e5002603e407582a50f32100c8068d5d0be21cf2127c1e50026017c3b7870505de11ec6ec83c306da0844101828719c2313c69a824f1a550aa60f080f90ede017c02981110c320b8c17a42a58cc2236c15480bf05490bd6169876f0e0a1c0c17a8bcf0f3237646fc42f58cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x17c22d824506d60a54585865f07ee0252007c70b001e01d40418033001a16fc2e180250cee1a843318007003900960198075001a003c04180ad12e6170c02380490f261c2438080bd0f1e02cc3aa86c3005200940e3865504fa107431082f4817b03d473e85f68107003434a81a880eb003c019800d0e1216fc34f87011eb606c42e185c500ea223c2fb40758b861374282849b0c0e006c36189e1138e27644f9827d08e601d2007c709001a16fc00780470d3e3d6c3858779213a1f1c33e8756808f00cc00685bf0bb2171413b87790e0212240e586950d7a22c465e400f8e16003c0248033001a041c4c68709010611842f785c30b8a25cc38081cb0d2a32f482b82d9073a03fc0238335151a14a45e3404780660034083898d0b8617144b98cbd073a03fc02380bd0f4503fe019800d0b7e2db44e18323132a27244e9817f0a3a11cc1878717070d02f665e839d0da200cc00681071c3a162c43c89930772262c13c89a1006600344b985c50b7e176416289a5133e04642a040ad93a212b45a44083801e0124019800d0b7e17dc23185c312e6001c00e86bd0e02415c041822502ca145c54689b7178d020e0068007006616fc2c1846b117e007611d89d10b3626f2007c70b001e24e42fb400f9eb60e743e187090e16191c380869f009200cc0068107131a16fc041800f09fe191c2e185ef12e605140a0887921e200b44c5899313461a2420d87c7079a2244841813308da204c13e877105ea2bbc5b6400f89fe1c2c38080490e1200cc00685bf015a170c2f78973178e006c4f089d1138e27bc5db89d917e61494294800f003a27cc15e9082815b1a7c13f800c8107191c3ef898d0b8625cc041837302c621e4878898b065a264c4d183cd038e1d14448830f13420d2400d880f0fb21f544f940838bde170c32387df02e6020c0a380950d86405c1a7862c812b09f422140838bde170c27f84dd005a04dc344841b0f8e3874841846d0f4609f44e189c900ea273a024c1070e1200cc00691a906c225cc01d87011eb61c2c28184ff1f2e41a4093807f005a00ac0128689042a420c0db822d06aa387201dc70b006600342df89a501fe2672019c00d0b7e00cc35e842f035d00ce00685bf02420122006c70b012a02f47ad808300761c04083800d0e12146c0948715032226a405683b7006620fa056c98d0772264c056836b0ab226b408188a714b2267c4c583cf111106462cf800c82530034380859f135d03fe2cd89a0817b1c2c006838304ae0034385859b0705020e006870b077d00ee3858095001a1c042cf884f0a06166c4ce40338e160df47ad400d801a1c04041803b134a1c2c05e870d1eb600cc1dc400d810603fc01d87090ede00345a6869f0e16091423c400d801a2692041c03b0e162db4389818b0e1a03fc38481291eb6020c4d286470fa210bc14a87890de248ac016812707d22b6c0c88275022635ea094c03b017b02f44d240ff8076020c4d28503017b00345a6408380760126380801b172100ee0948cbd0e021c2c34a82d3017a00ec08387090b7613ec07f8049133a07042fb83610106119c73e85850602163c12e83b883831c2405e85bb01fe1c0465e86950ce2041c1dc876f00be2c2c53983450d8209743748f831f22196c4f390fe809313ec65e87010e161a54083800d077209042fb876f00be19c43dd841f00922c2c26d81c10f5d090600684fb0d2a041c437808308ce39f47dc830109b6070612e82231c3903fe2dd86950b7a32f4380870b017a00ec083870909ba11842f785f301fe00344b9855b133e0ee423780ef0efa262c12e82230b1e38741b981b7134204243d140ff8e161c0465e85bb08c217cc2f7850b09f616f40838b491696267407f8585058a40dc0328a2503820bc41dc40ff9692041c8d6892b0aaa03fa094c2d3007604a40068b510e02006a094c03b025226b205ec03b020e02f44c6800d048102f6380801b017904a6256899c817b1c2401d86a10b7a1d3c1db839d0e02018407f8715017a26744c984f7135a26a42f5899f0bf21a2c12f8380817b003458e880d168d00ee385803b012b02544d0403b8e161c0401d8129017a213a01dc69f08f616447ad85bb0e16041c384867300b200ec14a86cd0d4e0b8c15280ad15c10a9603080ad174e2c9c5c185f905490b8e41d85031fa502f6380847b017a16442f9876f00ae116a169c9b3001a1c242ec8b57175a1c0438585bd0b762efc04a83a11712155428c800f176a10c400d8bba82531c0443681291eb9097e34a825f04ca262c43b8a5905f219a436082250a12016c607900d1f350916912833704890b161898ec10a4a3642152c71d0a3241ea131c52d16f108361068229972e08463ad8b94841b306c5e18c1883fb2cb43ad8b2a8397006c4d640bba0ce346c1c68d18814b05140a3807f005a00ac11480c480cf0f3421380bf1a9d006e033801b001a12b200dc10701761dac03386d11286006c4c6884f133a16fc3858f5b134a268438485c51352267c342863d014a1c4c4c981cb132221e4030817d081502961ce8989058a0ee200dc6d100ce02ec3b589430ebe006c1c58ae70e1602b47ad8b7b152a1c241dc803302262eb4413876f00be46bc0ff865f0422369200dc06701761dac4a1801b014a0486385859f012902962df8a89169a2b6c7ad83ab0e12) (ReplayFast.packedGroup 6 0xc4c4b989930d0e055c4d3817f131617144cf817d0b7e26920bfc157134e019c189897313260f844c885bf063e26920abc6d102ae0c4a0aac009134d04064c98101131608144d3814380120c4a080c6c102021a6452c826700b60e0c10e4101862608144d385970b5a0e14080899c82570f7c033d0ab202e170c2e283f707ca415c2df8067056609f413f82770482095c05f8721084e1584417861c80cf019c09583e50b7e405c2f482bf028504ae82e80678b8a170c80b83f707ca1d5c82b85bf05f643c433b86a7025617cc03387490b4a05544cc85a5131616940be89c680cf19dc59e8a6b15862fa403383cd017e0ebc44d8d511a9a12445e9412b8e9a1d24145889b00ce05fc54e8b25144209ec5988b39038e109c390812b0c3905fe0bf8a0714ea293c531830f020e283a0bfc1c702fe04ac15b8ac515722b0421384730e42147420c8e7506fe0e1a15bc17d16c5019e59e8c0b14d62b0c5f48067182d0a2e1f881c702560adc37e86fb0dee0ff459e8c0b15862fa460b8bd304ca109c145831a87fb168455a8b1d02fa2f1215bc2b7167a2b0c5f48c1717a609941e6866b0bf6301a15bc5a1156a2c745e28bdb056e2d2a1f8ca6b0b42291217dd0570b7e1d5c1fb85c5228640c48339119012a100c1f8858505f50f962e285c3202e0fdc82b83e500c10e8e2d28b0484b7096c851430f87460c3c15b43fb8f2a17dc07d843287ef006c08cc5bf0e0a04621f9c73d08d23fba15fc5c30c92405c15f866c87df14743d942fb93c20bec2d089bc87cb0fbc5c1430797fa0c1c34942e385c60ccc1f282bc87df2bf45568baf05822d8a1f2c2c106490f8e0988312879f291c5cf42a98d821a641338a5900b611c2007c00f05510f2e2de91d9206e16421e4c3e7186a0faa0fec6b30e4614c2006c00d03f9077e00681de842300341084287801a0a1a038c00d00e10f0e00684ae848f003412341ef801a07ba127c00d049d028600680a0878300342fa43bf801a135a00fc00d003d0ef6006849c877300345eb43b7801a15a21dac00d11b50eae0068cc0875300342a543a7801a13321d2c00d08890e8600684d0872b003421d436d801a0db21c5c00d07510e260068d14819700340654385801a27fa1c1c00d0fb50e060068a8486fb00343b6437b801a1ffa1bcc00d0b4d0dc60068bde86df0034426436b801a21021b2c00d08a90106006804086c700347e14361801a12aa1acc00d10b10d5e0069054869f0034767434d801a2f3a1a5c00d18910d260068baa866f00345494335801a2d52199c00d16010ca60068b12864b00345584323801a2f9a190c00d17410c4e00689b085f700344fc42f5801a3032171c00d17650b660068b1885a7003459542bd801a2d9a159c00d14f10aa60068c12854b00345c3427f801a304213ec00d17d909de0068ac884c700345e0425f801a2f8212ec00d1771095e0068c18848b00345ca4241801a307a11dc00d078508d60068ae4845b00345844229801a1a92112c00d16f1086600683bc842b1e5c29185251ba108367fb839a83f338bc79381c91a9102d67f084a9016907a6382801a812700340588295012639720e0c5b5095906c60068bbc835f003426681e904c506a65fe80930ff506466f3819f18e1058e680819f188d04de09b81a718ad02a6833909507350236006808d0151025681891190bed020e00680830b8616ec0c881250b4a0862041c00d032204942e185c10b7608641c2817916ce2ef45e084730e2a020c55883d902c6215c2b1851b16f1020e00680950b862f040c88125070a020c1e289230ef621dc22a4083801a064436085c3178204945de87150b822d9c35a83850b7608640bc875310ae22a428d904916f2168c123870f0fa2020c8b38bab03522a4a04ac00d0b862f040c88125177a1c542e08b670d6a16ec10c8473070a05e42e785690ea6215c454851b20922de42d18563048e058c281870f156229645d586c1012a2a4c8b381a987f618cc40b41918b8616ec006820d09561c142cf84cc82c701743be81d309ba17da0a0c00d043104de66c819519ad04ce0068228825333f40d381ab18d5049e08381108243041c0224119801a240207fc1070881025604a86c104e21ef404183b501fe0f7c2e940ff801a09c41cd906f03b2406c22a40ad801a098a04ac6c10d2e129c25886ef14b211f48bd40838d821a5c3e8850314da3dbc25382fb0c2101d60068436801f003453e812f16350036083800d0652003c4c6404985560aa2023c3cb12fe08d201fd14100b500ee2d8815680131d9c01d80090b2e2e4a004c03b0bb21d1c004403b8ece1d742ec85ad0b6216a44d789b30b9200ec2c889610e0a2d2201dc75d0b621d344d980610b9617940ba87b1133d00ce21f85db0bbd0076271803e801f003400783170e02009c4d7400f801a003c00e89a6801f1c9c00d870b001d00961598dff1a2e0724750400f803a00944d6801d001e00cc4d2800f0d7a018400e8727001a17242be89a113461c5c01d88790b96262c4cf80bf0eae00340f286bd044a1794691403b8a320c5c1b98e1d132230fc61e8c2710861602019c727001a07e42a985c916d900960068589112d0076006801c801f0034007801d8e4e0c5c013400f8e4e0f8a006c033001a16fc384800f0e0200ec34f8f5b0e1617142e185f30ede)) (q (ReplayFast.packedGroup 6 0xe9a1d0c6d10741080610081ca865f0cbc0e544158dc2072a002c0050395086e10d81ca8823218c0e5440b8c9a072a203cbfd039510165e881ca8803171c0e540d38da2034a1fecfe103950fde49381ca87eb3fb40e543f18906072a1f7cca3039504e609c81ca87cb14ec0e543e38da23faa125c6d104950f5e3688f7a87a7233c0e543d19106072a16dc2db03950f3e25d81ca879b201c0e543b19096072a1d6cf5903950e5626381ca87131ea40e5421d843a072a1c3c83b03950e0621181ca86ff29b40e5437da022072a042c08503950b7616e81ca86f31e1c0e543618762072a1acc7c103950d5e3de81ca869313ac0e5433b8952072a195c493039501a603481ca8207040c0e543258b16072a190d16f03950c7e368843486371b441ab4317a0ae072a188cc8d03950c3e7d181ca84e709cc0e5430b8c9e072a184c6e703950c0e36d81ca85ff1b040e542fd8d7e072a17cc6bd03950bae35d81ca85c71a640e542bd8d2e072a15bc65103950aae36886ce85171b4418442818da2195a13fc2ff0395098617c81ca84bb140c0e5424d89f2072a114c50b0395088617e81ca841b14240e541fd8da208a20e8c6ef0395073e37481ca83771bc40e541b98b7a159427481b90b7e0fac15581bb039e034483388a0839f0ef405f82191a8d06ee2dd835f037213a42df81f3061e22ac3db856507d60aac05f83b9041a05d40e8812f061505461dc85a51c39051e5c281f30eb20a9208cc2210c5d03e66208324801303e40a385bf00120f7c08c898a828f03e41ef800905160c9208ccaa70b4a0c9208bc557077503e6033800903961d5c36580f881fb072470040f9856e2aa2052c3dd06dd00ae4a289ba803f032c00f89a6803b041c1b7400984ba0464004825d003a072c3828769048a164c112400984ba002400e875507ba0f140e585c90b960f5408380f90056018415781cb06061da4199827f057a08d415282e3066e104461d830d0e4a02943b98c2b185a388429b86fe81f30abc0e58381039600ae27380f9039600ac3b482bc8057072c203850d00c21ab415780bf0ed209fc11a82a505c60cd418687250e06029485e8543069238fc61788330a6e439a00ec01d04ba00243aa83dd078a0abc0e58a2f00560bac4cb8321121e2be43cf868715ba0c3407e85c90b96139c5bf8b5f169e04bc05f84b90daa20cc41c870310461ff43dc8b990c02180c41485b9039e10044a640fd97160c842d289a6805727ac015825d00120f741908a2f055e0c5c07e830315160eb413e85c9028e09fc11d8e1a81fb097400483dd005600743aa8321039628bc0f284c9134e051c2d28b8b0b96139c286840703763352015c25d064200243aa802b134e16945c5870509ce0de2015c25d00121d541ee82af03960c0c54589eb04c200ac57c832100120f14157830d075a000408b80fd17360544319864505022e620a8c73d049a18b207ec0fd0aba07f200ec107003903e63b48332803b09740ba81cb01f205442e687050b9200742644151839600241ee838d06f6079407c8391000e3f7c13f815103aa0aca0a8c3bf1c021c141988150803b072c3b482bd048a0074112427f839607bc13f8769025e2dfa177c485041d0afe382833084bb006c0e5c2bf0e0a097417785a50395024e44c809282ff12640bf401782da005a187c3d909e50bee416826281f703ec395424186220902177cb91057e0bbc5dd825d0e0a2cfa177c5bf173a09743b38705176d0afe5ba82bf13590b068d6839a857f16dc12e42b38bba382a132cd431c5206f47534259a2ea042c2fb86e50dbe1e6a0e2c7031f5903ae7438d2b037a3842073c4691aa6071426284cb0fce1f5a01dc1a3235a11d2004d0ab20ae00ec07380eb0ed2002455640eb8566019c12c80eb16fd09663ab86c900ce2d7a075c0e720ae019c3939017215600ec5ce87450d0e0a2c5cd8265084e0cac2398b8b01d60f341e790e310223edc41a840481cf019c073403b80ce00ec073c32105661d5c364905700ce1c140f2827b147a039c12c403b857e415c01d42bfa0ae019c15f837d16850afe0838067145e0acc3ab86c92156415c80b8add16be2aa45cd8b7f017e0b0413f90f10e0a46b405489a716de09ec35742b78ed20c92159c5c900ce09f6382889684f709ec030827d0642098c82b825d0eae42ac3648325057a0f4c1e680bf06660b4c26180a9022e07941a585dd1a4509f613e803b173a141c1bd428b955a1da4554427f86762bf213ec27b20ae2e8c2d889b284f71d4403083d107b20f5c13e827f16460e241ac827b15f109fe3a8807484fb1d743b081b100c20f443ae83d707b21d44169838906b20ccc13dc8770ef61c1c11d42598bca178475c40ed81da096213bcc6705a5037606e81d9023500468b08091002105c62d18246809b46cc44684f9009a05c42fb425790ee0d82111c223161904ee7278cb5027509063928880833b0f74033417f8982163c1fa848882fb067458a8d5682af02740aac3e3134d04c609889a2828726cc1d28101072904c609883a102020e94098c143026216fc4d34143934a050c4d381318626055c4d681010261050e0a1897313261d1403383e113221c941774143862625cc4c9898b04ca0f340aa89a50286269c2e2899f02fa1d2c1f741438286264a0aac98b0626264c2df815482af) (ReplayFast.packedGroup 6 0x3edc43988ad05722a945328369158d00e62b885730aea00f401c805503c204e40dd837d05d60954387865a80ab15cc00d403d8be215d42b985710b7a00f42ba85730ae2164433e801b03c100f62c7801b03c20b8c19d8139037619fc833803c807317c42ba857300c216ec2df85bd04f20e748a18055052a0a8414d828d23f23e0c044868f04ae006c14383a5011a06ec14f80d3076645d49058e15004a02ec676833d0071034e0308d29104238546934089820e0daa02ac5750ae615c42c88f5d090e006c33e83f703c21eb2021c2a7046900de210800d9cf20152002c00503ca00dc006818b01be00340028101006e044402280430ede017c3e5818b0b7e020c2de83e70872079c2f9816106aa0b54023801b0815011e10287030869010e1638161031616fc1aa83e6806f003400288850202044410c838b008a021c0b081e50bb21dbc3e5818b00c217cc04185bd058607e421c80371a8e3ca47928e2d03f612d429c847f0b720c8a01bc067008d0016006810100c2086400280370716034c06c80892352042c69480431f1a360c4b880eb0db207e206cc101001a0864002838b00c2019c0a180891d5646a40858e011f1a458a069c101001a0864002838b0316018406980670b96050c7d080891d5634648d480fc81a700340c58101043200141c5803700c2034c7d0808923523e04210804786a6011a069c5bd06e1027e0d681b3068100de006809f05fa0bfc8338037000a08640808061071609d404491a90841027e0698101013e00340c58037000a0864030838b0286010c755896f104202447bb88af230a03d40e840d3813e00340c5858f006e001410c810100c20e2c0a18eab10420cec0c0847501d6104464a82cf092a120204fc00d0316163c01b8005043204041c5808922ea057402183210bed0226030896f0a5e10b47bb8e1500ab458c700404382020e2c0028219001a01848d4810b02ba3e341708275084100de18b8005843200340c581010716010c694858f011200142df87550b961724013814301a634a46c680371eee346421687cb0afe0ddc06c809f0e6a1cdc24f8055138234e4107409f870206ec1f78a52800b022400680430316163c04883e905fe0cec4578181016e01ec03c800507f90226006818b02020e2c10c80430b1e34a43e58089013e25f4069ccc508e9027e1bb86d500360dc44f68705035e1cd43818874811300340218101071608640c58d290b7e0f54013814313823ac438280531b19010e080821912de0864006857f03163e24085815d010201fc0c3809f008603ac0448321037a034c8bb85bd07c503ae006810b030e027c080838b043246a40308f8d1f1201fc8d6815d22ea3e042bf820b01d607d420a870f0b561f345718ba903fe2a420fac00d03d246b2021c00d02163e34080838b235208640308187013e3e046aa91ad1f1201fc8ba815d0afe179c021820b043617dc080838b0432050c0fa8a8a8437027c03c807f10a2086c3e685f702ad010e03f8089037a08bc18f8705008605420dec293050a1d54158408992e202241514073835631d40de8c4e800327b44ea800113be1b5c039420f9b1a3ac47568e010a4a1122044c347041d00e601c86291a2202241ae82f320121fac4028225088e365413283191d1908967528e8b060a364a104c0670eaa016c1f280070bed003610c800d077a040403081a3032e46a47bb817c83430584022417980360972006c21903ca003403387550b7e0ef408080830be617c42ec811100c21dbc022807902c2059c63081a11eee06e41f08179088608920bcc2cd18c206a4200839505c6122c68184a50d060c547cc8b6d02f20822006c1e5077a04042f980610482011403c816718c2003400d841904e500360b385f10e0a081400683a702ee39c42928d7884830ef408083e9008a09d40b38c80844b09b436c82cc83ab174c04185d68287040403081d50696040401385070203050c11281010262170c0aa42258262085e1bd85c3074100fe0cb858506ce0a8401f404d85c6013486b80848373170c033815106b61c142e281b9000e002439e86330e0616fc1a7821716da0914343806116422e3457b8b7d0bf214647fc82410a46423a10bc009042e01841998225054a2254169421780120f14030835f042e2b5c56c889515a1085e2ce8b5916d62c7c239821686bf167457941b9840a0546030844503e6054466380750b7a159435a83b9003606e417f85bb06be0d8c1d284590b72316c123827106ad11160ab81510b7e331a16fc5bf02ad072e16f81ca80131b4400443fb8da20fea12cc2590395013602681ca8447088c0e540e78da2039a183c30703950fce36883f285530aa40e543c98792072a0f1c1e30395040608081ca816b02d40e541a98352072a221c6d10f29110658581ca83bf1b440ef40718da201c21e1c6d1078510f627a81ca814f029c0e54015802a072a102c205039508be11781ca83d707ac0e540ef81de072a066c0cd039507860f081ca847b08f40e5443b8ca6072a21bc623039510d636885fc818303040e5443390da072a0eec1dd039510c6368861a885f303c0e5442b88ae072a0c6c18d03950aee15d81ca884f11c40e5442390f6072a20fc4d50395004e00981ca824b04940e543b58da20ed220ec877039503ee07d81ca883329640e543a78da2))) (q (q (ReplayFast.packedGroup 6 0x99c15482610832107416881cb07ce0b6c019409b83e62bfc3ac8332805300a40ce8054805301842e1820500aa04ac0198029013602ec06787af028a0312067c5c3014a0be41bf80cf031e0d32067c0bb01360154102802900c2031608380d48177026c1028055005200cc03085c300ce029484e8fdf020e0db405d409b840a0154019812b014a17cc3b7805f068a0cbc04d84850ef21a24206409b840a0154019812b068a17cc203809a817b16942dc8b4c80fb08c41d1822c80f73ebc12d81ba80531714095819d0b860be40678f9f0fba034403e807b00f200a4062818c817706e41b98d54814b16fc02a80bb0b1e029417c8107084646b40f2823b017a25bc18b80d7869214fa05ec0bd0176041c0f282f90b1e108c1b6823b1382269a05dc055108a041c2e580a505f2079406b80bb01b2139c1dd40d984763ff206bc06f0132108c1b240bb82ae02ec38380d68177018405e80bb0b96172405e81451a8a284a06bc325000902ee2f280ba81ab0dcc0a881b6817b029417c85c911aa3d7c05e843d01aa0e04539805481ab02942e49154817b0c5c05e83df00a902f605285c91ebe15f42e5850f017a034e39a81ba817b029417c85c90afa3d7c46a830105c61cd40e740bb8bba0acc69181c31ca9029e1b6817c814b1c1416f406f8cf203b4037409b86ca0e62046c009074101be82183f680971c1c0024035825a06fa005c9690681000e2fb872700ce17640e38083046e47f41a9800300160edc131400b80ce1d6c2db8bcc8007071c11b91fd004a053c0bd8003006a06ac26282ad1a36002c6888ebb047207b406a9020800700940a7804b02f600d411b81ab0472346c0058ebb01ae03540014039871a0ecc171803304d603bc7bb80a50cfa00e421b813d20ce01ec15d842f07ea0bba01cc261084e0b7415d8fac806700cc083826b007201840378027010605441b980690ede021c02280f72236059c046809b0176002409585c505c6029c7c880d301c2070c05e80d90a722a9405f8b5a81c3337c0cd81b31a0a0dac69f40d99b82399c0d9836b1e29034e6b4819b036637ac1b58e24817b39946de836b03663c4205dc09b00d2041c01c869100660fac00d8418816b129402e409b8072041c019815106e601bc034804502ce009c030826b00ce095c1c9809313d2019c024406f807201a408381e500be1dbc041869100de006c1fb85910181023600d80d880df020c135801b05c60fdc05380c101d60614037870f048e16d4056406f8d4600cc2df8183104a023400d825703761014215860f03ee01ba046c58f0b7e00cc00d83c880d3041c019837302a200e4030826b004e020c0348095011a026c012838d1aaa06d40d98c93183a02442258f890b7e163c03c83eb003602d204dcf770fe23e2408580790135025603081b71eee2152046c08d00c23e240858079012a026e1e59114812b00941c681ad06e9023603087f119ce3ddc0128c1d071a06941ba4069a3523f7c673405da00220942eb403982aa0e94083803306e605444c6800905f204ac2e285c300ce16fc171809b00c2262c1e289910626267c4d789a513460c3438c873f017e14744188c23100100ce01983a50072034c01981d4809b037c1434039806600e41d2403d87ee164201cc05d00360134019810700721eec3b7805f008a059c0b0806906c60234089803d0159023602683db01a601840198287011a00e400d8107008a058402e80872232059c02f876f0f7633a466f803d035e16dc39781b080d300e4083804502c20174043806100660134069828707b6023488c85bb02ce017c3b787bb003600f405680e119d216dc1d4403d8be6092438783552276108c2c882eb071a00f411e4039809a0f6c069806100660a1c046805d00360f1404a80690b7610cc1c3825d06f203a410380390b06059409b838d0157018405581a7035a1092055cd0f017501a604a804d07b6034c0308033050e023402e801b078a041c123806922ea0bc42f19161007a16ec05e406980c216ec07e80e9026e46a4103816b1a5a01a405540fd80c20bc48d48d3b0201025602683db01a601840198287011a017400d81070bee0254114825d01fa04dc8d4859113c6040600c816281fb0b8c135838d1f06178c20f40d384d6034c00d83f481a7006c06940f9972e16942d1825e81a700cc1358103074a02a60b8814080bb00cc03a404d81f20abc069826b073600cc0308107003601d402682870152023402e826301fa16dc05640fd84c6006c03a81d50b72091c219825d0079038663180ac80bb05d41ec808301c201740e981ab034e314467191750bee0f4c2f140f9806603f412b80f8809b00cc03a801b04d60e6c083804d07ea17a207ec033156600cc12b40d380660e92052c26b07e20cec054403380c2041c135800905f2078c05283dd033a0b8c0f285131f060474085810d11a623048da80d30066225c0bf853281d70b8c22040df8966023206cc2e3086e03bc20c40d3814e12347a840b186ee06b40d98d8880c709ac02ac107000900f6382801b007217dc267858f1ff6104c3518fe70122081401e80b100be110201ec0390bee133c0d4835705d616f4102858f067616ec0318ffb0122103c35180f103a605d403085bf020e00140c1909300620f147bc83b104d20d541738213050e02340e687b50f72) (ReplayFast.packedGroup 6 0x1342de8011879e02a2001c01b00aa000c012800100220d94000877b0726456c203810b068a11d2008c003020e00ea001c00106ca000c2de8055033a0004030877b0132004402b804d020e0db417240118b7a01543bd80990006060c012819d00c217dc8ed804d006202aa001c0250a9e0a3c2fb4001802a0004035807700aa000c84980830be2165438380450222005c1aa87050e7a0354023862509cd0006035807700aa09ac001877b212601cc3828025010601a408381f100020cc42c78fe512de16f40798cc5016600441d7801305160464155407780ee1c14083807f070a0efa03fc385020e001413580030662079456e8b6f022636342db834a80ef01d4039c003043e0152035c003224200143838014809f013488c8d088007000c00ac03300a9000e0258003002a013c03585d506e20caa035c0090649013e90683dd0ba1000e0018707000a04440d0870506a60e340278f5d01a1013e00185f10e0e04440d080050e7a1c0c1aa8705033a1dbc02f81d5040a19643128fdd0699000e02583b3002a013c1b780030bee40ec39c404f809606741c68705035e081400ec1c10b3e0f0c7ae8132802b020c383800500ca1c1c002826b0e0a049444b83f50e060b8c111840900d600748d68f83030a01dc0398015015e0c0c1d6804f0e7901de0f2827b05e101ce0f282950bc610ec5098b6f04f60852035c005071a019e7ae811680cb00241b8401d820e00740024015852a02bc0dd8015056e04ea031c00900a900c603083c512de46f4006c09f0019007e00f8312805702ec1ed841c803f007c07280310056081201bc205006500c64d78759003f00ac4d980a50052007a015c217011a04c2013c025004e00ac04682048057009400d80290749009e067818a804b000c04481070be6000c01280c700c500962f9802512de05e42f14025803610a403081d90be600a4114825d049a009c12382870b7200940398c951a32028c06f821d066d00960da81ad188e037c10e810706d9000e03081d90bde17cc001802b0852009401b801b036a06b41148027046631c40e48c468057019c4b785e301220a0c25080c104b900962f981d90106000c033806102ea10a401b81ad040a1d3401283530141009638287a0800701840ec85ef0be600ac21491fd004a00d439780310006006c12e824e8007018400182048063178c27786391a5219fc019879d0e0a0b02015c067010607642f785f300ca178c04984ef0c720a6c04880c309360974278867f0bae006c1c1818300561cf414f83f9006203640fb806b0c4a05cc155826f1fbd00ae03086490e6e1a3c36a802a80cb019c030808303b217bc2f98129046e0194333810d21f619247ef811d00fe05243f883390e5e020406e807701f60d0c5df40dd81ba27c415a864a8103020c0ec80610be608dc87d807f01023f7c324866700ca019c2f7801b00ee1cf408389f1000a08ec38182b504d6196430b83b480ef018c030808303b217bc03b8899046e19247ef873d06a20c2408a822707e501de033896f03ba024406182830181018e2f78063011225bc03b81dd05960fea031c08912de18e403185e30946020c2f780910506082400980c301830e9c16281ad062901a6058806903e206ea058c5f7029a251a034c5f701621b544bb40279a5200cc0104001804e005c002803b001207541c6806100d213c4060808f089602444e28189000207c400d40c1800a00ec00481d500d213c4013838d1b061b641674069802e0db40138005007600240ea838d078a018429f82f11b0646a47c0810b023a44546aa81df0ef638640a8870303f9009e00b803b000a0e342188026802f001401d8009071a121401980170182038c03480f881c70014019838d078a0a8c071807f04a609547c482f1010e1cf2060c0610bc6133c22591611eee02444e280f3031207c40004017800a00cc01d800903aa0e441c68779090a13f435184f10e2213642018609089627140c48705002e076c4bd401780c2047c0eb8001010e005c39e4069800a00cc01d8083078a030414c80c700d20bc2063c00507220e3415f40c1800a0e441c6878d0522094400280330076020c1e2877900d20bc47c091751f1207142fb80e70e7901a6002800902ea074c2ca80c500a31d6c050403b800a0e441c6802903aa040c01d836d00660b8c1e88326807700141c8810305fa09343bc803b00a22214043830f040214cc1a64051800a0e440818083049a00ec060853f078a0bc48ba85f6807700141c680ad004e01a413f822100a1009e0c0802712de03f41408258804f06040138705007502b60568107000a41bc8498344815b041c30c816f03ca03dc063805f23623de400281010e7a1c1409580ad0012092c062804307420e9c041831502263d346e68d6b1b4e37242db853906520cfc6db40ad800a004c171830b015a0c9a095c3d7040904060f2800501ee031c7bc8fb10066006c02b885d068a00a418883a501ff054444e40fd88ea3e240d140ef847625ba075cb570b72098a074c1670c3103862de90670b21035605685bf01a9036612a891a81ab0f0c1d385b5074103463b780d1015a17c42f985bf0b7a03fc1e18071074e138406a8de10a523d0206ac5250a46376a068c7770b2102b610285bf048e02b42da83a4819f16ec09840c588863ebc1ff40bb85c6)) (q (ReplayFast.packedGroup 6 0x1c1403080050006003411d8409007200d400585dd00a50036030896f0a5e3ddc0064011801e041c0028007000617542e880cd030a0cac05b80ee801f001c0838075047e0012003c007000a15bc0b580250bed001e0018205000d002605d83ea800f0154019810700020dcc0a8823b06da2ba2002c0130006001c0048015000a00440098003000e1e7c0148018800f005c00980050f3e000c0088029001e000404185f300c2446c20c83ed078e09dc0bb804f1bde16f40818006802f000c1028010800b000c0088029001e0004002801b002e19d200dc0030022004c0028083003600a40048001223600ac1f5810e803700440018013003600dc002401b80261e7c017802d0006004401482e3001e016404281d48033002422f40178006004c004801585fe00fc20c401386ca041c002800f072e004c00a8009032d0056001800101e20ec4200401380120db4630400f8012000c33f8013002e00540078192802b005c1b240138d0219fc00180150025005e00186810cfe005621180548027041c33f867b000600141388345061e0792007ca9f035100260078bc90011003e00480030002004401480610212020c0098015011e071c00b83b107d609c400c8a7f001d006601482bd0169005e000810900c200240088015011e071c001802907cd0056001820500c200a4000803307ce3ddc0e340138106000c01482290e7607aa008c09d0e0a019c44b4009800600241ac8011000600a421981d48023000c082809d014a09f2004c009027e045a004c003040a004404180030002042403080090be617c41fb8591000e010400b80010212004c3978014802f31ec0cf8df6802b37ac0cf8c728027000c000807a801300440418001021201840018009000e004c2fb892b041a08a400a809501b60f342c840158106001c0008015025e1cbc58385b905b1004e0018012802b000c0418b850e5e24ac009c5ef00790046041800300520004084806101d2002404d812f028d003e05e82450b460cd2004c191032a06ac6374007800201f40978b4b0b4616e417a40038006020c008801b03d2002400780150bee001c00940158006004400d81e90012003c04187c5005a2f244c3876f00c6006425880d10699003e16b80b0801307a40018009001e3d7406a400f83d2018c1d3859f02650026001800f0b7e00240c5400f80aa000c04180010022003c00a80f303020a6414a828922c2017425282c9212500560078003010600047ef8061002a25bc0368fa109a613640cc8364802b003c0f483a7000605d404180110002074c3b7843100a2005414b80ed002e006425880d505f5006620d841702b218140ea4017805a1de409180d4802b02b408383aa801f07a41d38003010600047ef81750036004400a838d00d2074c028810700860eac0898dad0db2003a00ac1e9074e000c04180011fbe05d40308011002a3ddc048801703a603c402b80511ef230043ce839300863dc4089800f0db236bc6b381c90fc5005e34786d9087d005600d80110cca1cd4008800303d20e9c04180011fbe05d42fb81d300a204840b681070086044c00786d91b5e359c3c8833d0781003e0008d6f0b6e003a008c0030be6000c0128107000a002400880150b0a00fc54f4011820e001400480030036004407a8c01002e2a7c02d82a1057d005e01280158cfa132c2c881d48023000c0008011004a068c0308109020e0014004801b010608ec13c826b02d21cf442a836f08d20fac157801718fe090c00a829d05a2006408d819102c60bb40f781c30fd216e45888c7c802f0bdc2b38f67098211ec09a4015a026207c1e180eb0b22168c1084013803a0e9a008c5ef0007018c1b840018006004c383800500ca000400b800303ca005400880130e0e0014192896f0c7214fc23a836d0e0a1c0c1b085d50a6a034c2f3802316de372c2928cfe8047000400b800303ca0054008896f0a7e122c31c808f08ea0d74009870706da1c9c0a985e708a637340d38eb0802f0054008800302b500560008364802300041b280110027000c04e40118852149c00887050006225a008c00303ca00040308fa500f2012c8808fe5020e032405340038006004400980150e0e221200ac0110002004c02b800300aa067403080150b761c142de80d50b2a009404582050806041c1b280c51e460db41da8203017e01c200ac00106ca004424280010026015c02f800300aa06743bd8707068a021c08881a106da052c1aa822b002a005c1c440159e9a1c14102831505d1004e0088001002a004c04b808f20ce16f40c4810b06ca25ba00ac05500020d943bd4013802200540128003002202c4001801100aa0004030801300da06041b28068802b004400991f90bed004e0138011800600040308083002217cc00a8707220208ec1b6832d0026065a00bc31b0eb6356a00ac00100c20c741cf81a3032e023c009c15f02f9004600880030bee15ec0008fa50025004600180010e0e08ec002804506da01e40b38c610732008c05c4003800600442f98107000208ec00280450ef60e6400d8079060d004600180010022004e1b281968023000c041800100c2057c008831d073e068c047817c8023000c0ce91010026006c008806f01c1004e009819d0006000453f8011803600440ea4013800644040ce80610106057c00c81630036) (q (ReplayFast.packedGroup 3 0x400380a50052032a000c001020e0012000c00b0002000c0f280290011001602a800500160db402b81e5110a049c1c680030002081407f400b83ca01540068033020e002c002823b06da02b2006c0030409002e083800303ca002c2038055072600dc11d400b8be60792003c055000600040058009000e01d4002800b071a041c1c882bf0006002c00083b1000a0f14003800304fa035c178400b800e041c03a80050002003c008800b203201e4006896f21260082006c00700c2041c03a8001000a003c008800b206641dc39e810d023a15343828003071e08ec20a803901760fc45098b5f00922b743758b6e8017) (ReplayFast.packedGroup 0 0x1f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32694 : (runProg 6 (evenMask 217) (s32694,get4 s32694 0) p32694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h111 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32694 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,(R (R (R Z4924 u32 32) u79 79) u96 96),Z885,Z885⟩,⟨Z1724,Z5773,Z1724,Z1724⟩,⟨(R Z2581 u58 58),Z7192,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u68 Z172 68),Z3808,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1098,Z5084,Z1098,Z1098⟩,⟨(R u117 Z1911 117),Z6768,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z7398,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4430 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R (R Z5441 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2068,Z6917,Z2068,Z2068⟩,⟨(R u122 (R u121 Z2973 121) 122),Z7645,(R u122 (R u121 Z2973 121) 122),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨Z621,(R (R Z4746 u78 78) u79 79),Z621,Z621⟩,⟨Z1469,(R (R Z5619 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2291,Z7063,Z2291,Z2291⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,(R Z4975 u79 79),Z952,Z952⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨Z2639,Z7233,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3880,Z228,Z228⟩,⟨Z1122,(R (R Z5235 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1963,Z6791,Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z7435,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4460 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,(R (R Z5513 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u46 Z2141 46),Z6940,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3013 57),Z7721,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 Z662 46),(R (R (R Z4828 u32 32) u78 78) u96 96),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1506,(R (R Z5636 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u46 Z2356 46),Z7087,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4994 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,Z6581,Z1817,Z1817⟩,⟨Z2691,Z7281,Z2691,Z2691⟩⟩,⟨⟨Z302,(R (R (R Z4070 u32 32) u79 79) u96 96),Z302,Z302⟩,⟨Z1155,Z5281,Z1155,Z1155⟩,⟨(R u111 Z2005 111),Z6842,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2836 117),Z7463,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4558,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1358,Z5565,Z1358,Z1358⟩,⟨(R Z2212 u47 47),Z6983,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7803,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z713,(R Z4847 u78 78),Z713,Z713⟩,⟨(R Z1551 u78 78),(R (R Z5652 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2432 111),Z7123,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R Z5021 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z6738,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z7343,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4282,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,(R (R Z5348 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2033,Z6891,Z2033,Z2033⟩,⟨Z2897,Z7526,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z577 68),Z4682,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1415 u32 32),(R (R Z5602 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2268,Z7037,Z2268,Z2268⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4879 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1597,Z5707,Z1597,Z1597⟩,⟨(R u64 (R u46 Z2468 46) 64),Z7158,(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R (R (R Z4939 u32 32) u79 79) u96 96),Z908,Z908⟩,⟨Z1735,Z5788,Z1735,Z1735⟩,⟨Z2598,Z7196,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1105,(R (R Z5119 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1919,Z6774,Z1919,Z1919⟩,⟨(R u53 Z2758 53),Z7402,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4438 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z5452,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2073,Z6923,Z2073,Z2073⟩,⟨(R u122 (R u121 Z2977 121) 122),Z7658,(R u122 (R u121 Z2977 121) 122),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1473,(R (R Z5624 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2295,Z7070,Z2295,Z2295⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,(R (R (R Z4981 u32 32) u79 79) u96 96),Z964,Z964⟩,⟨Z1787,Z6133,Z1787,Z1787⟩,⟨Z2658,Z7242,Z2658,Z2658⟩⟩,⟨⟨Z251,Z3884,Z251,Z251⟩,⟨Z1126,(R (R Z5240 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z1972 u110 110),Z6800,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2808 53),Z7439,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4464 u32 32) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1326,(R (R Z5518 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u46 Z2154 46),Z6947,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u64 Z3059 64),Z7736,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z666,(R (R (R Z4832 u32 32) u78 78) u96 96),Z666,Z666⟩,⟨Z1510,(R (R Z5640 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u46 Z2360 46),Z7098,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z5000 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z6717,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2698,Z7296,Z2698,Z2698⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4138 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1163,Z5308,Z1163,Z1163⟩,⟨Z2010,Z6854,Z2010,Z2010⟩,⟨(R u117 Z2846 117),Z7477,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z546,Z4586,Z546,Z546⟩,⟨Z1372,(R (R Z5588 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u111 Z2222 111),Z6995,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u64 (R u46 Z3172 46) 64)⟩,⟨⟨Z722,(R Z4859 u78 78),Z722,Z722⟩,⟨Z1565,Z5661,Z1565,Z1565⟩,⟨(R u111 Z2439 111),Z7130,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z5031 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),Z6742,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),Z7351,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4320 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1186,Z5375,Z1186,Z1186⟩,⟨Z2052,Z6896,Z2052,Z2052⟩,⟨(R Z2906 u128 128),Z7568,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4726,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1423,(R (R Z5607 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2274,Z7042,Z2274,Z2274⟩,(R u64 Z3278 64)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4885 u78 78),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5728,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2472,Z7176,Z2472,Z2472⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,(R Z4949 u79 79),Z916,Z916⟩,⟨Z1744,Z5812,Z1744,Z1744⟩,⟨(R u122 Z2604 122),Z7205,(R u122 Z2604 122),(R u122 Z2604 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3840,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,(R (R Z5124 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u46 Z1935 46),Z6781,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2763 53),Z7414,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,(R (R Z4444 u32 32) u96 96),Z440,Z440⟩,⟨(R u57 Z1248 57),Z5476,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2079,Z6932,Z2079,Z2079⟩,⟨(R u122 (R u121 Z2981 121) 122),Z7690,(R u122 (R u121 Z2981 121) 122),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨Z654,(R (R (R Z4800 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1487,(R (R Z5628 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7074,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z4985 u32 32) u79 79) u96 96),Z969,Z969⟩,⟨Z1791,Z6213,Z1791,Z1791⟩,⟨(R (R Z2665 u113 113) u123 123),Z7252,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3973 u78 78) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1134,(R (R Z5245 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z1976 u110 110),Z6824,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2818 53),Z7448,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z514,Z4474,Z514,Z514⟩,⟨(R u122 Z1330 122),Z5538,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u122 Z2182 122),Z6962,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3072,Z7749,Z3072,Z3072⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1520,(R (R Z5644 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u46 Z2364 46),Z7112,(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5009 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z6722,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2709,Z7300,Z2709,Z2709⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4204 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1169,(R (R Z5327 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u111 Z2014 111),Z6869,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2859,Z7501,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z555 4),Z4608,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z5594 u32 32) u96 96),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2242,Z7003,Z2242,Z2242⟩,Z3211⟩,⟨⟨(R Z731 u47 47),(R Z4864 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1569,Z5680,Z1569,Z1569⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7137,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z5042 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z6749,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),Z7357,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4368,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1207 u32 32),(R (R Z5432 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,Z6906,Z2058,Z2058⟩,⟨(R Z2910 u128 128),Z7586,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4737 u78 78) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),(R (R Z5611 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2279,Z7048,Z2279,Z2279⟩,Z3337⟩,⟨⟨(R u65 Z840 65),(R Z4891 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5756,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2487 111),Z7180,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R Z4958 u79 79),Z938,Z938⟩,⟨Z1761,Z5833,Z1761,Z1761⟩,⟨Z2622,Z7227,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z213 65),Z3864,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,(R (R Z5195 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1951,Z6785,Z1951,Z1951⟩,⟨(R u117 Z2783 117),Z7428,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z464,(R (R Z4452 u32 32) u96 96),Z464,Z464⟩,⟨Z1291,Z5506,Z1291,Z1291⟩,⟨(R u57 Z2086 57),Z6936,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3003 57),Z7699,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z658,(R Z4822 u78 78),Z658,Z658⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5632 u32 32) u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u46 Z2352 46),Z7080,(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3688,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z6455,Z1813,Z1813⟩,⟨Z2669,Z7260,Z2669,Z2669⟩⟩,⟨⟨(R Z280 u78 78),(R Z4014 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1150,Z5264,Z1150,Z1150⟩,⟨(R Z2001 u47 47),Z6831,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),Z7455,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z523,Z4498,Z523,Z523⟩,⟨Z1341,Z5555,Z1341,Z1341⟩,⟨Z2198,Z6976,Z2198,Z2198⟩,⟨(R u122 Z3094 122),Z7771,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z707,(R Z4841 u78 78),Z707,Z707⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5648 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2368 46),Z7119,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3467⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R Z5014 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z6732,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,Z7333,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4262 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1175,(R (R Z5343 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u111 Z2023 111),Z6886,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u64 Z2879 64),Z7516,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4636,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z5598 u32 32) u96 96),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2254,Z7011,Z2254,Z2254⟩,(R u64 Z3265 64)⟩,⟨⟨Z780,(R Z4872 u78 78),Z780,Z780⟩,⟨Z1573,Z5691,Z1573,Z1573⟩,⟨Z2454,Z7143,Z2454,Z2454⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R Z5052 u79 79),Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z6758,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z7368,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4422 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1212,(R (R Z5436 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2064,Z6910,Z2064,Z2064⟩,⟨(R u57 Z2926 57),Z7638,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z603,(R (R Z4741 u78 78) u79 79),Z603,Z603⟩,⟨(R Z1445 u96 96),(R (R Z5615 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2285,Z7058,Z2285,Z2285⟩,Z3352⟩,⟨⟨Z864,(R Z4899 u78 78),Z864,Z864⟩,⟨(R (R Z1706 u105 105) u113 113),Z5763,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7186,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z887,(R Z4927 u79 79),Z887,Z887⟩,⟨Z1726,Z5774,Z1726,Z1726⟩,⟨(R Z2582 u58 58),Z7193,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u68 Z173 68),Z3809,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1101,(R (R Z5102 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1913 117),Z6769,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7399,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4432 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),(R (R Z5442 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2070,Z6920,Z2070,Z2070⟩,⟨(R u122 (R u121 Z2974 121) 122),Z7646,(R u122 (R u121 Z2974 121) 122),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨Z644,(R (R Z4748 u78 78) u79 79),Z644,Z644⟩,⟨Z1470,(R (R Z5621 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2292,Z7066,Z2292,Z2292⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,(R Z4978 u79 79),Z954,Z954⟩,⟨Z1770,Z6057,Z1770,Z1770⟩,⟨Z2645,Z7236,Z2645,Z2645⟩⟩,⟨⟨Z248,Z3881,Z248,Z248⟩,⟨Z1123,(R (R Z5237 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1966,Z6796,Z1966,Z1966⟩,⟨(R u117 Z2789 117),Z7436,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4461 u32 32) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1310 u58 58),(R (R Z5514 u32 32) u96 96),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u46 Z2147 46),Z6941,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3014 57),Z7733,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z663,(R (R (R Z4829 u32 32) u78 78) u96 96),Z663,Z663⟩,⟨Z1507,(R (R Z5637 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u46 Z2357 46),Z7089,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3718,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4995 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z6713,Z1818,Z1818⟩,⟨Z2693,Z7293,Z2693,Z2693⟩⟩,⟨⟨Z303,(R (R (R Z4072 u32 32) u79 79) u96 96),Z303,Z303⟩,⟨Z1157,Z5288,Z1157,Z1157⟩,⟨Z2007,Z6843,Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z7466,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z543,Z4562,Z543,Z543⟩,⟨Z1363,Z5568,Z1363,Z1363⟩,⟨(R Z2214 u47 47),Z6986,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7810,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z716,(R Z4849 u78 78),Z716,Z716⟩,⟨(R (R Z1552 u78 78) u96 96),Z5655,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2433 111),Z7126,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R Z5025 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z6739,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),Z7344,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4302,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R (R Z5349 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2038,Z6892,Z2038,Z2038⟩,⟨Z2898,Z7537,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z580 68),Z4700,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1418,(R (R Z5604 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2269,Z7038,Z2269,Z2269⟩,(R u64 Z3272 64)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4880 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5709,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u46 Z2469 46),Z7161,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,(R Z4942 u79 79),Z911,Z911⟩,⟨Z1736,Z5792,Z1736,Z1736⟩,⟨(R u122 Z2600 122),Z7197,(R u122 Z2600 122),(R u122 Z2600 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3835,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1108,(R (R Z5120 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1924,Z6777,Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z7404,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4440 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),Z5466,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2076,Z6924,Z2076,Z2076⟩,⟨(R u122 (R u121 Z2978 121) 122),Z7676,(R u122 (R u121 Z2978 121) 122),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1475,(R (R Z5625 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u46 Z2300 46),Z7071,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R (R (R Z4982 u32 32) u79 79) u96 96),Z966,Z966⟩,⟨Z1788,Z6185,Z1788,Z1788⟩,⟨(R (R Z2660 u113 113) u123 123),Z7243,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨Z254,Z3885,Z254,Z254⟩,⟨Z1127,(R (R Z5241 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1973,Z6818,Z1973,Z1973⟩,⟨(R u53 Z2809 53),Z7444,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,(R (R Z4466 u32 32) u96 96),Z493,Z493⟩,⟨(R u122 Z1327 122),(R (R Z5519 u32 32) u96 96),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨(R u122 Z2176 122),Z6949,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u64 Z3069 64),Z7739,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1517,(R (R Z5641 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u46 Z2361 46),Z7107,(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3724,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5002 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z6719,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,Z7297,Z2699,Z2699⟩⟩,⟨⟨(R Z329 u79 79),Z4150,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1164,Z5309,Z1164,Z1164⟩,⟨(R u111 Z2011 111),Z6858,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2847 117),Z7481,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4588,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1373,(R (R Z5589 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2224,Z6996,Z2224,Z2224⟩,(R u64 Z3173 64)⟩,⟨⟨(R Z728 u47 47),(R Z4860 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1566,Z5664,Z1566,Z1566⟩,⟨(R u111 Z2441 111),Z7131,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z5032 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z6743,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z7353,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4324,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1192,Z5384,Z1192,Z1192⟩,⟨Z2053,Z6901,Z2053,Z2053⟩,⟨(R Z2907 u128 128),Z7576,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4728,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1424,(R (R Z5608 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2275,Z7043,Z2275,Z2275⟩,(R u64 Z3281 64)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4887 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5730,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u64 Z2473 64),Z7177,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z4952 u79 79),Z917,Z917⟩,⟨Z1749,Z5816,Z1749,Z1749⟩,⟨(R u122 Z2606 122),Z7216,(R u122 Z2606 122),(R u122 Z2606 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3841,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,(R (R Z5125 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1937,Z6782,Z1937,Z1937⟩,⟨(R u117 Z2780 117),Z7423,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z459,(R (R Z4446 u32 32) u96 96),Z459,Z459⟩,⟨(R u57 Z1250 57),Z5479,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2080,Z6933,Z2080,Z2080⟩,⟨(R u122 (R u121 Z2982 121) 122),Z7691,(R u122 (R u121 Z2982 121) 122),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨Z655,(R (R (R Z4813 u32 32) u78 78) u96 96),Z655,Z655⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5629 u32 32) u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u46 Z2349 46),Z7075,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨Z970,(R (R (R Z4986 u32 32) u79 79) u96 96),Z970,Z970⟩,⟨Z1802,Z6273,Z1802,Z1802⟩,⟨Z2666,Z7255,Z2666,Z2666⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1135,(R (R Z5246 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1977,Z6827,Z1977,Z1977⟩,⟨(R u53 Z2819 53),Z7451,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z515,Z4476,Z515,Z515⟩,⟨Z1331,Z5542,Z1331,Z1331⟩,⟨(R (R Z2184 u105 105) u110 110),Z6971,(R (R Z2184 u105 105) u110 110),(R (R Z2184 u105 105) u110 110)⟩,⟨(R Z3076 u58 58),Z7754,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u46 Z671 46),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1531,(R (R Z5645 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u46 Z2365 46),Z7113,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3463⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5010 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),Z6725,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2710,Z7301,Z2710,Z2710⟩⟩,⟨⟨Z334,Z4214,Z334,Z334⟩,⟨Z1172,(R (R Z5340 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u111 Z2018 111),Z6872,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u64 Z2876 64),Z7502,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4612,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R Z5595 u32 32) u96 96),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2243,Z7004,Z2243,Z2243⟩,(R Z3237 u47 47)⟩,⟨⟨Z758,(R Z4865 u78 78),Z758,Z758⟩,⟨Z1570,Z5683,Z1570,Z1570⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7138,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R Z5044 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z6753,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z7360,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4370 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1208 u32 32),(R (R Z5433 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2059,Z6907,Z2059,Z2059⟩,⟨(R Z2911 u128 128),Z7599,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z595,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z595,Z595⟩,⟨(R Z1442 u96 96),(R (R Z5612 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2280,Z7053,Z2280,Z2280⟩,Z3339⟩,⟨⟨(R u65 Z843 65),(R Z4894 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5757,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2489 111),Z7181,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R (R Z4966 u32 32) u79 79) u96 96),Z940,Z940⟩,⟨Z1762,Z5834,Z1762,Z1762⟩,⟨Z2623,Z7228,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,(R (R Z5209 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1954,Z6786,Z1954,Z1954⟩,⟨(R u117 Z2785 117),Z7429,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z466,(R (R Z4454 u32 32) u96 96),Z466,Z466⟩,⟨Z1299,Z5508,Z1299,Z1299⟩,⟨(R u57 Z2089 57),Z6937,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3010 57),Z7703,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4824 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5633 u32 32) u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u46 Z2353 46),Z7083,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z6497,Z1814,Z1814⟩,⟨Z2671,Z7263,Z2671,Z2671⟩⟩,⟨⟨Z289,(R Z4018 u78 78),Z289,Z289⟩,⟨Z1151,Z5268,Z1151,Z1151⟩,⟨(R Z2002 u47 47),Z6832,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2833 117),Z7456,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z529,Z4504,Z529,Z529⟩,⟨Z1346,Z5559,Z1346,Z1346⟩,⟨Z2204,Z6977,Z2204,Z2204⟩,⟨Z3098,Z7782,Z3098,Z3098⟩⟩,⟨⟨Z708,(R Z4842 u78 78),Z708,Z708⟩,⟨(R Z1548 u96 96),(R (R Z5649 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2428 111),Z7120,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z5016 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z6733,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,Z7334,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4264 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R (R Z5344 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2026,Z6888,Z2026,Z2026⟩,⟨Z2891,Z7520,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z564 4),Z4638,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R (R Z5599 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2264,Z7017,Z2264,Z2264⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z781 u32 32),(R Z4873 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1590,Z5698,Z1590,Z1590⟩,⟨(R u46 Z2465 46),Z7146,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,(R Z5053 u79 79),Z1087,Z1087⟩,⟨(R u117 Z1905 117),Z6759,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),Z7371,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4424 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1218,(R (R Z5438 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2065,Z6911,Z2065,Z2065⟩,⟨(R u57 Z2927 57),Z7641,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z609,(R (R Z4742 u78 78) u79 79),Z609,Z609⟩,⟨(R Z1446 u96 96),(R (R Z5616 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2287,Z7059,Z2287,Z2287⟩,Z3353⟩,⟨⟨Z873,(R Z4901 u78 78),Z873,Z873⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7189,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3583,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z888,(R Z4929 u79 79),Z888,Z888⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨(R Z2585 u58 58),Z7194,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,(R (R Z5115 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z6771,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),Z7400,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4434 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,Z5446,Z1231,Z1231⟩,⟨Z2071,Z6921,Z2071,Z2071⟩,⟨(R u122 (R u121 Z2975 121) 122),Z7647,(R u122 (R u121 Z2975 121) 122),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨Z645,(R (R Z4749 u78 78) u79 79),Z645,Z645⟩,⟨Z1471,(R (R Z5622 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2293,Z7068,Z2293,Z2293⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R (R Z4979 u32 32) u79 79) u96 96),Z958,Z958⟩,⟨Z1776,Z6125,Z1776,Z1776⟩,⟨Z2646,Z7238,Z2646,Z2646⟩⟩,⟨⟨Z249,Z3882,Z249,Z249⟩,⟨Z1124,(R (R Z5238 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1969,Z6797,Z1969,Z1969⟩,⟨Z2805,Z7437,Z2805,Z2805⟩⟩,⟨⟨Z490,(R (R Z4462 u32 32) u96 96),Z490,Z490⟩,⟨(R Z1311 u58 58),(R (R Z5516 u32 32) u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u46 Z2149 46),Z6944,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3015 57),Z7734,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z664,(R (R (R Z4830 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨Z1508,(R (R Z5638 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u46 Z2358 46),Z7093,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z4998 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z6715,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z7294,Z2694,Z2694⟩⟩,⟨⟨Z304,(R Z4092 u79 79),Z304,Z304⟩,⟨Z1158,Z5303,Z1158,Z1158⟩,⟨(R u111 Z2008 111),Z6846,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2844 117),Z7472,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4566,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1364,Z5583,Z1364,Z1364⟩,⟨(R Z2215 u47 47),Z6987,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z717,(R Z4852 u78 78),Z717,Z717⟩,⟨Z1553,Z5659,Z1553,Z1553⟩,⟨(R u111 Z2435 111),Z7128,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R Z5027 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z6740,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2723 53),Z7346,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4312,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,(R (R Z5350 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2044,Z6893,Z2044,Z2044⟩,⟨Z2901,Z7555,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z581 68),Z4716,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),(R (R Z5605 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2271,Z7040,Z2271,Z2271⟩,(R u64 Z3275 64)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4881 u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R Z1601 u96 96),Z5715,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 (R u46 Z2470 46) 64),Z7165,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,(R Z4944 u79 79),Z913,Z913⟩,⟨Z1738,Z5794,Z1738,Z1738⟩,⟨(R u122 Z2601 122),Z7200,(R u122 Z2601 122),(R u122 Z2601 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1110,(R (R Z5121 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u46 Z1929 46),Z6779,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2760 53),Z7405,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4442 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5468,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2077,Z6925,Z2077,Z2077⟩,⟨(R u122 (R u121 Z2979 121) 122),Z7680,(R u122 (R u121 Z2979 121) 122),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1476,(R (R Z5626 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2321 u47 47),Z7072,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,(R (R (R Z4983 u32 32) u79 79) u96 96),Z967,Z967⟩,⟨Z1789,Z6187,Z1789,Z1789⟩,⟨(R (R Z2661 u113 113) u123 123),Z7248,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1128,(R (R Z5243 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z1974 u110 110),Z6819,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2810 53),Z7446,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z506,(R (R Z4468 u32 32) u96 96),Z506,Z506⟩,⟨Z1328,(R (R Z5520 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2177,Z6952,Z2177,Z2177⟩,⟨(R u64 Z3070 64),Z7742,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u46 Z668 46),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1518,(R (R Z5642 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u46 Z2362 46),Z7108,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5005 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z6720,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,Z7298,Z2701,Z2701⟩⟩,⟨⟨Z330,Z4160,Z330,Z330⟩,⟨Z1165,(R (R Z5314 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u111 Z2012 111),Z6863,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2848 117),Z7491,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4590,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1375,(R (R Z5590 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u111 Z2233 111),Z7001,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 (R u46 Z3174 46) 64)⟩,⟨⟨(R Z729 u47 47),(R Z4861 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1567,Z5665,Z1567,Z1567⟩,⟨(R u111 Z2444 111),Z7132,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z5034 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z6746,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z7355,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4344,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),Z5413,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2055,Z6902,Z2055,Z2055⟩,⟨Z2908,Z7579,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4734 u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1429,(R (R Z5609 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2276,Z7044,Z2276,Z2276⟩,Z3317⟩,⟨⟨Z811,(R Z4889 u78 78),Z811,Z811⟩,⟨(R Z1605 u79 79),Z5748,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u64 Z2474 64),Z7178,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R (R Z4953 u32 32) u79 79) u96 96),Z926,Z926⟩,⟨Z1755,Z5821,Z1755,Z1755⟩,⟨(R Z2609 u113 113),Z7220,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u65 Z208 65),Z3854,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,(R (R Z5126 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u46 Z1939 46),Z6783,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2781 117),Z7424,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z461,(R (R Z4448 u32 32) u96 96),Z461,Z461⟩,⟨(R u57 Z1253 57),Z5494,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2081,Z6934,Z2081,Z2081⟩,⟨(R u57 Z3000 57),Z7692,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4816 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5630 u32 32) u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u46 Z2350 46),Z7076,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3684,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z6329,Z1803,Z1803⟩,⟨Z2667,Z7257,Z2667,Z2667⟩⟩,⟨⟨Z277,(R (R (R Z4000 u32 32) u78 78) u96 96),Z277,Z277⟩,⟨Z1137,Z5254,Z1137,Z1137⟩,⟨Z1984,Z6829,Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z7453,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z517,Z4480,Z517,Z517⟩,⟨(R u122 Z1334 122),Z5543,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2189,Z6972,Z2189,Z2189⟩,⟨(R u122 Z3092 122),Z7757,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4838 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1533,(R (R Z5646 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u46 Z2366 46),Z7116,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3464⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R Z5012 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),Z6726,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2713,Z7302,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z335 4),Z4242,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1173,(R (R Z5341 u32 32) u96 96),Z1173,Z1173⟩,⟨(R u111 Z2020 111),Z6884,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u64 Z2877 64),Z7510,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z5596 u32 32) u96 96),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2245,Z7007,Z2245,Z2245⟩,(R u111 Z3257 111)⟩,⟨⟨Z762,(R Z4866 u78 78),Z762,Z762⟩,⟨Z1571,Z5684,Z1571,Z1571⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7139,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3791,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R Z5047 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1887 53),Z6754,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2736 53),Z7363,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4372 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1209,(R (R Z5434 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2060,Z6908,Z2060,Z2060⟩,⟨(R u57 Z2920 57),Z7625,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,(R (R Z4739 u78 78) u79 79),Z599,Z599⟩,⟨(R Z1443 u96 96),(R (R Z5613 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2281,Z7056,Z2281,Z2281⟩,Z3341⟩,⟨⟨(R u65 Z849 65),(R Z4895 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z7182,Z2498,Z2498⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z4969 u79 79),Z941,Z941⟩,⟨Z1763,Z5835,Z1763,Z1763⟩,⟨Z2634,Z7229,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1120,(R (R Z5222 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1957,Z6787,Z1957,Z1957⟩,⟨(R u117 Z2786 117),Z7432,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z470,(R (R Z4456 u32 32) u96 96),Z470,Z470⟩,⟨Z1300,(R (R Z5509 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z6938,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),Z7706,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z660,(R (R (R Z4826 u32 32) u78 78) u96 96),Z660,Z660⟩,⟨Z1500,(R (R Z5634 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u46 Z2354 46),Z7085,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4991 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z6513,Z1815,Z1815⟩,⟨Z2677,Z7267,Z2677,Z2677⟩⟩,⟨⟨Z290,(R Z4038 u78 78),Z290,Z290⟩,⟨Z1153,Z5269,Z1153,Z1153⟩,⟨(R Z2003 u47 47),Z6833,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2834 117),Z7459,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z535,Z4512,Z535,Z535⟩,⟨Z1347,Z5562,Z1347,Z1347⟩,⟨Z2209,Z6980,Z2209,Z2209⟩,⟨(R (R Z3103 u123 123) u128 128),Z7797,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z710,(R Z4845 u78 78),Z710,Z710⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5650 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2429 111),Z7121,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1018,(R Z5018 u79 79),Z1018,Z1018⟩,⟨(R u68 Z1853 68),Z6736,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2717,Z7337,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z345 4),Z4266,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,(R (R Z5345 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2030,Z6889,Z2030,Z2030⟩,⟨Z2892,Z7522,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z566 4),Z4640,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R (R Z5600 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2266,Z7022,Z2266,Z2266⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z783 u32 32),(R Z4875 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1592,Z5704,Z1592,Z1592⟩,⟨(R u64 (R u46 Z2466 46) 64),Z7147,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3805,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R Z5056 u79 79),Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z6764,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),Z7386,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,(R (R Z4426 u32 32) u96 96),Z384,Z384⟩,⟨Z1221,(R (R Z5439 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2066,Z6912,Z2066,Z2066⟩,⟨(R u57 Z2928 57),Z7643,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z614,(R (R Z4743 u78 78) u79 79),Z614,Z614⟩,⟨Z1447,(R (R Z5617 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2289,Z7060,Z2289,Z2289⟩,Z3355⟩,⟨⟨Z879,(R Z4902 u78 78),Z879,Z879⟩,⟨Z1713,Z5770,Z1713,Z1713⟩,⟨Z2560,Z7190,Z2560,Z2560⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z890,(R Z4933 u79 79),Z890,Z890⟩,⟨Z1734,Z5785,Z1734,Z1734⟩,⟨(R u122 Z2597 122),Z7195,(R u122 Z2597 122),(R u122 Z2597 122)⟩⟩,⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z1104,(R (R Z5117 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1917 117),Z6773,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),Z7401,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4436 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1232 u96 96),Z5451,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2072,Z6922,Z2072,Z2072⟩,⟨(R u122 (R u121 Z2976 121) 122),Z7650,(R u122 (R u121 Z2976 121) 122),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4750 u78 78) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1472,(R (R Z5623 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2294,Z7069,Z2294,Z2294⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R (R Z4980 u32 32) u79 79) u96 96),Z961,Z961⟩,⟨Z1782,Z6127,Z1782,Z1782⟩,⟨Z2649,Z7239,Z2649,Z2649⟩⟩,⟨⟨Z250,Z3883,Z250,Z250⟩,⟨Z1125,(R (R Z5239 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z1971 u110 110),Z6798,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,Z7438,Z2806,Z2806⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4463 u32 32) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1313 u58 58),(R (R Z5517 u32 32) u96 96),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2151,Z6946,Z2151,Z2151⟩,⟨Z3052,Z7735,Z3052,Z3052⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1509,(R (R Z5639 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u46 Z2359 46),Z7097,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z4999 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),Z6716,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2697,Z7295,Z2697,Z2697⟩⟩,⟨⟨Z306,(R Z4112 u79 79),Z306,Z306⟩,⟨Z1160,Z5306,Z1160,Z1160⟩,⟨Z2009,Z6848,Z2009,Z2009⟩,⟨(R u117 Z2845 117),Z7474,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4578,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1367,(R (R Z5587 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u111 Z2220 111),Z6992,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3158⟩,⟨⟨Z719,(R Z4855 u78 78),Z719,Z719⟩,⟨Z1564,Z5660,Z1564,Z1564⟩,⟨(R u111 Z2438 111),Z7129,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3778,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1053 117),(R Z5029 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),Z6741,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),Z7348,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4318 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R (R Z5351 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2050,Z6894,Z2050,Z2050⟩,⟨Z2904,Z7567,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z583 68),Z4724,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1420 u32 32),(R (R Z5606 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2272,Z7041,Z2272,Z2272⟩,(R u64 Z3276 64)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4882 u78 78),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5723,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u64 Z2471 64),Z7173,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R Z4948 u79 79),Z914,Z914⟩,⟨Z1743,Z5805,Z1743,Z1743⟩,⟨Z2602,Z7202,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z202 65),Z3839,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R (R Z5123 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u46 Z1933 46),Z6780,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2761 53),Z7411,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4443 u32 32) u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u57 Z1242 57),Z5472,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6926,Z2078,Z2078⟩,⟨(R u122 (R u121 Z2980 121) 122),Z7688,(R u122 (R u121 Z2980 121) 122),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨Z653,(R Z4789 u78 78),Z653,Z653⟩,⟨Z1481,(R (R Z5627 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2336 111),Z7073,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z968,(R (R (R Z4984 u32 32) u79 79) u96 96),Z968,Z968⟩,⟨Z1790,Z6211,Z1790,Z1790⟩,⟨(R (R Z2663 u113 113) u123 123),Z7251,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨Z270,(R (R Z3923 u32 32) u96 96),Z270,Z270⟩,⟨Z1129,(R (R Z5244 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z1975 u110 110),Z6823,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),Z7447,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨(R u122 Z1329 122),Z5532,(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u122 Z2178 122),Z6957,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u64 Z3071 64),Z7743,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z669,(R (R (R Z4835 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1519,(R (R Z5643 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u46 Z2363 46),Z7109,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5008 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z6721,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,Z7299,Z2703,Z2703⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4202 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1167,Z5322,Z1167,Z1167⟩,⟨Z2013,Z6864,Z2013,Z2013⟩,⟨Z2857,Z7492,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z554 4),Z4592,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1384,(R (R Z5591 u32 32) u96 96),Z1384,Z1384⟩,⟨(R (R Z2239 u105 105) u123 123),Z7002,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z730 u47 47),(R Z4863 u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1568,Z5670,Z1568,Z1568⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7135,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R Z5035 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z6748,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),Z7356,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4360,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1205,(R (R Z5418 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2056,Z6905,Z2056,Z2056⟩,⟨(R Z2909 u128 128),Z7582,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4736 u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1430,(R (R Z5610 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2278,Z7047,Z2278,Z2278⟩,Z3319⟩,⟨⟨(R u1 Z814 1),(R Z4890 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5753,Z1659,Z1659⟩,⟨(R u111 Z2485 111),Z7179,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R Z4956 u79 79),Z935,Z935⟩,⟨Z1760,Z5828,Z1760,Z1760⟩,⟨Z2613,Z7221,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,Z5185,Z1117,Z1117⟩,⟨(R u46 Z1942 46),Z6784,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2782 117),Z7425,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z462,(R (R Z4450 u32 32) u96 96),Z462,Z462⟩,⟨Z1288,Z5501,Z1288,Z1288⟩,⟨Z2082,Z6935,Z2082,Z2082⟩,⟨(R u57 Z3002 57),Z7695,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z657,(R Z4819 u78 78),Z657,Z657⟩,⟨(R Z1497 u125 125),(R (R Z5631 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u46 Z2351 46),Z7077,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3686,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z6453,Z1808,Z1808⟩,⟨Z2668,Z7259,Z2668,Z2668⟩⟩,⟨⟨(R Z279 u78 78),(R Z4002 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1146,Z5261,Z1146,Z1146⟩,⟨(R Z1998 u47 47),Z6830,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2821 53),Z7454,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z522,Z4496,Z522,Z522⟩,⟨(R Z1335 u89 89),Z5544,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2191,Z6973,Z2191,Z2191⟩,⟨(R u122 Z3093 122),Z7761,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z706,(R Z4839 u78 78),Z706,Z706⟩,⟨Z1535,(R (R Z5647 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u46 Z2367 46),Z7118,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3735,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1013 68),(R Z5013 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z6731,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2714,Z7305,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z339 4),Z4244,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1174,(R (R Z5342 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u111 Z2021 111),Z6885,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2878,Z7512,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z4632,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1392 u123 123),(R (R Z5597 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2248,Z7010,Z2248,Z2248⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z779 u32 32),(R Z4868 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1572,Z5685,Z1572,Z1572⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7140,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z5048 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z6755,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z7364,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4392,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1211,(R (R Z5435 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2062,Z6909,Z2062,Z2062⟩,⟨(R u57 Z2922 57),Z7633,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z602,(R (R Z4740 u78 78) u79 79),Z602,Z602⟩,⟨Z1444,(R (R Z5614 u32 32) u96 96),Z1444,Z1444⟩,⟨Z2284,Z7057,Z2284,Z2284⟩,Z3351⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z4898 u78 78),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u65 Z1698 65),Z5761,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7183,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z4972 u79 79),Z942,Z942⟩,⟨Z1764,Z5864,Z1764,Z1764⟩,⟨Z2635,Z7232,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3875,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,Z5231,Z1121,Z1121⟩,⟨Z1962,Z6788,Z1962,Z1962⟩,⟨(R u117 Z2787 117),Z7434,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z476,(R (R Z4458 u32 32) u96 96),Z476,Z476⟩,⟨Z1302,(R (R Z5511 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2136,Z6939,Z2136,Z2136⟩,⟨(R u57 Z3012 57),Z7707,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1505,(R (R Z5635 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u46 Z2355 46),Z7086,(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4992 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z6515,Z1816,Z1816⟩,⟨Z2683,Z7278,Z2683,Z2683⟩⟩,⟨⟨Z301,(R Z4040 u78 78),Z301,Z301⟩,⟨Z1154,Z5270,Z1154,Z1154⟩,⟨Z2004,Z6839,Z2004,Z2004⟩,⟨(R u117 Z2835 117),Z7462,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4544,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1349,Z5564,Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z6982,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7801,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z711,(R Z4846 u78 78),Z711,Z711⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5651 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2430 111),Z7122,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1023,(R Z5019 u79 79),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z6737,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2718,Z7341,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z346 4),Z4274,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,(R (R Z5346 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2032,Z6890,Z2032,Z2032⟩,⟨Z2895,Z7525,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z574 68),Z4672,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,(R (R Z5601 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2267,Z7025,Z2267,Z2267⟩,(R u64 Z3269 64)⟩,⟨⟨(R Z784 u32 32),(R Z4876 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1594,Z5705,Z1594,Z1594⟩,⟨(R u46 Z2467 46),Z7150,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z5075 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1909 117),Z6767,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),Z7390,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,(R (R Z4428 u32 32) u96 96),Z387,Z387⟩,⟨Z1224,(R (R Z5440 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2067,Z6915,Z2067,Z2067⟩,⟨(R (R u57 Z2929 57) u58 58),Z7644,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z615,(R (R Z4744 u78 78) u79 79),Z615,Z615⟩,⟨Z1458,(R (R Z5618 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2290,Z7062,Z2290,Z2290⟩,Z3357⟩,⟨⟨Z882,(R Z4903 u78 78),Z882,Z882⟩,⟨Z1715,Z5772,Z1715,Z1715⟩,⟨Z2576,Z7191,Z2576,Z2576⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32694 ok32694)
