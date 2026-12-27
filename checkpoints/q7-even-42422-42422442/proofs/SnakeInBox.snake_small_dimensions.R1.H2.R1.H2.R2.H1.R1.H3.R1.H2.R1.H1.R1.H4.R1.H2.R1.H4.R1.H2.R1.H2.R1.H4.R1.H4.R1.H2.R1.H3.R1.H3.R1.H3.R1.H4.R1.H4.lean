import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s34011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711701987074490430) (lf 9002866873271107174420) (lf 57349)) (node (lf 88255274414894044026257412) (lf 878307491996762156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16845889723) (lf 819738703118647320) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 900818889574252596) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432581) (lf 3227943) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131685) (lf 1135019269370642508) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551768223) (lf 9297942726354516951070) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315726437) (lf 9371864829330008408128) (lf 7315726437) (lf 7315726437))) (node (node (lf 113811198828687) (lf 3375445) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458746023) (lf 7822194185559232315408) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 9297933724652820332584) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 6124958618387998687240) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671562903) (lf 3506559) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 1143993478646005776) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 864785694508711980) (lf 14027448465) (lf 14027448465)) (node (lf 64328208916533) (lf 8560027917512914272268) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1138823) (lf 70926889590849) (lf 7674611236765148987428) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1135014320159031342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980123821) (lf 9298023787849274884120) (lf 16980123821) (lf 16980123821)) (node (lf 1663131) (lf 9371783759039157452854) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 3227955) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 139651063988344) (lf 95119232770189) (lf 95119232770189)) (node (lf 2105537) (lf 7600878300367170224158) (lf 2105537) (lf 2105537)) (node (lf 15906676901) (lf 9298086864632337252424) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 3490139) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941055115281) (lf 7527082309176361648144) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344237589254090412032012) (lf 7600923341861002149928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 6494001586253917896712) (lf 17114718439) (lf 17114718439))) (node (node (lf 253979) (lf 107212048367632) (lf 253979) (lf 253979)) (node (lf 12148056213) (lf 6346436649659320827928) (lf 12148056213) (lf 12148056213)) (node (lf 1990867) (lf 9298113870836938735660) (lf 1990867) (lf 1990867)) (node (lf 8121147495) (lf 9002803818478277361676) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7010555472807673069606) (lf 2483200005)) (node (lf 57727649128487) (lf 878307492936286266) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356146207) (lf 9371873814539030609944) (lf 35738356146207) (lf 35738356146207)) (node (lf 1040479) (lf 9371900852629469298742) (lf 1040479) (lf 1040479))) (node (node (lf 42334217707533) (lf 3211583) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189349391) (lf 9297843639466133225488) (lf 26941189349391) (lf 26941189349391)) (node (lf 8412670172895966150788) (lf 864777997927317534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1144026463994839116) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 7379535378184181071888) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 6862972516317008347180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248919785) (lf 8781505937789120135176) (lf 17248919785) (lf 17248919785))) (node (node (lf 87421510402190) (lf 83570937061400) (lf 87421510402190) (lf 87421510402190)) (node (lf 12282388631) (lf 7600833261072361553944) (lf 12282388631) (lf 12282388631)) (node (lf 729171) (lf 837765196256067630) (lf 729171) (lf 729171)) (node (lf 13872528070710125199448) (lf 6272631653468280750094) (lf 13872528070710125199448) (lf 13872528070710125199448)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 8781695107665167712298) (lf 4765048839)) (node (lf 1400875) (lf 954870336271843392) (lf 1400875) (lf 1400875)) (node (lf 106115691405471) (lf 6715389548831227346974) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 9298086856935755857978) (lf 1892581) (lf 1892581))) (node (node (lf 43432789811215) (lf 3424585) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155307) (lf 6346436645261274316816) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535120437257) (lf 954849990474891294) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 936830091924209684) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 3473785) (lf 117108257235091) (lf 117108257235091)) (node (lf 92487031301390908245950482) (lf 900799098364952592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071971074416623758) (lf 9371756731943835041836) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577896691) (lf 8559928838321111941132) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 954870333990141982) (lf 303139) (lf 303139)) (node (lf 12953493657) (lf 6715425574329711493144) (lf 12953493657) (lf 12953493657)) (node (lf 2023623) (lf 7527091336166825705524) (lf 2023623) (lf 2023623)) (node (lf 14020102025499227619420) (lf 8781587005880947834894) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 90119) (lf 141304358953151) (lf 9445615752638705991700) (lf 90119)) (node (lf 125905424130181) (lf 927848737165393964) (lf 125905424130181) (lf 125905424130181)) (node (lf 12550758555) (lf 7379535382582227583000) (lf 12550758555) (lf 12550758555)) (node (lf 679963) (lf 918833288083767348) (lf 679963) (lf 679963))) (node (node (lf 92919001391241) (lf 3195179) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964965) (lf 113262784872526) (lf 59926403964965) (lf 59926403964965)) (node (lf 9371810785588751483038) (lf 7084360459103108497438) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7852630117) (lf 9371873836529263165504) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600842271574581174410) (lf 3490133) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781442908838841073806) (lf 6641611572038928285712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893197963) (lf 783718702192640040) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 7674485120582419595272) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 684626312694005776) (lf 12282159251) (lf 12282159251)) (node (lf 64324987297813) (lf 6420178589958019465240) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712333) (lf 7600959372857044434988) (lf 1712333) (lf 1712333)) (node (lf 139104664576181) (lf 7231871351402665394188) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1204363) (lf 2105599) (lf 7010555471708161441828) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 954862082686738484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 138551351525556) (lf 7822320290746845429784) (lf 138551351525556) (lf 138551351525556)) (node (lf 6241820749) (lf 7822284278442500816950) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033517067) (lf 3506485) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125901) (lf 6198790635077291409424) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663171) (lf 9371765731446508404766) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 9371900862525073948744) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 82209907429028706310520840) (lf 3162467) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11215908654132681342992) (lf 9297969740255699828752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871749) (lf 9371810772940340330536) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718383) (lf 8781397851398063046664) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671579275) (lf 734173610880778264) (lf 10671579275) (lf 10671579275)) (node (lf 16443154597) (lf 7527028270378879615000) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632900) (lf 9372080991117006307372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 7674728317161321299980) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 7674728331454972461094) (lf 11074084997)) (node (lf 57727112224777) (lf 954870335869190202) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576148511) (lf 1134990677303558168) (lf 34638576148511) (lf 34638576148511)) (node (lf 17181671640) (lf 7822284280641524072506) (lf 17181671640) (lf 17181671640))) (node (node (lf 112709673787531) (lf 3375425) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 6420178585559972954128) (lf 61026184060967) (lf 61026184060967)) (node (lf 15503794375) (lf 900806794946347038) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 9371900865823608832078) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 837748703581650960) (lf 12953460881) (lf 12953460881)) (node (lf 61028331806735) (lf 7822203208151649861676) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248886993) (lf 8560226073697495678984) (lf 17248886993) (lf 17248886993))) (node (node (lf 855771350710796430) (lf 1135014318682636312) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12282290327) (lf 9371720692151699734552) (lf 12282290327) (lf 12282290327)) (node (lf 680007) (lf 7600923345159537033262) (lf 680007) (lf 680007)) (node (lf 8523833403) (lf 8781388847497343172622) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 9003074054247129382960) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 1144021520621748288) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691307167) (lf 7527046288075924013086) (lf 106115691307167) (lf 106115691307167)) (node (lf 1876131) (lf 1135009369001230394) (lf 1876131) (lf 1876131))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 7822176171160722800656) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135164195684672269221896) (lf 1144001175227400222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 792724799452741670) (lf 16846250155) (lf 16846250155))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617462112403) (lf 7822338300747308433424) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523155985) (lf 9297978762848117375020) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 6051198665889813790732) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 1144003926154002462) (lf 1351843) (lf 1351843)) (node (lf 105565331554456) (lf 7527082313574408159256) (lf 105565331554456) (lf 105565331554456)) (node (lf 1777753) (lf 9371765743541136310324) (lf 1777753) (lf 1777753)) (node (lf 16980599021) (lf 9003056021156922195982) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 548875) (lf 1153061709118619838) (lf 9445831925420820168724) (lf 548875)) (node (lf 8412526040113757855906) (lf 1135014320024813612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953542837) (lf 837753101628162072) (lf 12953542837) (lf 12953542837)) (node (lf 104576584825608356753915930) (lf 9298086853637220974644) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6198790635083801870468) (lf 3326251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 116559172272212) (lf 59926672416781) (lf 59926672416781)) (node (lf 70922862583857) (lf 7822230222052832739358) (lf 70922862583857) (lf 70922862583857)) (node (lf 7852564517) (lf 1135012667536113728) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3424599) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 7527055287578597376016) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 810740299956912168) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298226494919463764140) (lf 8559955857719852957704) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910025) (lf 810727102260609040) (lf 1677910025) (lf 1677910025)) (node (lf 1482931) (lf 7084261376612771282968) (lf 1482931) (lf 1482931)) (node (lf 14027399313) (lf 9371846803936382615596) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513980628) (lf 7010528436916257636364) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1597587) (lf 17249050817) (lf 9002812838871671652388) (lf 1597587)) (node (lf 8486285992611741450374) (lf 878304194132918326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 7600977376260437671960) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 900819989085880374) (lf 761933) (lf 761933))) (node (node (lf 13624254603) (lf 3424567) (lf 13624254603) (lf 13624254603)) (node (lf 11611185293) (lf 6715299469142098378768) (lf 11611185293) (lf 11611185293)) (node (lf 97926681079912863791333380) (lf 7822257243650597011486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 7822347340931912024140) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059465) (lf 3309923) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702701) (lf 7379517363785671557136) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 918826691014000680) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960233) (lf 8560054936911655288840) (lf 16040960233) (lf 16040960233))) (node (node (lf 837756402512576650) (lf 878304192119652376) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307680295) (lf 9371702677753190219800) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726246480931749908) (lf 7822230230848925761582) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 8781587004781436207116) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 8781695105466144456742) (lf 13221601413)) (node (lf 11879653543) (lf 1144021520219095098) (lf 11879653543) (lf 11879653543)) (node (lf 69823216705567) (lf 6641584558137745408030) (lf 69823216705567) (lf 69823216705567)) (node (lf 876645) (lf 900822188109135930) (lf 876645) (lf 876645))) (node (node (lf 774698310208405636) (lf 3547567) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743823) (lf 7084261372214724771856) (lf 34637770743823) (lf 34637770743823)) (node (lf 8486430125394151096454) (lf 7822338308443889827870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1135023662652391508) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (node (lf 63225610018867) (lf 7527136352371890192400) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644900102929432590) (lf 6715425585324827770924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153052362330144944) (lf 9445669789237164769288) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 2080579601) (lf 819744752982736926) (lf 2080579601) (lf 2080579601)) (node (lf 9076653868811560468630) (lf 7084333434206809341976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 9371810776238875213870) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980598971) (lf 8560054940210190172174) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133315338247) (lf 3178789) (lf 9002947964452679057476) (lf 40133315338247)) (node (lf 90068884532267569981440010) (lf 1135017070347386952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 105015911309471) (lf 9297933719155262193694) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892515) (lf 7822320312737077985344) (lf 1892515) (lf 1892515))) (node (node (lf 113809185431687) (lf 3408207) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403519221903) (lf 6420241635954756255760) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 6715389554328785485864) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 1153035862406750288) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816619585683) (lf 7822347307946563190800) (lf 102816619585683) (lf 102816619585683)) (node (lf 1513254010252492816) (lf 7822257251347178405932) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 68727597867123) (lf 7231790286609372577804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1351717) (lf 864783498371137576) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 9297969744653746339864) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 9371783757939645825076) (lf 8120901705) (lf 8120901705)) (node (lf 16980484317) (lf 7231871355800711905300) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 8560036937906308562980) (lf 1138821)) (node (lf 1368103) (lf 954870335063883822) (lf 1368103) (lf 1368103)) (node (lf 16980074677) (lf 7527136356769936703512) (lf 16980074677) (lf 16980074677)) (node (lf 1810587) (lf 1135006070466347060) (lf 1810587) (lf 1810587))) (node (node (lf 7379454317793767399558) (lf 3244337) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686315) (lf 1144030866671910996) (lf 11879686315) (lf 11879686315)) (node (lf 12953575601) (lf 6863008537417445982238) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 918844283200045128) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3359067) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622121) (lf 6715425569931664982032) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 837761897721184296) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 7674584199774221926408) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10268876937) (lf 878307490117713936) (lf 10268876937) (lf 10268876937)) (node (lf 12148170917) (lf 7822131139562495524888) (lf 12148170917) (lf 12148170917)) (node (lf 942163) (lf 927836089292013612) (lf 942163) (lf 942163)) (node (lf 1135041811574325428) (lf 7010555458514021908492) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 8707908128071660404772) (lf 2483101701)) (node (lf 26940786663461) (lf 107214598504502) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956091) (lf 9371864807339775852568) (lf 69823350956091) (lf 69823350956091)) (node (lf 2072797) (lf 9371864823832450269238) (lf 2072797) (lf 2072797))) (node (node (lf 13624500363) (lf 3440955) (lf 13624500363) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 7526956208386795044880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412670172896167502018) (lf 7379562407478526738462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 954875279242330188) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 3342697) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879702673) (lf 819734305072136208) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132676) (lf 1134999473396580392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927441) (lf 8560081958509419560968) (lf 16040927441) (lf 16040927441))) (node (node (lf 1279072873453092876) (lf 918841536568459288) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11437512780695877238806) (lf 6862963498122637312024) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 7084369475098456277038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710259515496) (lf 9445795892225754628108) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1105927) (lf 3375389) (lf 8707718980185845383210) (lf 1105927)) (node (lf 15637749925) (lf 927848738507571264) (lf 15637749925) (lf 15637749925)) (node (lf 69823216607263) (lf 9297915704756752678942) (lf 69823216607263) (lf 69823216607263)) (node (lf 942183) (lf 918836586618650682) (lf 942183) (lf 942183))) (node (node (lf 918828891447050372) (lf 3293509) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61027123585063) (lf 7822131135164449013776) (lf 61027123585063) (lf 61027123585063)) (node (lf 40136939708425) (lf 7822347315643144585246) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 950373879711924232) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801155093) (lf 3375481) (lf 46732801155093) (lf 46732801155093)) (node (lf 63225878470707) (lf 9298023783451228373008) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532684431) (lf 7527082324569524437036) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153051262549885104) (lf 6124958620587021942796) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 532505) (lf 900827138461597726) (lf 532505) (lf 532505)) (node (lf 12953510057) (lf 7822203197156533583896) (lf 12953510057) (lf 12953510057)) (node (lf 1777815) (lf 9371864819434403758126) (lf 1777815) (lf 1777815)) (node (lf 2072701) (lf 8560172033800502018062) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 8781713156148537688168) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 954875284275494988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551866527) (lf 7084333437505344225310) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990851) (lf 7600977398250670227520) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3539279) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904783) (lf 7084324422609508073488) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560226109437932765320) (lf 7527046293573482151976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590604) (lf 7674476113383164837896) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3691175955) (lf 3383707) (lf 3691175955) (lf 3691175955)) (node (lf 8929061901273753084066) (lf 954842293893496848) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448521) (lf 7379562415175108132908) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 6272631652368769122316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88253503491431971867082756) (lf 954855490918711336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11585104749883086422042) (lf 7379517368183718068248) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368585) (lf 864790092555223092) (lf 14564368585) (lf 14564368585)) (node (lf 70927023726655) (lf 9002803822876323872788) (lf 70927023726655) (lf 70927023726655)))))) (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 9445588731040941719572) (lf 90117)) (node (lf 99517413531813) (lf 918828887084204067) (lf 99517413531813) (lf 99517413531813)) (node (lf 12550824107) (lf 9297978751853001097240) (lf 12550824107) (lf 12550824107)) (node (lf 778333) (lf 9298059832039456702516) (lf 778333) (lf 778333))) (node (node (lf 92918464454789) (lf 3260711) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131661) (lf 1144026468625399884) (lf 26941055131661) (lf 26941055131661)) (node (lf 7084410014100092207262) (lf 9371729702649489375262) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7852597349) (lf 7822347334334842257472) (lf 7852597349) (lf 7852597349))) (node (node (lf 6420178585566483398790) (lf 3391829) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 774698308798349328) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 9371720700947792756776) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 6272532570977943535624) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893319) (lf 3539327) (lf 10268893319) (lf 10268893319)) (node (lf 29140480991253) (lf 9372080975723843518480) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 9298023798844391161900) (lf 14027448465) (lf 14027448465)) (node (lf 112434676557187077582389332) (lf 8707601870102859120652) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 1204359) (lf 17249067261) (lf 8560054952304818077732) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 918841538447507508) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16980025517) (lf 9371810764144247308312) (lf 16980025517) (lf 16980025517)) (node (lf 2056347) (lf 7379562420672666271798) (lf 2056347) (lf 2056347))) (node (node (lf 5033271307) (lf 3277107) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125925) (lf 1144052854756982908) (lf 130303739125925) (lf 130303739125925)) (node (lf 565315) (lf 7822239229252087496734) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9371873840927309676616) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288473613) (lf 3539291) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 7600869285471334072336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939109294114947084) (lf 7822284270745919422504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 7010510420318724866056) (lf 16040911055) (lf 16040911055))) (node (node (lf 483355) (lf 1134996725959720976) (lf 483355) (lf 483355)) (node (lf 16443154597) (lf 6641584554839210524696) (lf 16443154597) (lf 16443154597)) (node (lf 1728659) (lf 9371900847131911159852) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 9445525676248111906828) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 8560081975002093977638) (lf 4630814725)) (node (lf 57727112241161) (lf 900827140340645946) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956079) (lf 954846691940007960) (lf 69823350956079) (lf 69823350956079)) (node (lf 778271) (lf 1135007169977974838) (lf 778271) (lf 778271))) (node (node (lf 5167751181) (lf 3244351) (lf 5167751181) (lf 5167751181)) (node (lf 61026184060971) (lf 9371630615761105649680) (lf 61026184060971) (lf 61026184060971)) (node (lf 1630279) (lf 9298023791147809767454) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 9372081008709192351820) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3422724115) (lf 3162479) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 7527109330774125920272) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 7379481350381815316524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906709681) (lf 9002866866674037407752) (lf 15906709681) (lf 15906709681))) (node (node (lf 104464276209814) (lf 83570937323544) (lf 104464276209814) (lf 104464276209814)) (node (lf 16577388723) (lf 7822194189957278826520) (lf 16577388723) (lf 16577388723)) (node (lf 778329) (lf 9371783754641110941742) (lf 778329) (lf 778329)) (node (lf 2056315) (lf 7674584203072756809742) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9003056036550084984874) (lf 9597689991)) (node (lf 32438747504683) (lf 107215269593152) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200686117051) (lf 6862963501421172195358) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925349) (lf 954865383637680186) (lf 1925349) (lf 1925349))) (node (node (lf 43433863553039) (lf 3457353) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 6641584550441164013584) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259970569) (lf 9298113863140357341214) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 1098959680724164628) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 3506553) (lf 99516071190661) (lf 99516071190661)) (node (lf 92487031319405306755432466) (lf 9298059812248247402512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071970524325265550) (lf 7084369473998944649260) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846332147) (lf 8707502790911056789516) (lf 16846332147) (lf 16846332147))) (node (node (lf 319523) (lf 107212987891742) (lf 319523) (lf 319523)) (node (lf 12148088985) (lf 6862999526919656341528) (lf 12148088985) (lf 12148088985)) (node (lf 1630359) (lf 7822239241346715402292) (lf 1630359) (lf 1630359)) (node (lf 14020102025499227553884) (lf 9002947934765865107470) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 155655) (lf 141304358887615) (lf 9002947938064399990804) (lf 155655)) (node (lf 125905692565637) (lf 94568939716652) (lf 125905692565637) (lf 125905692565637)) (node (lf 16845856939) (lf 7527109335172172431384) (lf 16845856939) (lf 16845856939)) (node (lf 1007691) (lf 9298077846437966217268) (lf 1007691) (lf 1007691))) (node (node (lf 110511187435657) (lf 3244331) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 1135020366734786638) (lf 59926403964941) (lf 59926403964941)) (node (lf 9371810785588483047582) (lf 7379508364282998194206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693637) (lf 954868682172563520) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600842271574581174406) (lf 3539285) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 6715398548333900709904) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8634004080183119200394) (lf 6862999535715749363752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484301) (lf 8559928836122088685576) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671546503) (lf 878285499884830736) (lf 10671546503) (lf 10671546503)) (node (lf 1387172460461703204) (lf 6641539518842936737816) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14027432081) (lf 7822320301741961707564) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461525) (lf 7674593209172499939340) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1335435) (lf 17249067201) (lf 7674638258362913259556) (lf 1335435)) (node (lf 100617059377319) (lf 98966986227764) (lf 100617059377319) (lf 100617059377319)) (node (lf 138551351525548) (lf 900803496411463704) (lf 138551351525548) (lf 138551351525548)) (node (lf 8389369941) (lf 864791192066850870) (lf 8389369941) (lf 8389369941))) (node (node (lf 9597722763) (lf 3522869) (lf 9597722763) (lf 9597722763)) (node (lf 11879686309) (lf 6346364587667236257808) (lf 11879686309) (lf 11879686309)) (node (lf 1613893) (lf 7084387480700872769566) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1135017065582624840) (lf 1892455) (lf 1892455))) (node (node (lf 79724190736521) (lf 3195235) (lf 79724190736521) (lf 79724190736521)) (node (lf 11215908654132547092496) (lf 9371756716550672252944) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 112713566560397) (lf 7822320299542938452008) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 6494019600652427411464) (lf 16040714415) (lf 16040714415))) (node (node (lf 12550660251) (lf 878288798956634136) (lf 12550660251) (lf 12550660251)) (node (lf 16443154581) (lf 7822176175558769311768) (lf 16443154581) (lf 16443154581)) (node (lf 102762089264516544363790356) (lf 6862999539014284247086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 9445615748240659480588) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 8560172046994641551398) (lf 13221568645)) (node (lf 57727649128457) (lf 107214866939962) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705591) (lf 1143997876692516888) (lf 69823216705591) (lf 69823216705591)) (node (lf 17181671632) (lf 864793391090106426) (lf 17181671632) (lf 17181671632))) (node (node (lf 95117487743109) (lf 3408193) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637770743847) (lf 6641539514444890226704) (lf 34637770743847) (lf 34637770743847)) (node (lf 13490512007) (lf 9298059819944828796958) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 1135020364117508174) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013756563) (lf 3342703) (lf 12013756563) (lf 12013756563)) (node (lf 7084346957107568115856) (lf 9297996761853464100880) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 100949364644900102929465414) (lf 783720901215895596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886961) (lf 8707800026287440527368) (lf 17248886961) (lf 17248886961))) (node (node (lf 253977) (lf 1144021517937393688) (lf 253977) (lf 253977)) (node (lf 16577388711) (lf 6641611576436974796824) (lf 16577388711) (lf 16577388711)) (node (lf 679959) (lf 7822284274044454305838) (lf 679959) (lf 679959)) (node (lf 17114833147) (lf 7674593210272011567118) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 9445831940813982957616) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 927851487487967304) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200686117039) (lf 7600833264370896437278) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925351) (lf 1144016568390189114) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 3490125) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221927) (lf 756683910288834576) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485877768) (lf 9372080983420424912926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 936839987528859686) (lf 15772246187) (lf 15772246187))) (node (node (lf 954846693886673028) (lf 3375485) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133602945179827) (lf 918813496874467344) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523123217) (lf 9371765739143089799212) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 6272559594774731063308) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368227) (lf 1144001175226966046) (lf 1368227) (lf 1368227)) (node (lf 100067639099544) (lf 7600869289869380583448) (lf 100067639099544) (lf 100067639099544)) (node (lf 5973385289) (lf 7822257255745224917044) (lf 5973385289) (lf 5973385289)) (node (lf 17249050869) (lf 9445831922122285285390) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 548883) (lf 1153061709118554302) (lf 6272640672762163413028) (lf 548883)) (node (lf 8412490009117514285188) (lf 878307492130979886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953542829) (lf 9297996766251510611992) (lf 12953542829) (lf 12953542829)) (node (lf 1810643) (lf 954862085102796852) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3522861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 116561319755860) (lf 59926403915789) (lf 59926403915789)) (node (lf 8657575999) (lf 810734802398773278) (lf 8657575999) (lf 8657575999)) (node (lf 6778560549) (lf 1144019866925072448) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3473751) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365801) (lf 7822203192758487072784) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928551710789) (lf 9371756729744811786280) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 9445399573259522048008) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 878301992559493136) (lf 1677893641) (lf 1677893641)) (node (lf 12148170917) (lf 7379409281792660979736) (lf 12148170917) (lf 12148170917)) (node (lf 14027399313) (lf 918828890037256236) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513980596) (lf 7674611223571009454092) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7158066364012550996100) (lf 2105537) (lf 8560226089090658467876) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 918841538581725238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244535) (lf 7822338305145354944536) (lf 35738356244535) (lf 35738356244535)) (node (lf 1024093) (lf 7822338321638029361206) (lf 1024093) (lf 1024093))) (node (node (lf 11476787339) (lf 3506487) (lf 11476787339) (lf 11476787339)) (node (lf 15906218149) (lf 6862873421732043227152) (lf 15906218149) (lf 15906218149)) (node (lf 97926681115941660810297348) (lf 837756400163045406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 927853681478058060) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559501) (lf 3342691) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524493969) (lf 7527091316375616405520) (lf 97318524493969) (lf 97318524493969)) (node (lf 121509793800333) (lf 9371864816135868874792) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936173) (lf 8781415865796572561416) (lf 17248936173) (lf 17248936173))) (node (node (lf 221197) (lf 864780748853870616) (lf 221197) (lf 221197)) (node (lf 11437260579116744491030) (lf 6420241640352802766872) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510330671253) (lf 810743598491795502) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050111280365750) (lf 9002947933666353479692) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 9445831935316424818726) (lf 11074183301)) (node (lf 128104984289447) (lf 900827140743299136) (lf 128104984289447) (lf 128104984289447)) (node (lf 34638307647519) (lf 7084306415907579953182) (lf 34638307647519) (lf 34638307647519)) (node (lf 942181) (lf 9298059835337991585850) (lf 942181) (lf 942181))) (node (node (lf 918813498284261508) (lf 3178821) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61027123585067) (lf 7379409277394614468624) (lf 61027123585067) (lf 61027123585067)) (node (lf 1646665) (lf 918821193455861790) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1144030862041350228) (lf 7449976939) (lf 7449976939))) (node (node (lf 1677893637) (lf 3178869) (lf 1677893637) (lf 1677893637)) (node (lf 32439150206995) (lf 7600923328666862616592) (lf 32439150206995) (lf 32439150206995)) (node (lf 100949364644899552838074382) (lf 6862999537914772619308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986469257216176) (lf 8707908112678497615880) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 4362330137) (lf 878301993499017246) (lf 4362330137) (lf 4362330137)) (node (lf 12953510069) (lf 7379481339386699038744) (lf 12953510069) (lf 12953510069)) (node (lf 1777875) (lf 7822338317239982850094) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 7010555459613533536270) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 9445669822222513602628) (lf 22541666230281)) (node (lf 102816082665643) (lf 1144024269602144328) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551866551) (lf 9371720695450234617886) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990891) (lf 900825486644019264) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3440975) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904807) (lf 6641602564839673528336) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107668906181) (lf 6862963506918730334248) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930564993069) (lf 5239505895649074839560) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 954862087250813060) (lf 3506557) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 133603213631667) (lf 927820696129224720) (lf 133603213631667) (lf 133603213631667)) (node (lf 1513254010118275088) (lf 837764096744439852) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 66528306159669) (lf 8707529812508821061644) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 29140078370853) (lf 864783491928686632) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115755) (lf 9371756720948718764056) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 7379562419573154644020) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131228) (lf 6494019607249497178132) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204357) (lf 70927023841401) (lf 8781397866791225835556) (lf 1204357)) (node (lf 30239724216359) (lf 95668451344430) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980074669) (lf 7600923333064909127704) (lf 16980074669) (lf 16980074669)) (node (lf 2056403) (lf 1144013269855305780) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767399556) (lf 3326257) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 138549404860536) (lf 97318390292621) (lf 97318390292621)) (node (lf 12953575601) (lf 7084369466302363254814) (lf 12953575601) (lf 12953575601)) (node (lf 15638241445) (lf 9298077857433082495048) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288473615) (lf 3391835) (lf 3288473615) (lf 3288473615)) (node (lf 26941189333009) (lf 6862999522521609830416) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928820162573) (lf 9371783751342576058408) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 8560027915313891016712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14563877013) (lf 900827137522073616) (lf 14563877013) (lf 14563877013)) (node (lf 1482917) (lf 711652312061558808) (lf 1482917) (lf 1482917)) (node (lf 679955) (lf 9298086849239174463532) (lf 679955) (lf 679955)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8781695104366632828964) (lf 4630585349)) (node (lf 22542605918217) (lf 1135007172595253302) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356211759) (lf 7822347312344609701912) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980353237) (lf 927841586850152502) (lf 16980353237) (lf 16980353237))) (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7600743184681767469072) (lf 1433647) (lf 1433647)) (node (lf 7822338331541218279556) (lf 7527136360068471586846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 9298113888429124780108) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256140) (lf 3178861) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318390276241) (lf 9297978747454954586128) (lf 97318390276241) (lf 97318390276241)) (node (lf 8117504253868195217548) (lf 1144006672785539112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040927409) (lf 7674647250169005228040) (lf 16040927409) (lf 16040927409))) (node (node (lf 1302559) (lf 927848735823216664) (lf 1302559) (lf 1302559)) (node (lf 11437512784544503480342) (lf 7084324427007554584600) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8117540287063797563540) (lf 7822239238048180518958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710259515480) (lf 9445831921022773657612) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 8560172049193664806954) (lf 1006706695)) (node (lf 128104447385737) (lf 954868679756480547) (lf 128104447385737) (lf 128104447385737)) (node (lf 96111964126363120197550110) (lf 9371702681051725103134) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 942187) (lf 9298077849736501100602) (lf 942187) (lf 942187))) (node (node (lf 918828891648401540) (lf 3342661) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049777679) (lf 711647914015047696) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 927828392710619166) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960491) (lf 666609716234977292) (lf 7449960491) (lf 7449960491))) (node (node (lf 5704687637) (lf 3408249) (lf 5704687637) (lf 5704687637)) (node (lf 63225878437907) (lf 9371810759746200797200) (lf 63225878437907) (lf 63225878437907)) (node (lf 1071971074416656582) (lf 7822230229749414133804) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1990771) (lf 6272532573176966791180) (lf 1990771) (lf 1990771))) (node (node (lf 532497) (lf 918841536971112478) (lf 532497) (lf 532497)) (node (lf 12953510041) (lf 783709906099617816) (lf 12953510041) (lf 12953510041)) (node (lf 1728711) (lf 954858786567913518) (lf 1728711) (lf 1728711)) (node (lf 70926889558125) (lf 9002893891570336563214) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 84122371432583) (lf 3326245) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 112161125761100) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 105015642808479) (lf 7527055295275178770462) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990819) (lf 7822338327135587500096) (lf 1990819) (lf 1990819))) (node (node (lf 113810124955787) (lf 3211601) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746027) (lf 7379472327789397770256) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560262138234951729288) (lf 7600833269868454576168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944845590572) (lf 8559919828922833928200) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3691241495) (lf 3408255) (lf 3691241495) (lf 3691241495)) (node (lf 8929043885775664726162) (lf 9298113855443775946768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027448521) (lf 7527136367765052981292) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 6493992581253686394892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88255274414894044227608610) (lf 92369916461096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325107) (lf 7527091320773662916632) (lf 12819325107) (lf 12819325107)) (node (lf 14564368537) (lf 9298023803242437673012) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 9445525680646158417940) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))))) (node (node (node (node (node (lf 155653) (lf 141304358985975) (lf 7674728321559367811092) (lf 155653)) (node (lf 125905692598437) (lf 918828892922937388) (lf 125905692598437) (lf 125905692598437)) (node (lf 12550824091) (lf 9371765728147973521432) (lf 12550824091) (lf 12550824091)) (node (lf 1007709) (lf 9371846808334429126708) (lf 1007709) (lf 1007709))) (node (node (lf 92919001325701) (lf 3326247) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416811) (lf 954876383787122766) (lf 59926672416811) (lf 59926672416811)) (node (lf 9371810785588751548590) (lf 6715425577628246376478) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7047258181) (lf 927847084408291392) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 3424597) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 9297933711458680799248) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893214411) (lf 6641611585233067819048) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639725) (lf 6493893499862860808200) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282175639) (lf 684626310546522128) (lf 12282175639) (lf 12282175639)) (node (lf 64324987412517) (lf 6198817661073102192664) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 9371810775139363586092) (lf 14027432137) (lf 14027432137)) (node (lf 112434676543674628493180980) (lf 9445471633052583362572) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1335431) (lf 17249067261) (lf 8707628904894762926116) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 927848737702264884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105565599989932) (lf 7527172385566955733016) (lf 105565599989932) (lf 105565599989932)) (node (lf 1126020867216195738) (lf 7527136373262611120182) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 2885804043) (lf 3375413) (lf 2885804043) (lf 2885804043)) (node (lf 11611234445) (lf 1144052856904466556) (lf 11611234445) (lf 11611234445)) (node (lf 1614019) (lf 819742001653530654) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 954873080219074632) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288473609) (lf 3318163) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681343016) (lf 7822230214356251344912) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100344827939107644646129676) (lf 864783495485456424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 7674593206973476683784) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959676955) (lf 1135014318145765392) (lf 3959676955) (lf 3959676955)) (node (lf 16443154581) (lf 7084306412609045069848) (lf 16443154581) (lf 16443154581)) (node (lf 1744981) (lf 1135001672419835948) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 7674701295563557027852) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9002812839971183280166) (lf 9463472261)) (node (lf 26940786647049) (lf 918841538850160698) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823350956063) (lf 9298113859841822457880) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752254075088) (lf 9372080996614564446262) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 81000834017446539126980612) (lf 3326271) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 6198817656675055681552) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302198343) (lf 9371810767442782191646) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 954876378753957966) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (node (lf 12953460905) (lf 7600896307069098344464) (lf 12953460905) (lf 12953460905)) (node (lf 1695823) (lf 7527055302971760164908) (lf 1695823) (lf 1695823)) (node (lf 17248919761) (lf 7674728314962298044424) (lf 17248919761) (lf 17248919761))) (node (node (lf 104464276209806) (lf 107212585238552) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819292327) (lf 774702706844860440) (lf 12819292327) (lf 12819292327)) (node (lf 974937) (lf 7379562416274619760686) (lf 974937) (lf 974937)) (node (lf 8523849851) (lf 8560027918612425900046) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 9002812845468741419056) (lf 13355786375)) (node (lf 32438747488267) (lf 1135012670153392192) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115691372703) (lf 7084324430306089467934) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 9298113878533520130106) (lf 1990885) (lf 1990885))) (node (node (lf 43433863667727) (lf 3375437) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221931) (lf 7084306408210998558736) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874249) (lf 9371900839435329765406) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1098959680724262932) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 3539321) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031319406406267060242) (lf 9371846788543219826704) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1712209) (lf 7600878308063751618604) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 8781289767206029213708) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 1135014319085289502) (lf 352291) (lf 352291)) (node (lf 12953395353) (lf 7084360455804573614104) (lf 12953395353) (lf 12953395353)) (node (lf 2023575) (lf 819754096281436212) (lf 2023575) (lf 2023575)) (node (lf 14020088513050675347548) (lf 8707908115977032499214) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548871) (lf 1153061709118619886) (lf 9003056024455457079316) (lf 548871)) (node (lf 125906229436549) (lf 107213927415852) (lf 125906229436549) (lf 125906229436549)) (node (lf 105015911276715) (lf 7600896311467144855576) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 9371864822732938641460) (lf 614427) (lf 614427))) (node (node (lf 110512261177481) (lf 3260715) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 1135020368882270286) (lf 26941055082509) (lf 26941055082509)) (node (lf 1581121) (lf 7527082316872943042590) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 9298113881832055013440) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600842271574514024582) (lf 3359063) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 6862972500923845558288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 7084360464600666636328) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 8781289765007005958152) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282224791) (lf 878288798419763216) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460461703188) (lf 6715326495137909162008) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14027432081) (lf 900814491527741484) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461493) (lf 8781397853597086302220) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597579) (lf 17249067201) (lf 8560081973902582349860) (lf 1597579)) (node (lf 6715398561535624495238) (lf 107214464286772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138550948823212) (lf 9298059816646293913624) (lf 138550948823212) (lf 138550948823212)) (node (lf 761941) (lf 9298023804341949300790) (lf 761941) (lf 761941))) (node (node (lf 10403029131) (lf 3359031) (lf 10403029131) (lf 10403029131)) (node (lf 11879686285) (lf 6420151563962208682000) (lf 11879686285) (lf 11879686285)) (node (lf 46734412161093) (lf 7379535385880762466334) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1144024264971583560) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015053) (lf 3228003) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783085) (lf 6863008529720864587792) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 900812292504485928) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773255855) (lf 7010528434717234380808) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12550627475) (lf 774708756306296856) (lf 12550627475) (lf 12550627475)) (node (lf 134702322458773) (lf 756688308335345688) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 7379508373079091216430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 8560226075896518934540) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 3293455) (lf 8560226090190170095654) (lf 10000375941)) (node (lf 97318121824421) (lf 1135014320964337722) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638576082975) (lf 9372080980121890029592) (lf 34638576082975) (lf 34638576082975)) (node (lf 17181638864) (lf 9298023806540972556346) (lf 17181638864) (lf 17181638864))) (node (node (lf 112709673787525) (lf 3440961) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841409253391) (lf 6715326490739862650896) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503843527) (lf 9371846796239801221150) (lf 15503843527) (lf 15503843527)) (node (lf 15638012073) (lf 1144027563506466894) (lf 15638012073) (lf 15638012073))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9371783738148436525072) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 9297942734051098345516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248690353) (lf 8781587002582412951560) (lf 17248690353) (lf 17248690353))) (node (node (lf 253969) (lf 878297595452440606) (lf 253969) (lf 253969)) (node (lf 105015642841255) (lf 6715398552731947221016) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 864786794020339758) (lf 581655) (lf 581655)) (node (lf 16980599027) (lf 8560036925811680657422) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 8707746012778725933118) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 954873085252239432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200686117023) (lf 7822194193255813709854) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 9372080998813587701818) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365063) (lf 3539277) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155279) (lf 9297915697060171284496) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135754527527676485861384) (lf 6420241649148895789096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9224444023324234301610) (lf 936842186552115242) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087250813074) (lf 3391869) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816485367955) (lf 9298077826646756917264) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535388905489) (lf 7084387488397454164012) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 6493920523659648335884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 1144021518340046878) (lf 1400995) (lf 1400995)) (node (lf 105565331456152) (lf 7822230218754297856024) (lf 105565331456152) (lf 105565331456152)) (node (lf 8120901717) (lf 837768494790950964) (lf 8120901717) (lf 8120901717)) (node (lf 17249050861) (lf 9002749779680795328532) (lf 17249050861) (lf 17249050861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061708850118846) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 927848737299611694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980123835) (lf 9371783742546483036184) (lf 16980123835) (lf 16980123835)) (node (lf 1810635) (lf 9298113875234985246772) (lf 1810635) (lf 1810635))) (node (node (lf 7379454313395251101828) (lf 3178801) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532859376786292748) (lf 1135023667417153620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1441222253865320496) (lf 9297969747952281223198) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 15906709733) (lf 9372081002112122585152) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3490135) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622125) (lf 783705508053106704) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 819747499211669544) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 6125057697579801018376) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330573011789929414664) (lf 878304191582781456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148170901) (lf 7526983234382605828120) (lf 12148170901) (lf 12148170901)) (node (lf 1712273) (lf 9298077842039919706156) (lf 1712273) (lf 1712273)) (node (lf 1135041812513849524) (lf 8707628891700623392780) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1089541) (lf 3162371) (lf 8707800041680603316260) (lf 1089541)) (node (lf 8486322024707295297670) (lf 927848737836482614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356244527) (lf 918817894920978456) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810645) (lf 918834387595395126) (lf 1810645) (lf 1810645))) (node (node (lf 13624270987) (lf 3359035) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 7084234350616960499728) (lf 130303739076749) (lf 130303739076749)) (node (lf 97926681115943859833552900) (lf 9297996769550045495326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 9298086866831360507980) (lf 15638257831) (lf 15638257831))) (node (node (lf 792713258540826760) (lf 3178857) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879702697) (lf 7600878292670588829712) (lf 11879702697) (lf 11879702697)) (node (lf 130305886822541) (lf 927833890268758056) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960209) (lf 7010555456314998652936) (lf 16040960209) (lf 16040960209))) (node (node (lf 1812111373) (lf 878307490654584856) (lf 1812111373) (lf 1812111373)) (node (lf 11437512784544503578662) (lf 6641602569237720039448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134705007206549) (lf 9297969756748374245422) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 9445669791436188024844) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 7010555475006696325162) (lf 13221666949)) (node (lf 15637749927) (lf 918839888039215168) (lf 15637749927) (lf 15637749927)) (node (lf 69823216672815) (lf 7822176178857304195102) (lf 69823216672815) (lf 69823216672815)) (node (lf 827459) (lf 9371846811632964010042) (lf 827459) (lf 827459))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810447) (lf 7526983229984559317008) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535120453701) (lf 9298077834343338311710) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742795) (lf 9372081013107238862932) (lf 7315742795) (lf 7315742795))) (node (node (lf 3556974613) (lf 3277173) (lf 3556974613) (lf 3556974613)) (node (lf 63225878454323) (lf 7822284257551779889168) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912858267791) (lf 7084360466799689891884) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153052362329948336) (lf 8781695088973470040072) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 4362330129) (lf 878304192522305566) (lf 4362330129) (lf 4362330129)) (node (lf 12282405033) (lf 7527055291976643887128) (lf 12282405033) (lf 12282405033)) (node (lf 1777863) (lf 918829989548884014) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 9002866869972572291086) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40133852274697) (lf 3227941) (lf 9445831951809099235396) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 927853686511222860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 105015911243935) (lf 6715398556030482104350) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925315) (lf 9298059838636526469184) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3457359) (lf 113810124972175) (lf 113810124972175)) (node (lf 96218744414351) (lf 6715389541134645952528) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 7084324435803647606824) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792429645) (lf 5460866824533992112136) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (node (lf 133603213598867) (lf 9298086833846011674640) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448525) (lf 9297996777246626889772) (lf 14027448525) (lf 14027448525)) (node (lf 64329148440629) (lf 9002677717688710758412) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 55528894308389) (lf 878307491728326696) (lf 55528894308389) (lf 55528894308389)) (node (lf 11585104751532957909018) (lf 6863008534118911098904) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120901657) (lf 7527136372163099492404) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 9002776801278559600660) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 70927023841345) (lf 6494019616045590200356) (lf 1335429)) (node (lf 30239724199943) (lf 107214061633582) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953493677) (lf 7822284261949826400280) (lf 12953493677) (lf 12953493677)) (node (lf 1728667) (lf 9372080995515052818484) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 3162419) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 138551552344184) (lf 130304007577771) (lf 130304007577771)) (node (lf 17248559295) (lf 7379517371482252951582) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 9371864833728054919240) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957263) (lf 3440987) (lf 5435957263) (lf 5435957263)) (node (lf 35737416622097) (lf 7084360451406527102992) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 7379562412976084877352) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 8781388844198808289288) (lf 17114718443) (lf 17114718443))) (node (node (lf 972861642219094152) (lf 918841536031588368) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1482901) (lf 9297870665461944008728) (lf 1482901) (lf 1482901)) (node (lf 1745107) (lf 9371873825534146887724) (lf 1745107) (lf 1745107)) (node (lf 8121147507) (lf 8560081960708442816524) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 8781713118765142343716) (lf 2483134469)) (node (lf 57727112241189) (lf 1135014320695902262) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356211743) (lf 927825094175735832) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353229) (lf 954863184614424630) (lf 16980353229) (lf 16980353229))) (node (node (lf 3020038157) (lf 3522875) (lf 3020038157) (lf 3020038157)) (node (lf 26941189349415) (lf 7822104113566684741648) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412634141899923931268) (lf 7600923336363444011038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 9371900864724097204300) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248256136) (lf 3195245) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11879686313) (lf 9371765723749927010320) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 6641611587432091074604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936113) (lf 7674701293364533772296) (lf 17248936113) (lf 17248936113))) (node (node (lf 4228112399) (lf 954852741401444376) (lf 4228112399) (lf 4228112399)) (node (lf 12819292339) (lf 7379472332187444281368) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406036) (lf 9371765740242601426990) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 9002677718788222386190) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 8560226092389193351210) (lf 2617319431)) (node (lf 15637815465) (lf 954868685058244672) (lf 15637815465) (lf 15637815465)) (node (lf 96114251527134608856891438) (lf 6420241643651337650206) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 876611) (lf 9371864826031473524794) (lf 876611) (lf 876611))) (node (node (lf 1171471) (lf 3375433) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 9297870661063897497616) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535120453641) (lf 9298086841542593069086) (lf 44535120453641) (lf 44535120453641)) (node (lf 8255266859) (lf 792711605313208334) (lf 8255266859) (lf 8255266859))) (node (node (lf 46732801122309) (lf 3424633) (lf 46732801122309) (lf 46732801122309)) (node (lf 92484965266054652776169490) (lf 7527172381168909221904) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 936862535504150670) (lf 810742498980167724) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852679219) (lf 6493893502061884063756) (lf 7852679219) (lf 7852679219))) (node (node (lf 4362280977) (lf 927848736225869854) (lf 4362280977) (lf 4362280977)) (node (lf 12282306713) (lf 9297942723055982067736) (lf 12282306713) (lf 12282306713)) (node (lf 2023635) (lf 9298113871936450363438) (lf 2023635) (lf 2023635)) (node (lf 114852675792889672658419804) (lf 8560226076996030562318) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 92918464454791) (lf 3162407) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 112163273244748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200551833775) (lf 7822203200455068467230) (lf 140200551833775) (lf 140200551833775)) (node (lf 8929278100447367282850) (lf 918839885153534016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 3244369) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 7527046280379342618640) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769480) (lf 7822194198753371848744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429720636300764741676) (lf 8707493781512778776584) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3691175943) (lf 3441023) (lf 3691175943) (lf 3691175943)) (node (lf 8929061900174174208146) (lf 9371900831738748370960) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858284177) (lf 7600923344060025405484) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528305913909) (lf 7010501415318493364236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88255274378863047984037892) (lf 107213658980392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325099) (lf 7600878297068635340824) (lf 12819325099) (lf 12819325099)) (node (lf 1777865) (lf 9371810779537410097204) (lf 1777865) (lf 1777865)) (node (lf 115457138711704186634616894) (lf 9002812830075578630164) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 548869) (lf 141304358985967) (lf 9002893894868871446548) (lf 548869)) (node (lf 125906229469349) (lf 918828887084392492) (lf 125906229469349) (lf 125906229469349)) (node (lf 16845856947) (lf 7084387477402337886232) (lf 16845856947) (lf 16845856947)) (node (lf 680011) (lf 7822338320538517733428) (lf 680011) (lf 680011))) (node (node (lf 110511187370117) (lf 3162411) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 113260637388878) (lf 24741897609229) (lf 24741897609229)) (node (lf 9371810785588751548574) (lf 6862999530218191224862) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047258149) (lf 9298086860234290741312) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842263877932630150) (lf 3473749) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 9371720687753653223440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 7084333443002902364200) (lf 15772262603) (lf 15772262603)) (node (lf 16980484325) (lf 7010402333927667777544) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671546515) (lf 734170311808974864) (lf 10671546515) (lf 10671546515)) (node (lf 64324987412501) (lf 6346391613663047041048) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 7527172396562072010796) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 6494001588452941152268) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597575) (lf 141304359002305) (lf 8781415881189735350308) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 954862082686615587) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1135012671697354924) (lf 7600959361861928157208) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1810525) (lf 7600923349557583544374) (lf 1810525) (lf 1810525))) (node (node (lf 5033287691) (lf 3424565) (lf 5033287691) (lf 5033287691)) (node (lf 15906218155) (lf 5829855753602429288464) (lf 15906218155) (lf 15906218155)) (node (lf 1630403) (lf 9297978755151535980574) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 9298113886230101524552) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957257) (lf 3514795) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 810727105817378832) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100344827939109294114897932) (lf 9298023796645367906344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 8560036922513145774088) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579283) (lf 1144021517400522768) (lf 10671579283) (lf 10671579283)) (node (lf 12148056213) (lf 7379454317788934766616) (lf 12148056213) (lf 12148056213)) (node (lf 64327135043605) (lf 1144008871808794668) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 9445588726642895208460) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 8560145025396877279270) (lf 10000343173)) (node (lf 57727649128485) (lf 927848738104918074) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576148527) (lf 9371900836136794882072) (lf 34638576148527) (lf 34638576148527)) (node (lf 14765719760) (lf 7527136375461634375738) (lf 14765719760) (lf 14765719760))) (node (node (lf 95117487743115) (lf 3350935) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 6346391609265000529936) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893181639) (lf 7822320294045380313118) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757368004648) (lf 9298113889528636407886) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (node (lf 11879653521) (lf 7822257235954015617040) (lf 11879653521) (lf 11879653521)) (node (lf 61028331806791) (lf 7600842279266732589100) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248919729) (lf 8560172030501967134728) (lf 17248919729) (lf 17248919729))) (node (node (lf 104464276177038) (lf 1134996726496591896) (lf 104464276177038) (lf 104464276177038)) (node (lf 16577454263) (lf 9297933715856727310360) (lf 16577454263) (lf 16577454263)) (node (lf 729111) (lf 7527136368864564609070) (lf 729111) (lf 729111)) (node (lf 8389615675) (lf 8707601871202370748430) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 9002947953457562779696) (lf 11208351879)) (node (lf 58827831894059) (lf 1135014321366990912) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200686117047) (lf 7379472335485979164702) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876163) (lf 9371900854828492554298) (lf 1876163) (lf 1876163))) (node (node (lf 81604190059559036492267526) (lf 3391821) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 7527028265980833103888) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485877828) (lf 1134993975838441502) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 950363985986175012) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816619602099) (lf 7600977371862391160848) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523156041) (lf 819749698234925100) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846348531) (lf 9002650696090946486284) (lf 16846348531) (lf 16846348531))) (node (node (lf 417827) (lf 1144001175226703902) (lf 417827) (lf 417827)) (node (lf 105565331554472) (lf 7379508360984463310872) (lf 105565331554472) (lf 105565331554472)) (node (lf 1108004269683425430) (lf 9297978767246163886132) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 14020102025498824900700) (lf 8781695092272004923406) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 155659) (lf 9445881521099734106302) (lf 9003083046053221351444) (lf 155659)) (node (lf 6641602578041397330052) (lf 1135001675037114412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9224227823600260169882) (lf 7822257240352062128152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 927840487338524724) (lf 1007643) (lf 1007643))) (node (node (lf 110512261243017) (lf 3309867) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 1144027568137027662) (lf 59926672416805) (lf 59926672416805)) (node (lf 4362592305) (lf 7600869293167915466782) (lf 4362592305) (lf 4362592305)) (node (lf 7852564549) (lf 9371900858127027437632) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3408215) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 7084333429808762830864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162635) (lf 7822230227550390878248) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 7674512142180183867400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 810727101253836816) (lf 1253401) (lf 1253401)) (node (lf 1387172460461588500) (lf 6862900447727854010392) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1712329) (lf 9298059827641410191404) (lf 1712329) (lf 1712329)) (node (lf 139104664330421) (lf 6494019602851450667020) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1335443) (lf 2105597) (lf 8707655926492527198244) (lf 1335443)) (node (lf 8486322024707362447522) (lf 837769597188259894) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 138551351476396) (lf 9371846792941266337816) (lf 138551351476396) (lf 138551351476396)) (node (lf 8389369933) (lf 9371810780636921724982) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476770955) (lf 3408183) (lf 11476770955) (lf 11476770955)) (node (lf 15906250925) (lf 6641512492847125954576) (lf 15906250925) (lf 15906250925)) (node (lf 46734143692805) (lf 7527109338470707314718) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 9372081006510169096264) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059469) (lf 3260771) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524526737) (lf 7084369458605781860368) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323533) (lf 7822338313941447966760) (lf 130306155323533) (lf 130306155323533)) (node (lf 9372022478413690945710) (lf 7674611221371986198536) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12550627467) (lf 878296495538143256) (lf 12550627467) (lf 12550627467)) (node (lf 1499191) (lf 9297915701458217795608) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 7527082325669036064814) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 8707800028486463782924) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 3440913) (lf 8707908129171172032550) (lf 11074117765)) (node (lf 11342766245) (lf 1144016570873266234) (lf 11342766245) (lf 11342766245)) (node (lf 69823216705583) (lf 6346436652957855711262) (lf 69823216705583) (lf 69823216705583)) (node (lf 843877) (lf 9371810782835944980538) (lf 843877) (lf 843877))) (node (node (lf 112711552868493) (lf 3522881) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810471) (lf 6862900443329807499280) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893165191) (lf 7600977379558972555294) (lf 13893165191) (lf 13893165191)) (node (lf 1049465172316979368) (lf 9372081009808703979598) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 32439284441139) (lf 7379562399781945344016) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 9371729710346070769708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153052362330144976) (lf 9002947931467330224136) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 532511) (lf 878300893987373086) (lf 532511) (lf 532511)) (node (lf 105015642742935) (lf 6862972505321892069400) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 9298023799943902789678) (lf 974871) (lf 974871)) (node (lf 16980599019) (lf 7674611224670521081870) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 3277089) (lf 8560226103384309628990) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 109964249989192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 105015911309487) (lf 774706005379743774) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892547) (lf 7527172407557188288576) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387271) (lf 3359055) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458762415) (lf 9371702673355143708688) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147973) (lf 6641602578033813061672) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1153025966802100286) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 133603213615283) (lf 9371864802941729341456) (lf 133603213615283) (lf 133603213615283)) (node (lf 12396576851988690042896) (lf 7379535393577343860780) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 7010429357724455305228) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 864783491727163427) (lf 1466531) (lf 1466531)) (node (lf 105565197238424) (lf 810731503863889944) (lf 105565197238424) (lf 105565197238424)) (node (lf 5973385241) (lf 9297996781644673400884) (lf 5973385241) (lf 5973385241)) (node (lf 16980549869) (lf 9445471637450629873684) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1106053) (lf 1148555360443678910) (lf 7674593222366639472676) (lf 1106053)) (node (lf 8412526040113556504708) (lf 954858789453594670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12550840493) (lf 7379562404179991855128) (lf 12550840493) (lf 12550840493)) (node (lf 2056413) (lf 9371900851529957670964) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793297612932) (lf 3211569) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 1144030864524427348) (lf 97318390292645) (lf 97318390292645)) (node (lf 1581247) (lf 9371756724247253647390) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 7822338331533634011208) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973577) (lf 3539287) (lf 1140973577) (lf 1140973577)) (node (lf 26941189365777) (lf 9297942718657935556624) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551710733) (lf 9371765736944066543656) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 6493992579054663139336) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893333) (lf 864780748316999696) (lf 10268893333) (lf 10268893333)) (node (lf 16443154611) (lf 7600770210677578252312) (lf 16443154611) (lf 16443154611)) (node (lf 696403) (lf 9371864818334892130348) (lf 696403) (lf 696403)) (node (lf 1103514964915290292) (lf 9445498654650347634700) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 872488965) (lf 3187075) (lf 8781587017975575740452) (lf 872488965)) (node (lf 1384489) (lf 100066497855542) (lf 1384489) (lf 1384489)) (node (lf 35738356244511) (lf 9298077831044803428376) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810637) (lf 9298077847537477845046) (lf 1810637) (lf 1810637))) (node (node (lf 11476885643) (lf 3391803) (lf 11476885643) (lf 11476885643)) (node (lf 15906218125) (lf 7379382255796850196496) (lf 15906218125) (lf 15906218125)) (node (lf 117111747322053) (lf 9371783745845017919518) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 9371873843126332932172) (lf 16577847527) (lf 16577847527))) (node (node (lf 936828446616682632) (lf 3228009) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460911) (lf 7822239221555506102288) (lf 12953460911) (lf 12953460911)) (node (lf 130306960629901) (lf 954855488033030184) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960177) (lf 7674638242969750470664) (lf 16040960177) (lf 16040960177))) (node (node (lf 172045) (lf 900827138058944536) (lf 172045) (lf 172045)) (node (lf 11437512784544503578646) (lf 6715389545532692463640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704470204565) (lf 6863008546213539004462) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950943320) (lf 9003074034455920082956) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 8707655929791062081578) (lf 13221798021)) (node (lf 11879653541) (lf 918841539252813888) (lf 11879653541) (lf 11879653541)) (node (lf 69823216672799) (lf 756691606870229022) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 7822338323837052616762) (lf 876647) (lf 876647))) (node (node (lf 918828891648401546) (lf 3227973) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637770711055) (lf 7600770206279531741200) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259987013) (lf 9371864810638310735902) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 1144052852273938552) (lf 7315742763) (lf 7315742763))) (node (node (lf 5704458261) (lf 3252619) (lf 5704458261) (lf 5704458261)) (node (lf 32439284424723) (lf 864770301345923088) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717199) (lf 7379508371979579588652) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153052362061512880) (lf 6051171644292049518604) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 204817) (lf 878307491057238046) (lf 204817) (lf 204817)) (node (lf 12282405017) (lf 7600842268271616311320) (lf 12282405017) (lf 12282405017)) (node (lf 2023641) (lf 9298077843139431333934) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 7674728318260832927758) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 40134926016521) (lf 3260709) (lf 8707908152260916215888) (lf 40134926016521)) (node (lf 8633913991695816810658) (lf 954875282128011340) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551866543) (lf 6862972508620426952734) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925283) (lf 9371846814931498893376) (lf 1925283) (lf 1925283))) (node (node (lf 113811198713999) (lf 3490127) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971431) (lf 6862963493724590800912) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 7379472340983537303592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 6493884492663606050824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691192343) (lf 3359103) (lf 3691192343) (lf 3691192343)) (node (lf 6863008549520194945170) (lf 9371873810140984098832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448525) (lf 9371783753541599313964) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867109) (lf 9445399575458545303564) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 55528088969221) (lf 927848736896958504) (lf 55528088969221) (lf 55528088969221)) (node (lf 11585104751532957843482) (lf 7084369463003828371480) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777877) (lf 7822284277342989189172) (lf 1777877) (lf 1777877)) (node (lf 70927023792239) (lf 8707655917696434176020) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1597573) (lf 70927023808577) (lf 7010528450110397169700) (lf 1597573)) (node (lf 56628540203047) (lf 1135002774548742190) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980123829) (lf 864774699392434200) (lf 16980123829) (lf 16980123829)) (node (lf 2056395) (lf 7084387493895012302902) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3195187) (lf 1006739467) (lf 1006739467)) (node (lf 11611234469) (lf 139648916504696) (lf 11611234469) (lf 11611234469)) (node (lf 1581233) (lf 7527091324072197799966) (lf 1581233) (lf 1581233)) (node (lf 15906676933) (lf 927851482454802504) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957193) (lf 3473755) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 7379508356586416799760) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827939109294114947140) (lf 7527136365566029725736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 6272640657369000624136) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 89619862323216) (lf 1269787) (lf 1269787)) (node (lf 2007221) (lf 9371657641756916432920) (lf 2007221) (lf 2007221)) (node (lf 1728707) (lf 954857687056285740) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 8707655913298387664908) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8560054953404329705510) (lf 4630618117)) (node (lf 26940786663433) (lf 1144014371850010678) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956087) (lf 9298086838244058185752) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 9298113876334496874550) (lf 778319) (lf 778319))) (node (node (lf 5167521805) (lf 3162431) (lf 5167521805) (lf 5167521805)) (node (lf 34637904994347) (lf 684626316250775568) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670170696942895236) (lf 7822284265248361283614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 1135019264605880396) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845489248239752) (lf 3244397) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751766673) (lf 7084387473004291375120) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 6715398563727063498796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040730801) (lf 8560145008904202862600) (lf 16040730801) (lf 16040730801))) (node (node (lf 86441664369572064459407374) (lf 954870333587488792) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12282388647) (lf 7527046284777389129752) (lf 12282388647) (lf 12282388647)) (node (lf 9003002017000365523092) (lf 7084387489496965791790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259417176) (lf 6125057700878335901710) (lf 13872528070710259417176) (lf 13872528070710259417176)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 8707908131370195288106) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 954868679756505152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96114251527134608856825886) (lf 6641602572536254922782) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 106994141370981130044981282) (lf 927843785873408058) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603766799) (lf 3408201) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 9371657637358869921808) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259986953) (lf 9371873817837565493278) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 1152999578523033614) (lf 7181262891) (lf 7181262891))) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031319406406334308386) (lf 7822320286348798918672) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071971074416656526) (lf 9297969755648862617644) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111830139851395719213236274) (lf 7674485122781442850828) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1297071879068254224) (lf 954852741804097566) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 12953493673) (lf 9371729699350954491928) (lf 12953493673) (lf 12953493673)) (node (lf 1728663) (lf 1135002771931463726) (lf 1728663) (lf 1728663)) (node (lf 14020102025499227619436) (lf 8707800029585975410702) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 110511187370119) (lf 3211559) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 1135019267223158860) (lf 1417261) (lf 1417261)) (node (lf 140200551833759) (lf 783713204634501150) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 9298077853035035983936) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3260753) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015105872015) (lf 7600833256674315042832) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443753096) (lf 774711502937882664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016824868412175078228012) (lf 6051171642093026263048) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (node (lf 8929061901273685835922) (lf 1134986279257047056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712335) (lf 7822284272944942678060) (lf 1712335) (lf 1712335)) (node (lf 68727329169461) (lf 7674584201973245181964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414891845003001860) (lf 1134999476013858856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325083) (lf 7822239225953552613400) (lf 12819325083) (lf 12819325083)) (node (lf 1777817) (lf 7822320306140008218676) (lf 1777817) (lf 1777817)) (node (lf 115457138711704186097745982) (lf 7231979442191768993812) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))))
set_option maxRecDepth 524288 in
private def p34011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c1fe892b1e7a20ec1d8887f044543061c0910304fe09647a4824f1e4a1abc86f82051e7608dc1068f3703d2013c10480531df23c3c148838702863d2c7a786e10fde09ec1fe8f3d07621e4c111875b110643041b246f38702440c13f824f1e4a437c1028f3b046e07a4373827905fa0bec7848f3d00be0ec4110887d10fe20dc41d88d3126a20e444f892b0de6085c01a804f00ae014c77c8f451e1e027c251814300291bce12c8f49049e3c9435782051e7608dc33f86a10d4e1a947a58f451e9e128c3ae86c70cbe0d943be86f3000a12d2881c27f041a3cdc0f48019015e085c77c86a105223d2a86fc20d21be093c85a50fb8dfa143428e90a71e89437e15d820d1e6e07a486f8f3d049e3c94437c2c9058e3d3478486e701660ff413e46b9929221ba2acc4a700d2156435c84d0a1bf083479b82c5049e3c92102c38103d20814787805321f6085c33290df20f9440614290ff88063cba86fc1470702437a87ec6d704d543ee1028f0f046e0e0410681e9053e3cbc127825921ee3c9485a8f49075e0ad4357907d1112222c3ad8765107620fc7a7887f125a1a0c112800d0cbe0f3636b82b31e950ad613f820d056a3cda15fcf2f1e6e42d415f83cd1e7943de797827f046e083487b8f36a1e721f44b38894a1bf0f740b44205840a3cbc14f838103d2437c331866508060df4014827aa1bf0e040f482170032006c201837d0ce609ea862c04f1df200641068f3703d20a447a587838806437a102c381041a3cdc0f482050f06254e14182851df23d2c02786a1042d1e0e1c090f3075e081412c8f4904c2083412790b51e4a08dc79b81e90f06199435086a7041243141bd8f4b1e8a143401486d70a3a09ac77c888701aa20dc0878895064d1e0e1c090f91e9e1a0c357820d1e6e07a410b801b006a013c02b837b1df23d14339875b21de128c2d390cf110e143428e88371e96254c38887d90fda1e0c3da8f50a1f307a43528765042e006c1bd420584c208dc1c0820d04fe081412782591e4a42d47a486af05663d2c36b868104d6221c41b893512761b1c84887d90ef63d3c3b28792a1e7098411b820d1e6e43cc13f90f7849e096479290b51e921abc111887f1076222415ad0ef04d63be436b82b51e9543d63f58792a1e70e04878c261046e083479b81e9049e096479290b51e921abc111887f107622248778ef9009e085c3508f4b0dae0a1413550ef81420a0c134420d85560832876c87f0a8725a4444424d849a07a416f90eb042619843318542a1d7005c00c82310cd609e2874c14306b9439e05082710db61b5c7a690e58e6e3d2a860c84111450e660f483992181438e25280570d4e12f2870c4a500ae1a9c25f50df8dc209ea86ec967110d436e111835f21b321fc4b4889e8a8708c401082788a7b150c30a853ca1ab255c46b42578eca0df2106c25703d2434c7a290d5041a435e1cd8210841b014c787804f1df200d400d8019094607a433186650cfe1a6c35086a5041a3d247a58f4f0a3a169c25a88d311ae20dc41f887d110e24a449f90d71e5e079436b80a1051609bc37f83f10fb210b286bc27905760b9417182df1e9a3c2479286d30d5a017c0f1865f04521d741d7837b1e75435612b81e90736083a869c1e900ae1a9c10950d1927e43264ab887499f31a340208200940b356450283831e3233e410b82111e6e09641278a031e9133e667c8f0f04ae084410786630d4a00647a7827b070e100c79d4cf980a6095c1074a0781660c443608a05042e198c350827905fa1d4a501d0c91e4a1b04188824119f20e6c6ac86af0576280c5028a07003600d402780570412014c77c90bd1e8a3c3c34290cf1e5e0bf43a987570dc21fb438850cf8142433441b887d110e088c13483af069e0fc41bb8f3aa19b234c865c15b096943267928a050622351485a90c7858e0b247848f4d01661b9c13c50c58cfe1a847a586d704d6430e37e888712ce24ea860c3fb217f0ddc1bc801b0cca085a85ecef906223c2409c811315f942ee31a85f70c8d42e60f2805f059a0892431c97910c53d0635184b89e671a7c3f9410b8c4214ea084c1090042042a796cb2716f21dfc5bf4f2b9e8e3d4c28e8efa9e47017435782249e3f06f45634f0d9e1a3c7c79582c51e593c367868f23057e3c82786c2cb057a3cd2781cf411e063c341688f329e070b741698f029e833cb478382d51e8142de4ae895f119925862ce85bd0b761dbc25587c109da2584471c94d11c542d67928f37057a3cba859c5fd0b22191a858c59d0bee179a857c24104723c6a856c4f309de179a3b3c5e70c4a1d9c33e87d50f6542ae0d48032a1531324265823489ff1abc11344f989fe175427c50a7894a16dc35184c0a14b0aec06f90a48dc71b943718624a14b2e240718b96a14725bc48150a1920a257c42e509f8a06148284ec579098e158284dc4c70af2157284cc7d71025425e2c286370c894256373827ca1271ec424448fb90d6249c4c048d583460fd205bc409016e09ea2b9c4e1096215cc46a896911f5424636b86fa8e1f0c0c11a47058e0a1c3c33e508f8356070a846c43321170d3c1db508982ee05640ca5087869e0e32515ca2d145619f2842c5f50f75420e0ce808907cd180e2cb85c30c0616b2840c0ad0162189283fc6770cc6014c10b507d828e0dea83dc1e103f9) (ReplayFast.packedGroup 6 0x194c32d875d1e1e002c7a78053075a089c352821710fa0a8c15088371e963be449d90fa801b081412c8f49049e3c9435781e3046e083479b889f107621fc0068f3d058a0ec4111400d840a08dc1278f2504b23d24357889f107621fc17c820d1e6e07a44378205046e093c79282591e921abc44f883b10fe0be401f800d1e9e0e8c1fe8daa801b08141278f25113e20ec43f81e3046e09647a486af044a017c78480b3001a0be44518841125e07a4341875d0cbe1b4414f827885f3078c15d8223044a0ec402f8f3d05f23c220f3c205046e00fc1068f3703d209fc46b86630d361a843528f491e963d3c14882851df23cbc057827904f60aec1f8910107fa3cec79e81e70eba093c79286af0762436a46bc27f03d2235c77c804f0a611fa63f887e92101280e08d8f08926714d426048d784fe215e42b81b71e1d215e0f48053074e085a298c39b042d14a629885290c4908160f4820504fe435c102820d1e6e1a847a582911df21bce1cd86f2908f211c42b480b90161212347c2ff1e111a1625284c084af01b42f342058736095c7a7803f21823d1434786850d423d2c3798ef90a7a14746ac829f1e5e081410546f383d2013c158820e84171b5c0f280a10a3a082a342c2571e9e43047a2868f094607a41088215053e0ac4159803500a63cbc1028ef91e963c3c0f280a10dae14742d3826d096a221c4b388d284af07a4352825707520a7c108438780ce08c21aac969112d0afe35281e9057d095e35281e904ae0afe1d1821084af3cbc1598f4b0dae08140f283a90562430477c8f4501421474345820ba18609b2102cf2f041a3cdc85a82c1040a019c78442059e5e083479b81e9057642d416182310d763d3201fc25706aa09fc01f8f4f05661bca01fc38104ae07a401f821500a63c3c0278ef9006a006c1aa827f21823d1425190c5040a0fc4106868f070e3cec1bb829f05660afc7978f4b1266028428e826d21ba433201fc35521be0d5413f82570d42432c797820d1e961a947a78933041619fc330838121823d1425190c503d200fc050851d0dfa24ec49f8837107e221c46b826d096a0aec85a85a50b4e08c4787802302e10d5612b8381041a3cdc0f48211041e1a840278f4b21de280a12bd0ed046e431410283f10702083479b81e9049e09647928f490d5e0d543528217003600d4027805700a6095c77c8f451e1e3cec2518685140a3cbc85a83f305063cf486784970a3a109c3f78f4a940b07a4862820507e20e0435282170036095c79d80531e1e013c77c80570032083479b827b0dc23d2c1488a0486ab3d3c1aa90bf1e750d5612c8f490d06093c79286af21da08dc8628205070208340f48355069e0e1c7878053042e1a843538f4b1e8a128c83f8f2f216a1b5c111865f10fe25a4495507f870241fc02990c5040a0fc40f4827b015e440c4a950bfa1da431410283f1070242fc1c090ed218a08141f883d9084942fe0f490bea1db08dc862820507e20e0410681e904fe0a7c79791051e76093c12c8f25216a3d2435782b105663be47a580a10dae1a04876826d075e221c1bc88370eca24d449d8f4f0d8e1dec8485105853e3cbc13f90c5040a0d3c15882b31df23d2c05086d721d943de26984bea1db3cbc11b820d049e096479290b51e921abc11190ed04d943c64b3887ca18b078c792824f03ca3cbc1c081e9218a432c35082a3042143160f38f3b03ca3cbc0f4827f218a083a865c29f140508161c0820d1e6e07a410290cb04fe084410786a1009e3d2c877c2911df1432e1c0820503d2432c35082b30421432e10286f31e9e280c14f8f2f12663d2c344838121823d1486590df85623be2865c0a10a3a430c13750c183d2015c3538214a17b1a24251803f0a3a12d43bf86fe94071bcc7a78f4b0702083479b81e921a608441078f450cc21a6c00b804f00a63d2477c853d1e1e147485e838714061d4c79d83bf0e1d24ce7a58381041a3cdc0f486d10da61b5c7a68f2f053e434c1078f450032013c13c8ef90a7a0bf428e90bc8de73d2c1c081e90d4a084410a8035009e015c0298ef91e8a3c3c37986d7053e3cba379cf4b0d16147425186fd127e20fc46b90ca84130d940058220840b082414f8204856b24ec37e420584121bcc12c8f49049e3c9435790df040a3cec11b8f2f21ee0ad41a88889107621fc112800d21823d2c3408932a1830acc104c6f304b23d241278f250d5e437c1028f3b046e0e041068f3703d2430400c801b006a013c02b820900a63be47a28f0f09461a141c38f4f220a3cbc87890ef219e0d44445850d0a3a20fc7a5892d0fde197c3688710a20b050c7a2868509461abc50286e10fde09ec38883fd0a1a3cf41d8822310fa21fc41b883b11a6227c25a83650b4a1d6c3cb4a059e8a3be47a5853d0a3a2812860c6f304b23d241278f250d5e437c1028f3b046e0e041068f3703d2085c331867f0d421a9c3528f4b1e8a3d3c251875d12663cbc4a980af04f603441fe810f1e7a0c9c1d888990446281e41f888092a707a410b86a71e8a1a847a5820d1e6e3be429e851d140e42f2499d0fd0dae2244422c65f108a24ca379c381041a3cdc0f4827f0de6254c79746f384fe09647a4824f1e4a1abc86f82051e7608dc1c081e922061bcc7a690c1042e198c33f86a10d4e1a9413d8f4b1e8a3d3c36984a30eba)) (q (ReplayFast.packedGroup 6 0xac66fe88110fda10a212cc2a704f5083636b86d31e5e0bf47a6420b801a3c640f083af077e3c9411c822283cf02840068f19007a3cf40f0887103ce09b413486510dae0fc41f9907b04023d2c79d823707020abc0f78f37048e08e47a48f250d6a0efc119802306ed079e438800d1e3200f40f0888b107e22840f38f25041608040fc868d0d0e08e412c8f4a8417222c41f88a103ce3c94444883b10fe24ec469887104c2003478c803d01763cf476c8381041a3d2c15c86d70d1a41ec11b823d1e92127c1058f4f070a0e2485e8f3b1e1e3d1434c83e707de0f041e1819b053f42b42f386b30d9d082e792800d1e3221c401e868d20f608f47a48237070224ec34b83e707de061414f8f3b07a20e0c3d68f0f04161e5c2db8f44853f1a5c3b287930fb24242106c381001a3c640f0820d1e9e1a7414f907b0c9e088c1d783b11e7607bc3b2879308360de214fc00d1e3208e411e82599e6e093e3a18f48841b003478c869120f608e41578f3683cf21c4130800d1e3200f405d8f3d03d6079c7a486b5041a3cec127825920f608dc1c0800d053e0ae41df849f07cd0a7e35a81eb077e0abc117823300ce1cc418542598702003478c867f0d1a1a443498f4b1e9e3d143b284a50e0a1e4a127c6b503d6003478c81e1040219fc34686910d263d2c7a78f450eca1294113c7030cf908360f38f490d6a07ac438800d1e3200f40f083f3041a08040fc86530d1a1a44349823706be0d8c7a58f4f1e8a0ebc0a182331e1e005c38690a6841b079c7a486b51276234c0068f1907020e0c1c28f0f1e9e095434b86cf09a608347a2804f0b6e1c343cc8f4b0fb21b5c34686fa841b003478c803d09461a4c10584b31e961694103c7ef0f31079e49d8871001a3c6401e81e10d0e41ec1008237048e3cdc157849f03ce3d2a102c04f1e89079e36b83810dfa082c2868f45009e3cec1df83e6809f003478c8383070a3c3c7a78055214d0036102824f0019004613680110cbd00fe0d781ad00650036102823703ce00347978f25041a42d412c8f490d5e00fc1518837112a3cdc103804f0649081e102823703ce00347978f25041a42d412c8f490d5e00fc1518837127624d415982b11e963be4340820b0d921bf47a284d30a1a438a027c207009e0ef41cc404f841a3cdc2478f3c807f081c1c9800d041a42d479781e7007e3cdc36b86db1e963d341138d3d009e3cf414f8d5509221ccc7a8429f807e081c1c9822703ce081412c8f4907b212846ae90f91ea21ed47a74227801a0f3479742079e4a081412c8f490d5e003410690b51e5e079411b8f3b044e222441d887f0446089485c83b100123c2479e82070db63d341828835053d081e79d8205046e003410690b5044e221c41b889503ce3cdc10383270246437a103c00d041a42d414f8f25040a08dc0068f2f03ca083485a82591e921abc1138889107621fc11183b11e7a42e4784822500b225144438837112a081c0f38f37060a3d3419283270e3612340878545020a11d41cd8424844f3c9410282591e921abc006820d216a3cbc0f38237007e089c1d083f107e63cf41cd84970849013e0068f2f03d21b5c36d8f4b1e9a1a8402743a183ca09ac134865b0012003c11290d906c5089e0068f2f10de028486f404f842e0c1402782268547079443e8887044a002413642078546081c79d884100520064006820d216a3c9479781e5040a08dc0f4825907263d2410b86af0cca088c1d7837a8547081c79d8841013a0064006820d216a3cbc0f281e703d221fc41d888904da1b5c7a586a10726085a103c841013a0064006820d216a3cbc0f281e703d2081c43f883b111209b436b8f4b0d4214c2103c09d054621041038019001a083485a8f251e5e07940f38205046e00fc79b81e90446089485c83af0762002c7848f3d01f20c147a686db04da221c444888b106e20ec41f8895128a22841928719091a1fd424383f106c60e843ae82170d4a3d3a46bc97912b121be0068f2f03ca079c1e6826c90af222c50390b885473c941518204840f081c420c09d106b081412c8f49001a083485a8f2f03ca079c11b8f3705620acc77c8f4b0dae1a041368887106e225449d8327017e1bf21d1c6db1e990a8e35782591e91081e106800d216a081c78481e7041a3cdc08d813d15e10a8641a8014840f02ac77c820503ce00fc69e820710ad0a7e0f3803f073634f2113cef903ce00fc1068f371e1204e40898af2801b0a7c11386e7073600341f8820504b23d240f381e904f600640578952844f0e6c1028259041a00341f881e9044e1d4c35086e1042e006413d422785462102006c205044e0964106800d05461d4a006c00d1e760e4c0f3803f0745089e0068f3b072608141278f2503ce00fc437822705420e8e2018d5285433c2401f820d1e6e0a841398ef90272044c58d4227844e0a841d1486f8dce0e4c102824f1e4a00fc1068f3703d202cc17e8279212a0a842068ef91e7a0b1409f812316112106106820504b21d4a1d1cef9007e083479b8f090272044c1638b08844f079c01f820d1e6e07a48638d3c801b00341d08205049e3c9411383b11e7a0a7c42043a1840a093c79281e3007e0e8c1d08f4f1e1e1d740a183629083079c01f83fd1aa5089e006820504b23d241278f250d5e078c0f38237007e07a41af90e906ba) (ReplayFast.packedGroup 6 0xdfe797814907e200440068f1903c20fec79e87430e8e1cdc7a48f511e9a03643fc86ad0db60b4c77c8719050e252c13588c71121052e0a4800d1e323b64014801b02960dfc13f8403080e3cbc14382891df23d2c06c840d8a5a14dc312437f801a3c640a38f0f008205241b6802307e200440f781e10742100c1fd849f1e5e3cf414f82b307123d3c1bb8f4b21fa0de6445895710ea07f411b83e686ef127c15783758fde10ba159c00d1e320784100887112ce221c87e826b04d23d2c36d80a5055e3d3478482f11a790a7e15d82cb1e4a09441164149802207bc0068f1903c20e44159829f06f20ddc33286790eb61d9400d81471e9e3c3c34880410712080443a887712ae252449f8955093e10942148299055e1f647978f4b0f0a1b5c2d285a70dfe05247a2436f84a208ca14fc2b3072200440068f1903c20ef41df8f3d1e4a127c21282ad05320abc77c8f2f1e960b2c0f3c6d70142079c86e826c84bb09741f787930f2e18ec2fd829f0b750b6639d87430e963d347a58f510d621b4c16c87f90e310b160c783e885670e44008820b84fe127c21241498a1a1302008c1ef001a3c640f08ed91e6e004411b8239048e3c947a483bf0d6a08cc010802300d605241bb837f07020e541cb86650ce61da47878f4f07320104348820110f21b3c49284d3215a23647a284a30b4e12ca0a4cf37001a3c6400882391e4a08dc1df81ef048e3d2435a823300d601b40118ed9081a19943b4836f0bce0fac30086ce80233cdc0f7800d1e32078410583bf02920fc416282bb0d663cbc14082b3090e08cc12a83910742101c7a485310cf21d6c1ba87651e9e16cc4388967110e24a412c8011014a3d341818f088b67003478c81e11db207ec0fe8389006a010c01e8f0f00663d1477c90810b6605c2298c00d1e320a0415d81ef03c241f42988f0f1e9a010418181fd1e1221c40528967110e09a2243c00d1e3219b435d86b51e9a3d24343853085670fc476c8017004601b40358067090e3c243b4876506de179c1598f4e8d67100c0a442c587e20efc0f7800d1e320b14243822d046a095435d8f491e9a1a1c87f853183de003478c81e105020b0c36d826b1116255c43a81fb03fa0e04020907d1e1d121e1df81ef004610361c8837a8593029412c42c587e20efc0f78ed90cda0dd43b4876506de08d47a7801700da01ac03385e71e1243fc159c00d1e321a440f082c105020294134888b12ae21d40fd83891e1e066c0b4414984160efc0f78149056619b41628234856707bc1df82b28293082c1df81ef05920524162c02305890b2610583bf03de19b4159c39106f1052679b820b077e0acc0f7800d1e32078411982551e921a1c1648f2f05020e441bc83770eb61d940a58149028e3d3c7878041071207e4438887312ce25a44438929112e00447a6830106063cf40e48f09014a0964192843708663212008c6db0d5a0042164c20b05920efc17b81ef07220de4339827b054e1d4a164c3bf03de00a4162c39106ed0ace0f782bb0566008401482350cda0dfa159c2bb03de0b1411a802300ce0dfc784867305820aca162c2bb0cd61aec13e8f4d05863cba105cf3703de3c9410582bb058e42d416482c51e123d3479e80b30dce103413e420b9e4a3cdc0f7800d1e32078476c820b12ce21c41c88487074207f401a80010006010c020803d1e8a3c3c77c84a5028e05a40b8819b032e16cc29886650ed61da484085e70066132c03484bd0a56189420281b106ee0ef40e34531828e07bc0068f1903c241f41be83af07e2100c1108f2f10fe150c13443a18722003478c86911e9e1d941d0448783de003478c827f051a0a041478ef91e5e3d2c05787828743003478c867f0d1a3d2c3f78792841b1a740068f19006a010c020803d1e8a3c3c77c84a50b6e24ca105cf251e6e082c1c8820c86173d2c7a686d30df5082e443887d03de003478c81e1075e082c11086570d62002402f8f4d1e120c2c1368f2f0dce0bf4059840304f90c2e0f7800d1e3209fc14682811df23cbc057840305fa09d2106cf251e6e07bc0068f19041a0ddc185800d1e320fc40f090ff0563221c43e826b04d2195c0048224841b221c7928f3703de003478c81e10052006c018814b0292051c7878041041a0ac41bc86650ce61d6c3b28f4f0d220e240ff887510ee255c4a4893f12aa0e641d0827b054e3d2c24387850fb21f6c7a884a10851121e0068f190d2216942d38f4509820f3628686fc8743003478c81e10712221c43e8f371e5e0a8c135826d0d62002405080a51e9a088477c8f090742003478c804103c20e2434881ff10ea255c49f887312d2225c15b8f4b064a424424684330fb63cf47a8830510150e8669e83051e7a11240e18c5e8733003478c827f050209ec79742b1801a3c64158830b850243fa158c3f1001a3c640f0826b21fd08360068f19110e21f47928f3703c2195c11182250012017c784820d07e243fc12cc1e1050209a2106c6d1001a3c640a38f0f0292052c0148f3703de0de43b587690eca3d3c1c4820d1e960ac412f8d051a16096479786db1e9a0c1479e844903863142106c6d10dae0834159c27d1e5d0ac60068f1907121b44158827d1e5e1b6c3988f4c8563003478c81e10da2096479786db05023d3413483051e7a10cc224844b0562128440881c3192d))) (q (q (ReplayFast.packedGroup 6 0x25040a08f4b06160ac47a78755093a0b2e1f38381074a33e478742b180223cec0068f1903c20e143ed8cf91ea23c3c24e8269873a0f9a0a0c0111e76003478c81e11db205047a783850402010c020803d1e8a3c3c77c8535092e0e740fbc2b7061d05061e2800d1e32078410682010702125c1f340c5914220f40cb823700223cec0068f1903c2194c34881f51e9e0314787814306c20ebc24b839f07cd03160068f190d223d3c3468f4b0d263d140cb81f70caa194415d81e100aa16dc853850d0a6a3be4050826d111e249442480c504d23cdc17382ed1e4a3c2402f8015074a05040b84269832e003478c823902261a3c792419780223cec0068f1903c2065c79282e705e60c0417f8f371e5e3d3478482810db60b64445889112ae231c43a894103f20e041c183851e1e3d3c102867f0d261a34103cf451e9616dc103420580223cec0068f1903f20e147a783831e1e07840fe8035008608347a28f4b079a429a0cbc2bb00223cec0068f1903c2081479782cb1e961a3436b828904d20e041c183851e1e3d3c0cb834f0002255c445826d000600240fe836f044100060f08875110207f40008220832f003478c82890d1a078476c90fd0562222c4b3895710e222040fe80350002010c01e822504423d1477c86ab0d5e0ebc25286a30b6e429c2998f49097e05cc295817109e613bc0cb802f028a1d9a165c2051e5e0aec0068f1903c20b2c1f882fb05023cdc17682ef1e123d3405286db0d62215c13842fb859610041ff83f1040a3cbc15d80111e76003478c81e104d20ac41c1838512ce3c3c7a7887106ee08340fe42cb80223cec0068f1905f609a41c083851e9e1fbc24b842884d30814797800d1e3207e416588711e12259c18282691e990bee1028f2f00223cec0068f1903c209fc1408f3705da0bbc24c8f091e9a1b6c35890b910fa21fc4b3896910e224ac17d83971e9e1a443ae81ff000f001c32f43978fde10aa17dc0111e76003478c8381070a109c17cc7ef1e9d08160088f3b001a3c640f682e105f63cdc7a686b105f221f44b3893b10e20814146828f1df23d2c1fe8388840b3d340088f3b001a3c640f081f907020e147a783fd092e0e547a5868d0da61bf40fe850d008608121cac2a70fde109a0fcc00d1e3207840fc81fb006a010c020803d0d1a1a447a28f0f1df23d2c7a78535214d0e2637080af055209ea1bfc30314050d561aa887286f71fbc34e871086ef003478c8ed906ed036e17783a3001a3c640f082bb05da09b40528f0881af035c00c80da829312340a443778d261a347a28f4b00aa14a485343738fb210a21b8c6a30f2509a636d826886cf3d3478482d98db60b54052826c8597017c16681e105960894327865703f6130415142cb83c221f443f896712d221c444481fb0ca20a8a0f3c27f001a3c640f082af055a3d2c0f38ef88567075c57542a3814a0b341364269859e1ac4151425d8c6a16f20cdc6570451052e85d8794829306f422d401182960efc79283bd1e7a05241b8837307860f041b383f1002207bc0068f1903c23b641d08403080e101424f8f2f0596066c1348f4b0dae43f4445889112ae231c43a894105663be415682d904ba013421780d902e218ec840425d801a3c640f08ed91e1e010467c838903fa3d3c11e8f490d2e097216cc2ad0a1a1bfc3ec842e8567003478c81e11e7a3c9416590fd111225a44a2888b12ae21d401e81fd047a0b647a44269893e003478c81e11db20abc15983771df200f41bf82691116255c43a81fd06f308f41274377881a0c3a159c00d1e323c3c1bb80411e9e0e24159419b82960ef479e814908063cbc008849f080a101c1b3800d1e323b6413f848705123be47a5840d061e3c3c1bb8f4f0712066c06c80511e8a169c21787f10fda16fc7a884931bed0c3e02680d903371fa4217414b8292003478c830f1e96052c14490fe82970c3c7a5800d1e32052c1cb8f4f0d2205241f8801103c2066c77c803d0722100c24f8f2f0dae02841bc826e83370044156819a853f12341f3419b8296052400881ef001a3c6476c819b006a010c0208f451e1e0e5483e876b072a101424f842f02e218ec312908107f5066e0a583971e9e00440f7800d1e323b64296829f07020e241bd8f0f0ed6127c026817102d210bc0cd863b0c4a42042dc83fb8a56036214fc00d1e32052c1cb8f4f0d2205240f0820121fe21c44b38887061e3d2c0068f1902920fc400881ef03c243f414f83fb1e7914b6202814889834374438430f82921304202830e872f07bc1cb876506f50a7e16882cb053e3c240338f248983101c0a4430f80220c3c1c8849f055e1c2c2174487801a3c6414390fe86ff0274050809f1e5e3c2414e86e105c609e2187c011055e0524201830e86df43c4438430f8296052400881ef001a3c6476c8f2f061e005c00c836f050e3be41c883fb00a201341bd8f3d1e8a3c3c33286730eca0a7c3888f4f0fe20e242d380d70b7e0ce46d8436f861e005c797814b029200440f7800d1e320e441fd837b1e7a199433686730ed20a7c1b787111e4a1fb43a187371ea2203c7a48f4d0ff208f46a783351a050c3e797814b029200440f7800d1e323b641bf802107220fec1bd8f3d0cca19b43398769053e0dbc38887f10fda1fa439b86251ea2203c77c8f4d016a1fe4143830f1a9d) (ReplayFast.packedGroup 6 0x3478c84a11ea206f404e889512ce221c45f845f08b61fe41d88f4d1e4a0bdc1648f2e813b004c79b82bb065101660098f37000e3cf40088f3b001a3c641f98f2f013a0bdc17a8f0902823be409c828d0226052c11b82471e921ad40cd805909421d5202cc0071e7a004479d83f31e5e027417b8f4d05ea004c0a081391e6e003478c8ef9051a3c24089814b046e091c7a486b503363d2c369868d007a0fc415d81e100b20ca444c889712ae25a443a893d04021bec1c0837280b3003478c8007013a3cf40088f3b07e63cbc17a8013028204e479b8ef9051a3c24089814b046e091c7a486b503363d2c346809f007a0bdc0f682bb03c210dc21c81f504660f9c02c838101ce0804864884a83eb3d2c35a8ef91db20f241e582051e8a14f428e8ad503ea2dba102c699215a1b3a0fac81703cf188c0e4419b9e123cf40088f3b07e63cbc0f683f10dc20a9c05b827b004208cc1e481c91e3d052e0098f37000e3cf40088f3b07e63cbc04e82f51e12050477c8113001a3c6401e828d027207840a581fd0d1a1a1c7a58f49054e0954570414b80263cdc0038f3d00223cec1f98f2f013a0bd478481411df2044c0068f19051a0aec4398969112e0c9a0a0c0071e7a004479d83f31e5e027417a81ed07e2004c79b800d1e320e240628f4b0da21a34147814110ea255c49f86fd0a1a0a9409e80d68283004c79b800d1e32001c79e80111e760fcc79781ed07e20e247a5828f0d1a03143398663054a02bc04e82f505ee07840a08201006a04f40684141801a3c640088f3b07020e147a790f50ea902760038f3d00223cec1f98f2f03da0fc40098f370576003478c81e11e4a0ec411c809d1e120bf47a686b1044621f44b3893b10e2050477c8389018a3d2c368868d051e08120a0c00d1e3208e40088f3b03c20a3401e81f903fa0e041c183850cfe1a4c3468f0f040e3d3a04ec0131e6e003478c8f250472004479d80071e7a0ec41f98f2f07e20aec0f080dd00be0c3411086e710fa21fc4b3896910e220e404e81f906a6031477c803d013e07f432a8014818b07b405782a504f502760f6800d1e320a341cc80af1df1004e0038f3d0576004479d800d1e32078404e8f4f070a1a443ae801307e20fcc79782e305be0b947848f251e9a017c1d886b1045221f443f896712d221c444f8361000a050c1008f0f073a082a009c0111e7602747a7875d001a3c643488385057607840a08f2f018a3c9417582e902963d3478480a504e2222c4ab8875114224b41b180050026080432f82890d5a079a062c1411e5e004479d809d1e9e1d740068f19070a001c79e82bb03c20ec41af88a31292220c446819b1e120bc47a686db0d6203120cdc0a500be066c138414180223cec04e8f4f0eba003478c8385000e3cf415d81e105c60b7c1728f091e4a3d341d8805f0d620d7c86c8228813b003478c809d02821a3434381e7849e3d2a0a4c6530c9e078444088a1044607d41af409d8cae02747a682af21c902760088f3b000e3cf40a58f250762195c32e86d10576003478c81e10db61b4c7978f4b03da0b8c14e820d1e12017c114887f12d220e40a483f104f6027400a8143066e3c3c1d5839482930aec0068f1903c2052c792865700223cec0038f3d07621b6c79782e31e12017c114888112ae230c43f8969113e1b4c7a5829d0cb60d7c0a4838106e9052e16f82eb07463cba0a0c0071e7a0aec0088f3b001a3c640f0814102960ebc1d88f2505be0bac17482511e5e3d3478483f30d5a02947a4827111161d0c4ab8f4b066e21d414482b08297052c7a682eb1e4a1abc39d8f48829719640038f3d0576004479d800d1e32078435886ad1e4a3d2416f82e904a63cbc78483f3014a09c4445888912ae25a445088c106be05241c081e707ce1d0c1e48f4b0e960a247a881c7037a124c632414182823d2c157814b1e990abe0038f3d0576004479d800d1e32078417282eb05e23cbc7928f0905960ec402f888b140e08a20a5c1411e96001c79e82bb00223cec0068f1903c20abc4b4888905963cbc17182df1e123c9402f83b1045222044ab894702950b660f0835d000a0802165c1e107e60a2487e42af800e3cf415d894502970abc3f5839f059619940a542cb873e065e85d87988283001c79e82bb00223cec0068f1903c21d0c7a481411e5e0fcc0cb8f2505d60ba47a68f09014a09c44448969128a001c79e82bb0e8e0abe38c87f91ea1065e0038f3d00223cec3a18f49041a0abc0a08f2f07e60aec0068f1903c20ec411e822310fa21fc4b3896910e222240ff90e704e20e0c77c809d014a3c3c784804d025a03420a0c0071e7a0aec0088f3b001a3c640f082e305be0b947848f251e9a017c1d8823d0e8e13fc7a888810ff2255c4a3871881b70e043c940c5845200241384007801a3c640cb80c51e5e001c14082891e6e3d2c17383791e4903160cb800d1e320b841798f3704723c92003c197001a3c640f0800712ae222c06d8f3704723c9418082ff06cd001e0cb82370576004479d800d1e32078443a8881125a03140a082e705da0bbc7928f091e9a017c36d86b10452126c1d780071e9e0ac41f38f4b07020834100400783c20e143ae800704010ac60068f1903c20b2a0a0c0c510ea065c11b800d1e32078479b82391e4a0f1418082ff1e9a3c2416c8891118e)) (q (ReplayFast.packedGroup 6 0x19f212ac5a10fa61db2129c59d0b7909462ce85b8849f13142a842298902026e39488148133026400b809a844718442a6891b12de23c2110c7c70fc1083638e87210cf9082e2328209831a070a103c1a901d60702102c97912ed080632087a7087e1ff20fec6410f4e115c3fe41f98f4e10fc08941f592de25b20cdc971028216b20cbc9050fc2257c4b8414b89da0526481814392de237a0a0c95f1209046e238818d211d044e32087c5103a00443fe80e792da02de4b7897a813f240c4b78852813b1dbc3f04059924e21aa021c96f10b5004e4bc88c880232074007c7c50fc100360c0908e801706a40e140078d7e1af42f340058fae000e3d888108003004479d800d1e32078476c80131e6e0164000827f05020a3c1468f2f1e963be40f686e1071202bc05b840b081a000c78780410706050c002800703fe21c44b3889d06c61d741bd8f4e800f3b640098f37001a3c64000828f1e960a04797827f03da1b8405b828d1df20e24205840d0cfe1a4417c8710800b004c79b800d1e3200041478f4b048e3d2439880131e6e003478c8001051e3d2c1238f4904fe3b641408f2f03da1b8405b828d1df20e24205840d0d2a1d047a887110832105418f80111e7602bc0018f0f0706001c79e8f4d21321fe46fe4003809a0362000c05900263cdc15d80111e76003478c81e1013a00040058f2500063d2412381f910e2259c443889d00860d8c00782590009010e00080131e6e003478c80031e92091c0fc887512ae24fc4398969112e21c44b38943113a221c0058f2500b2001c79e82bb00223cec0f0865b0cb209ac79782f71e9a1c64192843f21d2010c787404f874a1e4a021c00100163c9404e810f00b2004c79b82bb001a3c640f0826b1e5e0bd478481131df2013405780d101a60aa42868f4b0d1a1bf2002cf2f05ea280a001c0111e76000c7a7875d001a3c64348800100163c9412a86b503d6027402c80131e6e013c12a86b500223cec0068f1903c23b641d783c907960d7c10288a31e8a2524021809e800700040058f2504aa1ad402c80131e6e0aec0088f3b001a3c640f08ed9073e000c1f383af07920f2c1028f450d26010c10080e710e2003c0a189671e1e221c0a0814904b21d5417b8f2e800700040058f2503d602740098f37000e3cf42508f510246046c77c8f090606019c7a6875504661fe415b83cb102a3582000c09d00263cdc0008f2503d600141d780030d6a0954027c23300ce280a001c00d1e320274087805900263cdc0038f3d057607847a482470d0e013c7a88197113222544ab896710ea221c0fe8035000600f412c8ef91e5e0a9405780d0809f003478c8f490d0e004c79b824700223cec1c28f4f07063c3c1c0809d03c21fac250814b1e8a010c0fe812310ea3be44ab804f056e10ba002c0011e4a004479d800d1e320e147a783831e1e0e0402c80131e6e0aec0f08005041a1fbc34e81491e92091c34381fd10e221e44b38925110e227446c814b0f261e647a286730eb616942518365096a003c28682590e220a9c797419789220c920a4c69d0fde083402c80131e6e001c79e82bb001a3c6435a825502821b3c0a587991ea21cc42698f450b4a12447a684a30d261fe4259845d11b6231c462400580023c940088f3b001a3c641c28f4f070202740098f37000a05041bf875482831fac0a04005801a3c647a5868d00223cec1c28f4f07063c3c02c80131e6e07847a48247009e255c43a88a1126e07f401a800500860d947a28659094a1a8c2db90f70d91013e0098f4b001a3c640008f2500223cec0038f3d0576222c1658f2f05ee1d4a000c0111e76003478c83851e9e01640098f37000e3cf415d81e1076208e40a48f490d0e1abc000822312ae21f443f893f12ce25a4438889f03fa0014021820d06ca3d147a5865b079a013a0a4c0111e76001c79e83b1001a3c641c28f4f07063c3c1c0809d021e004c79b82bb1db21a5c0a48f510922065c7a587ef0f321e4c2da876302463be415b804d210203420cbc2390d1a00041928957113105260088f3b001a3c641c28f4f0d2e004c79b8239000e3cf41d883831e1e0e0402c82bb03c21fac87a814b0eb63d14349804303fa21c44b3887d113a082204ec0131e6e001c79e848f013904e6139842e8017004c79b800d1e3208e40088f3b000e3cf41d88059057607840fc887112ce21f444e822100160d72073c6b500223cec0068f1903c23b641d783c907960d7410288a31e8a2524349809f90ee080204ec05900263cdc0038f3d0576004479d800d1e32078404e8f09013e3c9418182f51e9a3cbc36d826b111225a444b8328813f0ec411c83231132255c0a48000813b004c79b80071e7a0aec0088f3b001a3c640f0809d1e4a0ec411c805f064643cc110409d813e004c79b80111e76003478c81e1013a3d4409c895710ea039c1c08383070a3c3c7a787eb02963d14349804303fa091c0a08f4882971a8c2db879882831a5c0cb413980263cdc15d88990651039e02c80131e6e004479d800d1e32078443a88a103f2091c7a480e703f208dc0088f3b001a3c643a08f4b0d1a0ac41d782d8813b01640098f37000e3cf415d800d1e32027444a8967110e22fc1648f2f05ee3d343fc81bd08bd039e7a786910eba08040028362813f01640098f37000e3cf415d80111e76) (ReplayFast.packedGroup 6 0x1eac12a424d852e0932420c5fd212d20fe0bf819c907b03cc41dc1ab08ea071241cc3790f7520de23f83b08f0f1e2c3c3820c906b1f2c32747018e020dca413c4ab09ed066e3bf819a901f25cc49388ea8337165c319819a8fd314d44b94143898a427c274814311cd066e3f0815b03351cde0a484e68caf19646c1824f1b021fa45dd86570e6e17dc6bf47378e6e17f46bc473780f21b1440746578e6e20a440586591b061cdc414824f1b021fa45dd8d7900f21b144078d7f0c6a19142ca8656901f17d40ab83c10fe2240c2e7896f10a60652405c58f0c991fc62fa877907821fb61cc87bc81d703ac0768032878317d431983c08fd317fc3f445858c6e161432347e98e6e360432c8d830c66093c41486490c6a18dc6bf8d7b0b2e1fa46b681a30f8e19342ca857f0b1e2be46be8d790c7e140c275861111ba25e448c47e98e6e20a4326859515f2073424d8c648f9f164c045819d0bc613f23c1c7a30f751cde6c08d850f3e19646c1881b0e6e2eec22e87831afd1e1620287e08f07075c85d876b8b2a2be239bcd811b0a1e7c32c8d8310361f1412787370bd217ec3008d7f1af21d063bc86c50e821eda39bc6591b0636046c28737049d1da631b85750a711d9e3cf881b0f8a18cc3bd84730fc11d964ad87b68e6f206c39b87631afe18d485d85650b2a16242c7874915f235ec06b8d7900ee02fc2f886c512c2066477d47638f3e206c3aec7c50e8717b43bc87bb0e83256c39dc96f12da0c9239bca010c92193431a86370b2a163c6bf8d7b01ae2be46bc8779095a02fc7d58f411f751cc685b84948e3707645e440138026125238cc47b038d1c162f886c50f7d1c0e46b88ee8dc3257c47046b58e0e1ad232cc6590dc20baa37fc8d110c11b862ff882f06461b460ed81d915551afe03c8afa8d7b07645e246b58e0219f2359c18101160672355c82f0d2718e41b744b58f96120425a468f8f121e34106466d8f7e25644bc864112ee1ff232ec7c90c82112c3d387fc816f02dc45b465b8f92112c180408183020ce4079807b827a070403d8081034e42aa32cc4f3105e18e41878657977619560eb8af88ca720942dc46518f461efa327c47f0005182e39380f5101a178417245bd8a562372066c0cd006516ae2cb85aa8b7318e429945b791c2257c4274015802a249442145b58116164c09e45b3833a06141f345a78c02022c09f813d01560364028804d09ee14de2f1819c8a6b249c48445338bfe1922298c069020d14b67aa8f1d047a3ca2295c97911dd14a60398077177913fe22a848689e718e42ff82e889df165c2f6815b0efa18b42d644eb8d8a17c403b84c50ad613aa25ac82309671ca4409449d8c7a1c2c3f9449b88f20032249cf35208208ec81444918c8222cc458892712be23dc4be854f0c16200a243c21b07750bbe2ce82ee88e71eec202c40512d9117e0fa88ca88bb17d4319859702ae1de42d6845b87321eea1e0c59702ae0f02203c18d03560722202c96f12b5100e42f892712e50ffe3e383fb8ef61f821e6c7b10793209c1ae43c38b2e0f063bc85ac800b11cc00243b18c3208221d1c833061d0e66851895a855f020403d8032849f093c1578c4f039e072c1cc42af849e063415783a307b62e840eb8ae107620f4c21643b1849e082c30c8831061d0e8e127818d055e33d421281d907ae2e821d0c79f02250e6667a83db17410e5e1fa8395915e0e264b788b6870b165c25685a887071f140fe437f92f222b21bcc20512b10dde262837592f224342e843738f561ebc33e436f8b1e17f4322436791a2233a1b2c97f06c7253447a435d8f962042127c24f06ba313a1b0c77b0f750d7e3d1908a86bb073c67a81cb174217fc0e68ae106a720cc17d43258c660b9e3bc87e0849f33c412785e90bb2175c1738cf5059633cc2fe85ff0bee33dc5d08cfd03ae165c0ab8ae1064a340c416826a864b33fc0bb87a30c821f2422583250ffa25dc4be897912be256442889110f7e065426f85d0864b33fc40c881b1a020c8e31c830f8b2a192a173c1d90bfe2e82127ccf105ce093c681846d105a192430b861910220bc62f281c2849f33fc3d18641061634043e286331036093c57081d7174206041658cf308961ff44bb897b12f225bc4b588b70fc20c043b7877905e233ba127ccff0616340440d86330f8a19043d1824f19e6112c3fe897712f225ac3f0877919fa0c362ca90ba849f33fc1858d0110361f1432087a303560b2c2308181038a2e8406e80f301ea33b467d84550e2e1ff44bb897f12f225344ac88f5210a093c3bc863519f90c2e41882f286030d3c46a42e799e233d40ed81d915c22e8417f8d0305ce0f9a17fc82905f7165432642f988f2423a17bc82505e718e432442e7830233fc3d1881f087e0b9c67987c9040225dc4bc896b05d6340431980110ede1de4178ccfd0b3a18d4177c1670b790bae31c82e9905e1922173ccff103e19040d5908f038211d406e80f519da33ec38b880112ee25fc4bc894d12d623d412786270c6a18e467e8d010ef20042127c647216615941278cf685cb160c2b042e18c6e162432242d98e021f3c3f942cb88c2423a12ec59d04b90b26468886c856318dc2c58646855f11c484742a9876e0a9e4af88b0854b257c42a4013802625da14ec7270ab509ae23688110c46070a12cc7d50fa6)))) (q (q (q (ReplayFast.packedGroup 6 0xaa44be4cf39886206c6234cf1982a206c6084cef9c863b5c6248ced82ee0d3c22587a7112f196c1ca83b68a87150c44b4c6583ae2c9a2bdce131c2e206c70a44c7898e15ec27e4c518f8a114445880e70ff9313e38987509777217c45d41738c7a1c2c29c416d82e6006c0b64ba18ef21eea46dc5eb11b52be6262892095c304042b149118f8a066a3abc57f0e561d5a2a8c9110aa1281e30a8644940b1f2422787fc940702bc13c4a018e5615de2bb855e92f312a4312497788c625be394909892db135c3de4969895614ea4b3c727102925863bf82208f2b11ac39688148caf17940e442e98f3e1eea058c0b10bfe0ba440c865688e3094c12887f302ca1a7c238476b8f461ef207dc1a901f60702174c76b016217fc3ca863505d11dae05887950ed6059c217495d81ba07023b5c95d01621e5431a85ff09a2094c35190bb12c211c4023819d030231940e6876a92c31e544afc58f217525763ca89578b1242ea4aac37d0bcd1e5605885ff0f2a195e1798657085d1e566bf87951b0202c42ff82f71b0a1e7c2f686571aaa1df422d84ee91b3256c3dd47959b0635fc32b8d550f2a17b46c0479583361f143ca45278b52236429349538c52427c46c85a892a316a41cc87b6929f212c472494d8f8e212a4a5c5ff129318dc2c486468caf02c41f18656928f1db44b1494582f60e0c3d3880112f9250e35184b892831b342c784fc927f0fd449ec88712e924ee05f8fba927302ac0684937898e156a380c7070e0124ce281884a9263175c2f2819c925f014425d492d80a21a8c25f48a3898a228a495c4bf0d3e14fa07ec1c901f303e407e80328e1f019c38749298d8a194215ac65f0569249e3d388ce8d4f1a9c3424835904a20d2492c5e10ac5195623f81c281632eec0588654829712b4314814b0b55248e22d85ac924319040bb87a70eda26043fd4905920a25fa48fc54b06ca1fea36ac6d5116d247631581590efe16b248dc6ef0ea124663d8847f102d245e23c89158fae2042489c97d02ee2002488c36310d11eb62e787ba86d71eb41b58584913b17dc44e490f8c1a1492486c97b03ea22c2484c5f50ecd24161b1854e92071f143cf87fa91ef165c27e84f9098612ac35990a30b51209e014816889db211c4c1436989da05260a485a8831306241b446e3904e16a22abc6e30aae12f247ac4c70ab923a6262854c8c17012c25d40b191d235ec30585650cae2eec1a388ef1af2159c6be81cb18ca03d409e813b0106036410380b10bc61572477c347011a1b3409f813d09f20144475c0ab01b123a630585650cae2eec31b90bb0562192c6bf85e9103236041a3882f1052360c6c2862b0ef20f043cf87c51202428c0a0820512b625c43fd87b70fba1c4c36086ef0ea5239e3e287dc8c17165430548e186ca152a46dc4ad0b56147c46cc87d120d1cde31484ad0e6e16aa46bc84f1301234e0c3803291a31e7c467c7c50ff9231e0e081ab09090da61b4814c918b1a8c238460b977636043058bbb2176055c6bf48c3873216a2305c60b1b0618e4417864a8f3314142ad460ba17635fc2f787790c5616b448090a30a56256c3cc86170c321d8c0e58d8518ca20dc6b185a3103219342eb85d90bfa182c40681c11af235f438980dd118313142a847998c9620643dd879f0f2b20a46c246658f3219943ca4355a0f60cae1aa832a917f140c2a648bd830e053245bc01510c122d63e487fc915b209445648b3904a0012458c633044122be02b86a703d122b63d8835c91571c9c453c7cb1019228e281854a91430154238489f8d3212e2023c0470096134244ec6350c89226628f854b0ae714ac47244a3894615ca3e7c6010f9d13fe3d384fe912b17bc84440118c660042151c1e3054508fe11f90ae9127090c791488d83da43aa445c1e119f11c3e0f5870e844b078c112426d83ca09b2137c1e504dd09c60f282708963128c25845af8b2e16ba0fdc1e103f5153631f854c8b5b165c2d645a98b2e16a22d8c5970b611ff632087fc837f190c0df47ff8c821ffa3fdc6410ff5200e32088028aa718fc2a945518c7e15422a5c63f0a95153e31f854e83ff07840ff488991a2224a443c8d11179220e46888aa909f249c427476d924e1db242fc92710bd216e4b4885a90e725a4439488192d224f243ec94d11d120064af880090f3257c4ae487792be229a435c96f10d521264b7884890eb25bc473475f92f21d7a425c979109521be4bc88b490db231c49c484d924a213232fc9670cbd0a864b382a08ebf253c3af486b92a21d7a32fc9290cbd2186498865e90b724ac32f46119246184242bc91f0c21215648e8610909f2484308484b92321842424c91b0c21174648985d09087245c2e84801922217423b6c9150ba11ace48785d08b7f06040e145bb8c8220022d1c7a321090c8e41783228b431804359438783d60e1a10bc1eb215107a60f48216842b07a410a44b9894a12e225fc4a5097d16162d0876c829b168c0a6421183d20842109c1e90425083e0f4820e846707ac119423583d608d213ac1ed04e908c60f58230845f07ac117422d83d608b2285c59d0b7d13462ce85ba897b12a428544bb894a12ea238c4a509790df625384d084fb07b413e427783da09da13dc1ed04f509e60f6827883df07bc1be44078bfa16121e6c471080d0a5e23383cc84ab) (ReplayFast.packedGroup 6 0x2dda11bc5f515a608dc56b46d58bb2175c277890b03ae072c0bb87a311061df40aa88330aa217d43328ee509be12446658ad30ece0e8c666867f8c2e054a248c8330aa20b2c24b81c30c320e341d1834f16810cae277890710fa238c480852b0efa055441985510bea0cac33281cb03ae12445988c9d0a970e8c2ca861909ab19342ec84d4892320cc3d484910c92193430b86190aca15fc2ca8b3516762b3459984c50a061d9c26a854b167a17941bb449190661ea42ea85d909220e8c2ca86150c32402c26a8c9f194e159c3b38ca1053a32a226ac497038512462ec85d716762b343b3826b16790cae31688330f52154431c864b0746358c2b281d716622ccc59a84ad098a140c273851f0a961b04195439587b20e5441981cb03ae125c6518b370746165430c8cff0c990e5600a88330aa20d142fa8d7d07be0f6424883950cca072c0eb84d51d4e2d7c6638767074616547548617101513560aa81d70f5215442fa867f0986131436a85952016135426d87eda00e227c80646d596f62dc43b38d630afe2df430a829c8cff05547718ee502ee1e8c2fa876d06ea258c428876b032a1b0427284e32016401c2ca87f116f61d9c5be439582ee0054419863906160e8c2eb85d903ae072c56c826b05962df45a38d03072a196a248c01502aa20cc3d48d7d092218e418583a30bae075c20a8b4716d2125c21083c901ae2c045be80c308963dba248c0150ef620cc3d48551068a3aec75381d716f6165432685d70bb219fc1d18619092119fe3bd85f500de19fa248c177027a12440e58ce2892303743d1826b0596070c07980f51daa39942188ddd1d8e340c38b8567092119fe0bb8155032a214443781cb19c609ac1658ed50cb639921bbc71310190cae3778c4e846f18fc26f401590660d1400a8d7d07be0f6411b87ed0aa2072c0eb832b0ef20ddc7018323163d0dde33f81770f46055c31687a90bda165c1bb86190c72382c64a8b29095a16542d5864d0daa24042ec8e1d0382190407a8375098a38421bbc7a90bda165c1d183771642240470c467f9bce0c8c58c432b83ae072c0ab862d0f5215442f68597091a16b448083770c721994772832b108612b433f87a31bc1210e31c86170aa2380c6458b1f0ec61654702880b8c9a11b42eb88108cff17b426f84ad02ee37821bbc5510746358c58c8b1f16461e8c0bb863f06ed0cae7fc90070976438c25c892f006a3fb433f8f7503fe0a3419547ed802a18b441987a90aa217b41f283df07b22f845f387a317d212b43f686170c3218e45f887790b522404851852b12b61eec40d8bf3092e204440985d70bca1c4c39487270c9a070c2b2859511811fc625d90e30972005c025825f0cc21a7c11a87290ea11fb62a88be70f522fa4256862d0bda192c1d18d630aca2abc5f580bf098a427c281814311ca14ac08b854c8f5318dc68546d58c9a175c2ec826b039632522bdc7a30fe102a62fe85910c9901862f687ed0b5900561ef80151bd60f945f6883303ae2c942ca864d0bb20b2c054401587be0f945f683d91bc620cc00a80610bea1e8c43c87bf03ae2c941d185950c72193436a857a86af125c1e4406187be0f945f683d91bc620cc4be80610c72075c59285950c9a175c2ec83571c2e15ec32e47a58b16192a36ac5d70bb20d5e13580a98396324200ac3df07ca2fb4419801512e20d1405486c10c961d6431386390dde38543e387e50f6a1f8a00ac3df07ca2fb41ec8de3106635f40308639002a0d5c70b45518bfa202a1abc3df10660f945f680610c2e075c59285950c9a175c0a9c497102102a62ca8550802b3854153887902ee17d43d186410fea1f2422583b707760d641ab86af0af61eec32e8683002a25ea030c3a30aa100560fa8389034628a4513863307ee1f8c36b8861092e3bbc80188011092054c03080a9002915460eb8b2486bf05ec1af43b3910e210a0aec0e502a315440df40a78b2e3c644e189c118222e6c624834f034a1124321862b0efe1f1c1fa88b9117621bc43b82a700b2213c4b5908707160ecc1db81bf0fca05740a887a50f52029c02f868d0da93cf63bf90008a4f18a4256852686bf11241af4f3b909e25ca460cbe7155e2fac5e590a511813cde2d68d3d9a7a0e3279ac6f70fc53cbe281884e9e531b342c984f89c8b1e8c3cf8e449e4b17643244cf58ef633d2791c44b08ae32ca78fc05303d31a940f44f1d9e3a11642278c989e3b31d42288db692db16bc225845718ed16be229844708aa32da26fc5970b5e240448590a306ea211c4ad819509be1ef2301c5bb06f21efa2d7c5970c0616bc78e819510a2211c1ba896512d93c7626c84e306ea25643de4f1982f605dc5cd4f0f8c5216b2784c79f0f462cf276cc77d0c52248a70cc4ad0b5536ae3f4800e9b0b1bdc256906c9b071df459448398f8a20e43fe4d818f3e1e8c7204d7f8f3e1e8c6024d7d87ca0f7c0b64d7b8ef617b431585ad121605044418971071e0a3c3f24d798bde247437b814112e21f926b6c4ad12a5358e2bf864a9ac3128432442a99c320aa46244d598bda1de431589229aab421c32e8205114934f629a88a89a1716243254d0388960d7a680c77d0ef6311267fc5d9038533f62d18cfb86f2197267cc96b19ef081432e42a99c863b5c1548e6899eb11cc1ff42a98cba112c0bb834f0f4e)) (q (ReplayFast.packedGroup 6 0x136e32d80b70cb912be02280d2876b140c2a743578bfa25020bcc57f0e4e156c053c61f1025005641980148147062c469401587b20f7c1f28d7d002a028c053835702f215442f781570c5a16b44858847039624042cb84af02ee0ed40ca81d715b62d845b988c1170219043d3837509ba258a257c1d716710ed631f85ef02ae18b42d681cb2146165c0bb81d715b62d8446084c517021e9c359417987b20f7c1f28d7d002a028c1ab85ef02ae029c31685ad1216211c0e58883076a072c2a580a9072e334c66485670b2a05e21dac0a9072e1654325864d02f2185431c85d50bb219941da855d01ea324c6528cd3112a332425684e50fd90ed67078e3b19b60b2c8438e5e86af0f641ef83e51afa005405181d716f2072c2a58ce082f3251c32540a787b20f7c1f28d7d002a028c0bc8e3d1c26029c0eb8b78814f16540534237839633820bec0f30389029e0bb864b0c9a18642ec81cb19c2230416581c31da6398c21880a682f30f641ef83e51afa0054051862d0bde055c0bc817d02ee08dc0e58c931182386c3d381d706ae2c9a1cbc6370f490d5e4608e1b0c82165c2a887a9074616547008e090c32193425685d90b56070448080f506ea1314707423787b20f7c00a83e51afa028c0bc877f046e3b5c36a82a98396339a11bc77f07b20f7c00a83e51afa028c0bc87f519de39a40e58ce70596176432681d7037b16545bf417d9c861dfc6f241798c7205e40eb83a3167105e631c8179074631920bcc6390616175c1ab817903ae0e8c5c041798616176431c841502f205f4218844b08aa071c6e080f303ae2d220bec177014e075c1d18b48814f1e9c05341798f4e05dc79181cb1966029e1a788968147310c5f78c010146029c3bf84151891029e20a84a117de310c0ad8665092e104c8008bc502f2312c3eb86d510222e6c2eb81cd037a19243268abf1f7a18dc09780a7186905e65e2900108ae11545cd8bdb0f5206ac0e280f3186a035c053c0c31ee9028e5f7815b180230440518819105a20c41548c4b0efe3552051cc11069e068c0ad862d0b2e27044e180a70efe1dd43c08c490c720c2c1b785d70bd230ac1ab8c4b0c821e9c32d87c90896221c45c88bb109e260c48582a710be200c2d583b5076e06e435886d9095e05e40be80a3116d029e608834f02b618b41c688a5115221bc29a865b0b5a312c2f486d50616029a00ac3e507b2005411b84db072e35ec3b58bf58616175c1ab47f1839a2aca3b5c01507b20f7c1f2823709b60e5c277814112e2242c37f89010efa18b40ad8ca10b2e35f43328ee50ed6300c5fa81a30f8e06e442587e50f52145c5fd476b802a0f641ef83e5046e136c1cb877d0c5a056c650866509de242c44185ed210e1dac31b8d028ed700541ec83e5046e136c1cb84ef2146256c3be85ed0ed61b046be862d02b632846bd890b1106421c605849f0aa21fc460484ad200d35ee277890b11062404437815b0c5a1df42f68d7f124635ec31c8de11bd6421c60a4deb9036196c6094de198061d9c6024d7b82b618b42f6877d09de242c37f88831942340c0d181b9071a0d3c3d483a317f602fc5584d038c9615941b78c090f520e8c6b18c0b1566303464ec4ad0d5302fc4a9439797fe303c0d183971a0218e4418830b0bae0d5c3548c46872f068c5ff8397188a18e4418830b0c960dbc2eb85651a06311c3e583c90daa20342358b990e2637842c08c9c9a07068c354c6410f92196c45c88bb054e1ea46b18d03186630ec2e586311e5d0e5e0d187c706be2e641cb897b1182311c679865c872f0e240fa865b1162311c40c86d486bf0d3c224839706bd136e11b801507ca136c3548b99059617641858c4509421b5462387670aa233fa354c4db046e00541f283df07b217b43be862d02b613bc48590a31106256c6508d7b0daa1f5c2319099171a26ac4d488110ed6175c3d586c10616192432686650c6e127c1c785510fe21cd410681f10d5135ee11b801509b610540ad862d0bda1df41ec83e51afe248c277890b0dfe220c6be83df0cca127c24b8413071e3fe46f5881b179235ec146860f037137ae8008b9d189a300c5e381ab0ff2115414081c5201e2f7417e8ff4994317b440c882d1afe248a514c5810c95136e0d081bb046e00546be83e507be0f641a288330aa2328467f8a2909b610543eb84632132199440887130e4e1ca42eb864d0aca16540848de11bc7056c7de81bd200137865ff8c2918762f64685c17b098a114c0ae4cff8bda17c46144a2999421d9c5144ca1882a3402514c8330f52154420a8a28993b073455e4c4f839a2ada514c665185a311461b815b095a401c0e684bb125e2b040258a278b2a04fa26dcd7f0aa2190c6028c47185e05ec2cb85ed0efa18b40ad84ef00c224041ba84c509b631044b1cd630afe251e31c86652015230641686d490c311a407981c68dab0cac324826b8bae17641354491928e1efa1cac5fd0b2213f2195c6190c2e11b41788842846f17d400a8d7d07be0f641a288330aa205541ca877d09de242c441832b0f4605dc0e581d70daa0bcc324864d0cca185c2bf85951dca08dc26f849116c617943b38b65108711b440846d589de075c0e581770f462404437877d02aa20cc2a885f50bae176436a86390746358c11b826b0596202c26f8b650cb62d02405c6410c7e) (ReplayFast.packedGroup 6 0x441e2c084bca103420422884571659441662384ad185d000e41684670005345e3d1879f1a2d440e33186730f21346e3e387c51a3544063d88814834b190c0d250f9a1f20e0a4bbc82b12ed437e86f87baa1fb43f487d50ff8282215287ec1f312e221dc1c750fb8dee181287cc51312f50c1e39580f70abd09ce139830691871b1431484ad118543de1bc88d0a1eb1a8c27a491b8d82246a879c46321310ba643c82e8a1df34045f8493da1da098c49e50ed8f8e3cd249ec93d07ed22d622888b491cf1de437b88e6a1d7118c48a47dd8dee0304291451383ea428c31785ed0ef216a43e085130fb943a613183f6a1cf011c0ce4405880a1ee27a5c43d086e388278ecf4b1e3a32da872c0170032040a263c5fd098d0d76412835ca1bf10143ee50db8f461e7c7174f0f9e1e1dec3bc8df69e1f37ec3be8e8c907f129c2cf85e68197031c065803282c317ec0b0883e918717b446146a186da1a8271dce3b1e1d42b6331866b0d9d1a860bf814c84231a8410886a50fe53da67b98f69051e3db229bc5d50a6d13ee04590ad09f53c7621b8f1ca1b313f427b86990d09435e3e587291046203276cd0bd0f920d3c1fac97b07120fd24e9c58f0c8d1f062cb8629109105260a484e68dc717b43be8ed90f76053c4ad819d2146178c37147b98f7217143e0494d8f3e18bc3bd8112876b16ec1b283b49187230c3e041a5834a25324e8c9d113a600ca867c18300fe0672866c43921993c9623a908e91eb07140e386191e4915f62be88f4a19b1e7c31487790225432e31784ad08b543260e381c50bb2431e30c86468e33063438c50c58baa191a861caab03aa2e1a860c5810c8e17542ec855d0c42070270cc6291c313c762198439195128be3d88a2e86bf06941af414b8bd6052a39bc5eb0e6d1b7e22c86de82f320a40bc496d9e3a1fd44b6475f8b321d7a435c59910d542f640f90bc8fbf1f143ef4cff8bea33fa32ac18d0ca924762f7891ca17f06041654cfb8bee33ea78fc5ff06150eb61d68f1ea17b1f2421c90b8a16342c444e858f0ab142e63cf87fc8a1315842af84cf0a1109663d787ab04b20834409445b8ef2116c2d445578c4a02d42ab50b78f3e11cc00748998a06226285ac1ab038142be4188d3ca15b19bc33382450d9d065e3bf81970b5942ae4bd81f5001d1da625284a90ed1406e2fb863504a1214625284a90c6e162c29c452d90a214b41218249203542a625286790cce17ec268825102ce1e4a828c7e90c0940660e689a09e7317ac2f88a9290a718e4418864b0a66165412548519eaa414411d903a8497072c0e6898a848b164c816423f84963ce411f9019048a3c9a27dc4a5094e180427d45478a0619044288853040a0dd443a88030a8e148a853c01f005a034406c90a58b1a05ca84bc6ff0371425636780970d8a01e478850918b3e129c845c7b12115410e3e8862482e712942548172a05b1294253808b0c0213da2a0c4a5095218f438585409e73092c79c902d0476410a845c1850bcd422652b84ad14c133ee31a84d08fcf02f405f8c688fbf207410046058fbe18143f3472581c62b1a373c6e71a8e037c57f46e781ca038457842fd81661b9c17e46518bea33ec32844bf897e14e238fc7250e3e19f2842cd251a461de46935081969a112459e507f9b321c5c6d3507d9d261c5c742469b84ea09dc00c869aa0db36a438b8d9a9127078c44950158722103a3f6c7ed0d8d007600e80d88d37198c109425b815e09d2024c69b04b60124109500f839626d2805ccbf095a32e27b7c1cd16b53d461c883d09e9f1b5c136418982be06227a6c06704593cee6e480e1161d1b7e22284571b711b7636e86df1e761f927a5c445087e10e464c4f458d5a1b227a0c3c509151ac63588224858702941614f3d956a072c5684f33844a3c863648f1790da221278ac6bb070d22560ad8f3c8dfb00e483d4543a1a21bf2193c6ad0d0e225401ec03d20f50b0e36d82c3064e150c13642fd85fa09e20bec46902f937ae2ff82b094631c5c3ff472394f229dc01940ab808a04ac05544cd8e4613342ad48d190362342293c5eb0a4d1ef63d186c50f79092e51882470482092c78a4a319462092411e8f20946337ac78b4a2f945e28c41b94f2f805a007c06c4f2983621892771c77d1dc53c8e06180bd16653c6600a83ea9ddf251c1f540c58dce03123c5c63b0f163ccc12843c98792175c1854ee389de056c71dc90b11060e3a709c6e704ed37ae12190149bc300a40b84d7d8efa0182350c6a1042135ee02681709aab18c406181b88e1f1aec3874d3d8c6a17dc3244d038dde1b043ac4cef8c761c1c3c587f2916b1e7c45a4ca188da03aa4e1c607100102ae05580d29383014c02b84d08cf719a400e867b02d21e4c129496390d20d8c433864301c2131440086070a99251e00a89418bee18d46b048ef84a2094c02a816891c3164c36684fc8a13142401948d38ac2157c2f18621039122f6026805109a122e638b84c50a06238440140eb830e03ac0c381c7038a062c855408386e6205203ec08300fa00ca454c4531fa9225e0558106912b1b243f6c86d10f503c626780f10ab91e960468f288f0319746724187834e061c0e147758b2604fa3b5c1a711791b660d287c706bd1b5623081c48cb71eec20287e68a9f1df4277815b069e34f226ec59311dd))) (q (q (ReplayFast.packedGroup 6 0x1d8c6a443799a9a206c3bc85ed039e433462e8d4102360de469f4f1d886210e48478d409e33171408946eb8dd609e21bcc78306f21f7a70fc16704b9386678c83e8890f121c78e47bd8be21ef2259c46b096537ce2f58e189b6f18048674d0d8dd6442a26fc5f309bd1b7636b86dc8cf700bc33d44718c7611c24b1c56b12c522e62b388b8928b19044a243698bd60da20a1c5670285128e01d84a2924b249440a46ed8a0e1bb2677c4411615280657480751a5525e63e287e2896720ac2594967889a387a4a8c59f12f114fe386853e8f2f199c33c87968b0f161c3a945778d9a13d2282c5050aed23ee2828a0091ef1ec4233881491b31ec42338966853b160c14e47b98efa13bc851895b0f7123167a49033047641323ddc7bb12f5230e47d81be9047436402a84f68f0f1f2c4118cef0f0e1a3e12a820c82ff23cc370917e82bf05fc0af819c8bf3053c2d5450b8f96208c0cd868f1019127605d849c84a7094c28585f921c5096612c88108f770e241fb47b7a1e2089221ec43d1b6d134626888c504a519b63cf866c8dc7445460546a1864603da2bec15f0d41127609a813f01ba15942a64487888a3d2a1aec2f70bae0d721e1c76f04b9066e41187cb093903de0e7819b078638b40bd830d1d1a17b42cb81cb184217fc2ca82ff1d2a115c0d084871cea03dc6938089068e04f406e81bf10ca428c27783e31bf5121e0e7819b078638b40e58c210bfe16541868e8d1bd639fc314864d14ca299c2be8f0f073a022c0ce817f22a103de3d1817b0c8624a4362895909220dfc26184c5090e3a1c6e780f70e560b921e1c19b039e0c340e58c210bfe0f746938e8d1bd639fc314859505fe3a543cf83c31cea12b436290f912a10f0e314808b07ae1b8c6fd419b833637ac1e185ed0336072c0e786430b1a068431b915718461f143cf90de8787066c6f5819b0396073c8b28c1c8337072c0e7830d0786306473d85ed0bfe0bfc74087c5033637d41eb8e2507061cee39d897a8afb022c2c885ed0b2e17fc321817b0f461eda289c6ff1aa90f0e46c85ff061a073c2ca82ff0c8e18541e190db0afa17b428990cb1185144e2f6877921b617fc3178643011606843dd895b0a261f142f687790b2e436c3218e2f0f0605ec4ac917d08b5230e73b8e23034223da2bece8f1c5206841c1845702f625f44c0887900b206fc06e857d1ce224a46918089068e04f22bec0dd0b6a15f48bb43c391b217fc17f830d039e06141ee914d07ae0f0c6f985f121f617c44618d0ca1f73a3c3b38df6878718bc045819d029e43f42f683c31216050437f897121f6068405881b90176450a87ec62f1d1e348c6fb81a121fa003c05889732286217c8bd4df39ce217b46f9517f898a159c274514d91b20c340e790f987ae3c3a46cc30d0396073c60e8779039e072c0d0859511b22fdc47b8c2310520bfc2a8864b0bae305c30b880d0e261c9c88e8c1a91ef190c3e290f891b317b43bc81cf0396068432188f7229a12b460b80a91052308c3e2879f0a26236247bc5ed0ef218bc0a089711162301c8998c230f8a239c0cd80b1082e2f923dbc8f70d821edc4a8895922fb12ac1ba84c309ed45ee05d81b882c30584019448782f6114c24351518b26022c3e790cf0e9645442d3469f8196450a34ec69f0d3a09428bcc77b0f05343669487671a1937ce73b87671be5437e3bc862b0b2e116c86f87bb09561bbc4ac85390a02212a8bbce83067203946e55175902220343948482a2e71e8c0bd8374a2e305ec0df41978c56065a8b7c6ef0eb144963159124a2db140429f49298be224a28b5c58d027d45a60ba817b1805459e5bd8b63095a2db2350c1ad0d4124ae495853aa2cb162c85d51638ef208826dbc4411b6d03be07780caa2c3163409d515f909e22ea5d0c5ed17414476256911d114544b689687270afe185430b855b0bc22032451c567114545762ca8646a21318ac884515b8d8a1ee2862c0e51fa91e6631582208aeb18dc2ba90c50f3145662c890baa2631ca4898515790521ea2883c58b220d1eb62e387ac86e313441b88252a2ab17fc17f5153905202a2197c08b065e4546065813e86770cec12f813505720bd411a511da23a45328a7c4ad229b17b431485a8a2970eec3dc82410929452634f84b8a28f140c262856701ca15328a2c7cb1046435c241881088bf117c24a465b8f46196a8a1c3430ee93cd63178f34a2831e343c4867ca27f1cac2bf855e92a317b44a8513d905e34f289dc82f1ac544e63d8847d225d44de37584bc9dbf15a484f44e78dc2139a4b7cd3d1839088e2628edf044511de23b882912dd09762fb825ca26b17dc45e910ea26720a400251318f6211f440b409b8f6211f404d512f9052026a896c8291ac544ae10688291019426e73b909b1d1103c62c080f0a25320a41b751278ede406a892c159032d448e3e287c71c9d448628187c0a1db18bc876493d8f8e18bc49e511f8f92235c85e511d86c6241a352c7090d4a0ae249fc93f0441446e33386790f25446633786790f6620fa88bc6c50295248e2f689228eeb022c3ba46a7975601dc55e405780ae1a9a88ac4ad181d444e18d8f0490ab200442a4147828e07ba888d0e320351d863b087930cc21eca035c22d045e01ac003510f8bee09744628cfaa21b0744582510b817209f2884c5ed0785) (ReplayFast.packedGroup 6 0x2dec3bd866507ea43ac2f08005166e1f5c259817911822c4c5b8810915b203944544abd8f7e2c945bc82c316aa0b2447c8b7d08c60f245bd877b07ea19943eb8015093e104c574906b16020c4c2598b1291f31efc5928b7905920b0c5aa8b47082a2dec3e2877b121218cc3f08abd12d642fc1028ad9070623e25a3cb7905920b0c5aa881b082a2dea3dfc2c9058610445aa43f5858620cc5aa42c996f21efc6888b7d07ea0b2440d842316f51efe5bc8b5f168e25f443c8d1116fa1e7c3df82c316aa0fd42fa8d1a96bf345457482c316aa1b145af8d19906615425a3cd1116fa2d1c1618b551a320fd268ac2c3002a2d52688c2c316aa0fd44608d2d15b10576262815c96d3175c32442c985862d541fa8d3105862d5468a8b7910362df44608ad9059217fc68842c985862d5468a8b7910362df44608ad910322d1c1708b690c9219342a886170aca15fc5af800309662dc42f88b371626131428184490f4605ec07282c90a9934561fa82c316aa3454698c41f16f5345668a8ad907ea0b0c5aa8d2d8396346e1f08abc9a2b2c045a383f505862d544608b7d1a2a2da4876896b040a346632e83d3166d34561618b55111f20cc3d446d9889e235405b8a0487eb0fd45928b4705862d545bc86d915b2223c40c8d1516f619943bd881b16fa119c880809b0e4e2c4c5b88109089a431268acb7905862d5436c8ad91e3e3442447cb790db22b641fa8b4716f22c944478d1183962af2447c2c316aa223c5be882d0006342630b8532911f0b0c5aa8f1f16f61dec3cf8c508db30fd45a382c316aa119436c88c116fa0ec41ed8b2505862d5455e816d121205545bd883106de005435380991e251b6640c8b2505862d540d18465118223d45be83b101ba206c299836f0c962dec55e8b5f0aca16245dd815516d22dc428184c50a9a23c40218d5508422c021facb25168e0b0c5aa8b37111e1b6456c81a316f23c7c4608b7b16fa1f1c225881b07e9340e2bf884c8db32cdc5a3888f164a0b0c5aa8f1f0db22dea447cabd111e2cdc55e8b25168e0b0c5aa8ced11822df236cc6d916f10fd61a783f50cb9315e0d190e891f30f6c59b48d58f8e43a2304c7c711a9172632785578c461952298c84906c617242a942c38586073c56c42c98c8623cc47c880105921822161c2c316f620bc2dc8c5685872de42988b371042076455e85ff030225245b4855716fa0b0c21f87df168e25344c18f25164a0d9c589849506320f8c574455783b22af42ff894916d206043198b79104214c459b87a31052126c299884d0aa22d1c30c85650afe2d7c0d184330f8e070c0e08b71098a120406e863f0a062c4c2a688f111e623e41c48849054e0d9c1fb85cb07760af424a45558aae205a298cc570bfe14c41758b7a8a63315c08d848d0fb20f5c21443058bfe06343d8847f0caa20dc69f800b0c3a191c2f385550a6101b6036823085872cdc5bc84330f8e0fc42468b7d124e25ec4be897f1302260c0e7838903ea21e41b1836715b212540ec8abd0bfe06040d1863307ee1a7c377828506222df43208b3712922da416186470c32070c0e08485060a04043a98b710d82140c33685c1109d0b0e2b2857f0b1e2dc45af84c50a0624a445182c30a99315e0ec8abc975b098415c493f8f8e24fa575c7c7069e24fa500c373114d195e32b8816911f072c56c40478c6a011c88748858fae1f2c21346a78d4e280403c807316bd1a9e3538c288963146427084b0909b17fc326456f8a9215ba137c6d704dd09b6386853c812b008400c809481d303a4426888e83ff1a1c0ff4009910a2244112800904d91a7e40e897885671a7c5d68aeb05652eee4198d6295d71a7c5d68aeb03b23492575c8330d3e2eb40e58c57218234d469e8397015234dc6988d2d02ae18b42818567098a236c39b85950692340a4fec9011be527ee23683c88d3f13cc8be8d390bfe186431386370c6a34c469b859715d627ec69d869f0c821f145dd8d15030a0f6c69281cf18ae070486080f302360ec469a8d091a3210c428181a311ae28c24fdd15515d51a7e1d78d3915d618d469b86371a62189c30c85ff13fa27ec69d87c50f4e2eec2ca864d106634940e781f9040210fc62b877f12f606040e090c1030603cc68881f5038634d46848f35090a22e4127857d0d3e34b25ddc81905f52bae31a8d370c6e34c4313861915d6076c05f81cd1a4a315c85f88c1041616fc68c8d1b1a2a10c40d183e11a22056c1808bbb037146060318896a2fb17fc8be8aeb03b63584692517d8bfe4572860c5812181060e0c180ed0381430e861917b83ba074c5635177804600a408351518c0216448a6c8330c99445684b890aa21702cc13e409d913a097440c809ca20b1e7c3d18de8a1fb25c443c8ba0a1cf02cc13a41658bf60594873407b830201ea87dc063012643e600c8106a1e3155c32b42ef8bf60bba1e1c14f0785438e4168d3c899f156c2af84cf0205437e123803c92ab001c4aa50d98f4e0eea374c6e904ed433e8828c38918f06044638d3ea1973bbc1f450c181ea430430a86190aba3d2e2f181c09a8320cc1cb46098c1206fa1b2c5bb06ca154a69fc181038d0a7614e81d715e10a766a28595217635241918d4d0ef234fc6a7882905fe192c2a885d50bae185430b8d43053a20346a38713223934fe1918d4d2176)) (q (ReplayFast.packedGroup 6 0x11062a282bb07b607741278819021211f422084670006185c2678ac700e60c6c1b78099093e3c12267c24f03a22bdc1b7844d01322bec03c8f0689272c140e88c7088fb20640028441872631cc40d8c70884f2c1c40d8b0487270e4c40d910c8727074458341d383ae2c0a04dc8190f0e001404d847f0e36074c24690c307ae109a0e9c8190b2a21340e9425583962f1a04dc1dd049e20643c3809b053a0c643d8848d22022044393861704aa1c6c220830f07250fbe6cd88211b310e4e084834b0dce3f4a12ac7b11022185c1b7862322021c9c127809b053a0c643748005091a063418781c906960c1487d8f1507de0f4478683930a52124c21a8af683bb20640ee825507b20f5405884cf08fa1c6c3c388850c9d11f6456847d103e0c8c0ed8b0688fb0c8c23e47878f0e207440f8da4899f077412a83d907ba133c05881d387ca20840e98bc6899f02c426788ad03a62f22267c0b1103e322a1f2c1cb1789095612a83e507c6133c21747879b4e20846d4471b98de208463844cf98c20952161c1571ab50956161825510321c6c3c38da9103e133a3c3c8191042133e26780b08e371c6c87180148e370b0c12a80b110420f7e0ec8bc685872f144928015140d095640c82551a7a386212ac3df01620954161881f0e350b0e1ef83c684ab0d740eec819099e206405881dd07c60f1c410881f016207644d689af178e2f2431c87cb07220e7c12a87f30e0e0b0a35ec1cb18e10f1e35e80b083bb02c440c81dd07d20f1c426859508fb076c58143c7903207741f480b11042207c2ff80b10b7236a41dec1db05fe2c120eec0b103ba20641ee83bd078e11f4410881f140e2ed44d689af178e2f2435588ab114e2ef45e087130f0e2f0c3be911d0f522efa503c1d9016111f605888191aba2f144928d9f02b2281c6d3881d1b4a18e43558d8d08fa192a503c47f140d11f62bf85891b32364c138c71716f5077614e82711032133c058847d07c62da45e2832303ba2c0a5b4c0b11032207c5b48bc9064607745834b698c722da486b447d9032133c058863908fa207c63b8c6f0a66322e0e98bc498ef11ec2dc83e888fb123463083e908f611f45e481d318e5318631c8975903214ca138c29d04e20f940588975103a20846d3848118bb073c63749759b4a207c6d48481039e31c2138c97504e20f7c058881d10422f146d38481140f074c6374975978e36944ba80b1103e36a424081d318e125d640c84ce84e3206413884cf9a7a0052138c0b107d22074410847d1b4d03a62678108814b029416a854901d209c2449c2430d5e138c3458f211125017e11e86af00be3cca363c6af0d8d1eb605e80c315711dce05e80c316d51d7e760808f811e1eb21a8c7a30ee60d443af408f811e13cc761408f8f5a18cc41087d9011e38344ba8e5d07fe25cc29a84ef140d023e1eb8e39011e1de462e8ebc92eb3b0c3bd808f039e38e408d8cd68f5b076461c408f875e1eb40478d328f5b073c66b88210f5a318472e47ad8f462084458843312d625c44ba837f10f20d9c3d6914a98c31e8c0c0800d1e4a10c46ec83190436125446488cd06fe21e43d683ba811f38e43d18821011e3a742f8878312b6428c0ed8b6f0b2a0f8c85d8e0d09de3af2047c5ff039e335c0c086331042023c0ce814f1246281e5038ebc98bb281c4a08e80940f42ec2ca81db16dd15e62fe8579140e24da5bdcb7b1be5246632a862312312ece0798718893b1314281849d213d1f7628187dc96fb1c5c262850306c920e63bc879f10711f3623a800c86d71f341b545ab82ae16aa5bdc9010a56228a492c8191a79155617c84790fae17942aa81c4814f029c4924b799062192a5b8c631017e3b7a5afc63b0c49100e20181b896ab17c43bc8d6c93871f1c2cb8779109e25cc3cc48c5898a0374478854c8dcb1b9425e48698f92113c4014867889e1c5c3e48802902f205c80b82431189205e0f8824911891b1e1128f170d8d187e40f879f0b75180e2218717103e1e7c30145638902040440b861f0c46158c2f181c8874318ac3bc83a08aa720ac04d44d990d20d8c4338643098a03944e18552854b1e7c3208b87215e17d463685970c5a055c5a38c5f07a631840bb8639106210641b78c6318ce19744bd897d21460a9440085ab09b206525a3c77d124502b605680d2887b13c421e4b37991612b46484b2583020702589c1cf15992c063bf8eb895e313c4649443d887a3252278c4f119ce1dfc67044f18ef61df46714437886e13c464c843518e913c6219843b18ed10f63bc8c90886f10dc21e437d851640721bccf2d06f205e2184cf0f1d223a2c3bf8df880cb13c4032837c83db07ac0f6830895d31de43bd8c9095b336fc63c84491b710de63bc8d82853b0a744a487a9111e455c2ec85f7103220bc0588d4f1a9635246a681cf0f3e31745d08f1d21ed0a766a58379053a2eca1bccd4b0bfe0de432386490b2a20cc578890583b602c21bcc5ff1292351417586351a922414419882901620de46a749058bfe0bac6a686351a921de42f689491a8a21342a885650afe16546a18d47193a2bc2374c0050dd2384c40648a98ef222c43f491088a5f14bc06b47bf8ada12b41b4403d8d1a0a4c01e4701830242d21fac71701c624143fd42c38e0244aa0bcc7bf164a2de41618b55059223e45be84630792) (q (ReplayFast.packedGroup 6 0x20a489643df877a2f1c0bb8da50f460f7c0eb8b0487bf369413485f1013643046cd863f098a0c346d0859709221b1412783df128e02c21efc3df077b0ef4582859112090ef61de80b10b2316441f08d5e8b23369404d838106a62c1444788331b2a34f46d0866501ae1df449d43538bfe0d4a1e3c77d09bd0ef65088a0f039e31c46f58269218236946ca8d9b078e35d41de8da908721f243cf88b91a9a13262ca8080877b17fc1de43c7839e31c424d848d013636a46d2879f1bd609a43508d9518e24304380800d107a366c06e84311a9a1314281906d06c90bee21f8ed884d30f1c17d84c91a3202c40ed8d190162073c68c85910bfe0bac0068431093602c404d8269160a2c1c2c78b0321760e8455e42698236168420384dd04d116462ff8ac72166456431c8c6d18e20bfc637876318e513261e38d190991148e472852289930bec1e384c90162101c04d81db15fa2bdc2a886ab0b1e20a45818b0521762c1c8668abc899342cc31c8591080e169c18886150116456405480b122a6137419c873d0e96093c14e89370f9e0e5427c814f0992132c02b82310a5a41b483f8757088610d46bb47578136125446488cb040a428c46891091b450f1e1e380b105f617fc3ab8d9105fe076c57d4757878e02c46c682fb0bfe0bac6c781cf18ce25246c38757086210e40068d6e8eaf1e7c317894d0742044c6ab8d8b08d31dbc70f43c79b1a0bec04d8f1f1b1e223c4198d87109a14cc2b285950afe186457d8d89039a140c63388c10302070c6c884690f3e1f141fa829c85f70f1c5de82fb140d196e2f687790cb50f1e17d83c7080e17f405885510d56163c41490bb0c8e189c3ab81d91027073c5c3475783b22f1c5df8bc9178643343bc81f91772046c5db42fb9a322ef417d87568f7f15fc8a642fb9066072c63387bf1b1e34f46c5815705f6026c2ec82cb1b1a22a46b747bf9182364432090c11b12026c18588311b1a17642fb83970f3e0b2c4308d8b1b0e35bc14e85970c5a140c0d187c911ae28123ded17f0f2b01bc24e47879df2182c7d4475783ae2bea392c7a708aa22e238dc503109627f2388c47f22011ba61ba8901229d1b9e05f8b548d7f34f45e1415182f60542213c581109907b62138bc483d327040f4410583962aaa012c025005604140f6425784ae25520a4c5eb095a159c26281488d2b073c5634693839a2bf22bcc031003e05a488740b7816e200a249c62b092515160bb84fe8a530dfc84644e791e61ed427344938bd616b20eec729090208a40ee881287df2ee40e58c62828712b40a1405580aa12ea1b4cbc903ae2c1a178c46d096608a40eec62305e106c60e381c50bca188c421409f805a00c40d889508137077404d8369013e3c7c20f83ea83a7075c0bc415380f2055c0a5409f86d2206469e809b03ba093c1f78551111e124c0a98d691b1e36846ca87a30be212b4316847d1abe0f8404f8bc682a70da41f78493103234f404d81dd1036054c6d188c118da074c267c595073307340bc41d39a7a2304636884d03962f0a0a9c88f0aa21de40e983a30b2a185c426864d0bae054c6b5857b1791074e12781d315ea2bf41cc8afa83a7073426788c11b22074c6cb44cf98d2319c0e9c07703a5124e40c855103ba093c3628d8f103636444608c6703962ef42ff82ff039a2bea23ec15b08f90fbe40c83ef0c6e0e5c29981748883075c5e243ef9b4a18cc04d8d67103207741278d931a7a367c2a88d8d0bd612b41f7884d178a027e0bb807902ae027c2d543ef8b2a15fc58184411b310da640c8d3d0136077412780b10cb20fb41b485330bfe21348ab82ff0aa215fc31383ef099e367c6c68d93160617ac24944cf9042363c6d08d95160a17c4249c4ad088302fc03b814287331ef41cc914e86d302c432c878683a718a43df409b81362064349836907b60f4c04d81d303ba2064220447d8c5a35f2220c639088234f432585650586093c1d1888f0d7e075c0bc8afb222e2bf2161c155058511061278bb506460c2c4478aab013217dc5df80d70a5205b45e180bf02b63bd21c9c1cd15550da632c809a83a7026c32c809b07b618e41d1817583a62f1204dc09b01620f4c1ed8175053a11041b4847d084d0da604d80b107b605d414e844107a6077440c84cf092611f463885451b360da41c9454581620cdc395857f0eae1d542bc90ad0d2a223c3884493813602c40ba829d07b6110426788190f6223043ca8d9b06d2124a267c81b07a6154c23e81cb18e511065e28bc71036154c5e44175813602c41ed81dd049e206415d8175178a2f1c40d8bc908ce23040019101170e185c39383a306de04243738aab0132127c294911282eb05d422081d302ea110404d80b11032151426783930f62119c40a872703a22bfa35fc5290d7d151640c88c108ca15141d88d628a8b367440d8d9a899f20646388c6b103623646394441813602c41e9881908fa109c0e58c7118d6206c2c08c730882192a213c1cb18dd05d604d80b107a607741278819084e34f4054847d06d235746d28d9f1b1a31bc0ac891d0bde01e40ba809f813e06521b4c819013602c41e9847d01520e5c69e81dd049e072c1b4447d823610b2220c61700050da66388c6d087a31a4633862b0ace12b403c86c506d1109e04d80b103a6109c22080e50e49109e46081d7084d) (ReplayFast.packedGroup 6 0x25241758a5701a6299c0f78569017e29843c883ab0ef2163c7d94093812613ec41489f514c6129400f866f0cce009c37e80a9072e34f44da8a530d9e025c84486c500f23d1a27dca6314d213ec40d86d089f705bc5318a690a1a1e7c3e480930eca13ec0c08deb0bfe294c52b9119098a159c2818bb3123e1c5c509476594c626d4534879f0e13165419190bb14ce1174530450d93ae1a844eb88190dfa403a049c093133214344da8a630bfe0f7437e88190d42275c0c0882922311bf62ca884c8a1b024c4cc8a6302de12943d28a530a1a295c8528a670c6e45941878a6110321bee0ab88a88a1b165453184a50cf2199c28685670646299c85d8a6121121e443bc90708da30c8c53343ad99f60eb480d465983ae26d229cc7e103ea1d92049c16f012629a40d187c9021e129400f84a9005a15dc5298659105e0eac056c6370b1214e4056853a8cb3043c32c8d3d14ae18c4281863f14c242242cb86bf929e2dc22bcc4a5113a42247d44577894a129c2bb4093821e0fc40b784a5094e20a40498659075615de2fe858f0aed0eae52b80bf0ad2299c53184a514a62d5453081ef19f6406c1d585788cb3129400f84a9005a18dc17088410b1217dc4958539015b1c34068409382e6295c3558a5309521f2c2cf86390c4a20a4087816f003e00b4013809f015a02fc2dc84b5136a024c509810700ea038c77941e788fe193c0c681e68b9f173c40144df8cb240a480f82831ef90ebe0eb899c847318bc2cb84ad0bd6069447289010a3e1f6c2d442158f921f1c552419383b6262a0bfc4ad0bde2dec451819302fd05be0b78a59042a07644dd42338bde44920b9c58902e5085610a8239146a2a241d78a8504662a3c0b78a590236291c85e897b214613bc1eb8a24875f34f441781ee847317fc0c08233075e4462119c5ff02de296410a818105f20bdc41f8a47151a2a240f7879b10422a145d0877912b607d43cc421582de29640e789dc82df05bc10a8a8d0fa208cc4dd84df12a206ac11c44df842a18e4546423382de08543688a8c842b1f640b784a5042a26ec119911b0396406c4ee83f382363862119c215137605bc1198a35023608e60e589dc846712941d28215137605dc54487a30d7e1f6400f86790062199c542879102d61de477284df1a3229aa10ac3e102de1f640f78a89150a42fc4ee81a10bfe28940ad84ef1216358437f816f0c6e29d46aa8413141107be31a90a882df07bc4ee81cb137605bc1f08a2483df08e45468a8903de206c10a41ef82de28941198239151a2a240f78a350f4605bc51284a508ba2a141d2ccfb074a406a11cca891e3e26ec31c88310062007c3378667004e1afc69e836f02d629ac00a909513ed08ce1f089ba842b230454741ef82de0f4c512416f8cf2199c1c0816f150a07bc857879283df129480d416f806219e41c081ef148e2a2400f866f0cce009c2d2877d0f2e05bc51a834f002a27dc1198215208a40c410d823903e62854832832d141105be52380310cf20e040f786fb151a1f1c2d2879715121df42f6801f0cea00b41ed89bb02de056489284971ffa206c8008a8f07e6154c13e8ff48df70e042d2879715121df400f80310cce00541ed89f7042a26ec0b7815908423fb40f98a088da342fc42989dc8d7f12940a7815719f62a1234ac6d30d1a1bec86886fc8cb31964146828720a919667cc82811f210afe15582be8b7b18ec1284227818602f45b7420f8e12089a029c053074e083a291c63f0a06212c291417182e2005c87c454d898a12b4281917f0b7a1532304c81b11a21de448645d18c7e159c26285970c5212b435983750ba221d446e83630f79135e40d883887bf17c43b3436987121822161c6730e5d05d612a832302e90a5e4bf8363114505d614b810504aa05d4161835d86161764165424f88f20d720bac269058623044188f1f06160a9469e85e902ea0da40eb809b17722f2422587c90cda1b14127436981362bdc5838aab02f2112c32087c90cba05dc2cb862d0cda25ec4c0876d2146135c2d542c3816213cc36842a58f4e1e8c6d34297852e095415280b10646076c57a42a5852e095478f83230549093e00a824e820b09541918255020a3c7c05881db0d2904160828b8703ae2b1a082c1cd02090a9657a81d7176d0a5e12a82a505860a5c41287cb0162193c1b4832321850da6459829707ae1092161c6590c720e8c78f8368854b095416184f30d7e0a940ec81cb03ae02c41ef8bb316050a9640986bf09e6026c42180b103960a92421c1d90d7d204e35f84f31766204c421879f01360c2c1e985f715e61d5c47c481383ae1afa3abc1550c5a2d1a35fc4f30d7e02c43ab8aab1766204a3abc9050d7f13cc04d883107a634f45da8bc517860ef60ad83bc8d7b12b47d5436b8f120daa161c2550c7220bc299825505861af4191829d0eae2ee435f8bb507a6210e36880b08d7f1e7c04d8a0512f6428c12a882f09de1afa3abc6d1082a02c235ec25505862f1478f86588587095435e8323058645ea35ec25505860954058818f03960f7e04d82a518dd0b0e0c7829d01360764058883108ca046c69e83d3058605b4801844f1ae235cc6a983bd8c5a1e7c5a3425587be35a412a8c71077a2f1c0ec81d701622c1423283b1074509561de825487bf0ef45e383df0d79164602b825e8923)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291405588090a3a3eea098c5ff030220fc2998647101234fc0ed8131132905a6048809308e629040c085ff107e05bc33c866f14a21ecc1758949149a07bc5228a4909f6191c2b285950b1e2654521816916a913ee1d88431074111ce0c085ff107e19e433788c107b61eca1bac7a302ee0dd2206c11b22310ebe38b84430b750b1e27d8a68846b1de4302404f922e179417c4027804e2794417802713ca18e402789d703b214cc4d54027809e275c3ec802703de07644d5410d90421e7c2398010805b110c1d04027809e275c4f08093104202444ea81d9135617fc3bc85ed0fb219e43338791003e00c4016866f004e0cac4f6909113a21e0c4b28367105211dc08689cd046a3fac21d9053058e1252195c77910421e7c87e8010809f0cac4f0804f13ca3c7c32c404f86562784252901b19f619e433387d9009d0cae19580ad8c6e0e8c056432b81222754049816f13b60cac1d7840c8a771de47db43afa23a2dec3bc815713ca3c7c4d5432b8e260ebc4f6832b081b34644ec43af905a43ca195c567098a1c4c281862d0e2e273441983370656055c0ad89ab07c2273a195c8db12361cda0dac8a311e221d431885030c7e12b45bd87c1036a148211cc4a90b3e18e48214169817e2912049c091149608e44f1811b1472024c41e8a1d0b3e05a40d5816f065621446f5839722ca0ac4203840d138a20644148a930bd229bc3e18aa10b2e131438b89208657024c0b484a9094a163431b853a847308e40e589c482d305a411cc091149617fc11c89e30302046c24d91188473024c0e7835314c505a60b7809314fa1d9453188330b2a346469e8a6f0ace2714252801f00622a4c0b583ae8127268404981d71389025e0d586d48127268404981cd13c5024e0488a4b005a009c38087cd020d024604b809310a6024c04b809113c63c7c0488093012e27ec55087c902de18fc00f86750cf200c43378667138a068c11c8a3907a605a4515815508422834853854114fa140c3188d550186216476d884a84730244049809713f62a84676841f1459025e0488093012e08e44e2832b0746075c4d0432b938a20cc252801f006218d431b8a9302d629f40ab9009095a34645374239812620cc04885330bfe186442686270b2a40644f14097903234f40488a9d012605bc54985970c66068c3e3863f012e27140ab888f1a3229f438d8a6e812f206429985ff0c6e025c68c884d14fa278c53785650a0608e210ac46d0b7d025e30c832b042902460498833012217fc4268d3d0a66223c68c85950c32025c2bb8179039a2784313c8c1042b082c10a4577812621342b28d3d1e3e17fc0b783db0c4e15dc46082148c4f05bc28186790cce1e4425281cd133626942568779047241d22bbc98d13b21b9c4f24097812634f453c83db1466153c1f08a228123024c419816f003e19e40188667012e02440548397074616541918d3d0c32189c326879102d61764164857713b629e43cc8157118222a440d8a828aef15dc4f08a6d152a2304430820b03861f1c54c8a191b021afe21888b88aef140c31f85970a1a29c43e383c1034643fa286c4a50ace0ebe256815720090b2625289b9136e27244df85670ef212b48384091812e024c419816f0c7e024405682c9135626e44db898b034618c44608503139634f43e489bf0b2e12b435f42c98122007c0568097012620cc1f8816f006234f40b583af02ff20cc69e84a503ae26344cd82c9118212b40bf8157134e40243fc84971ffd025e04980970692092a04bc24b0a1a024c68c88331a7a007c0138595027e005404b450d803e024c4198d3d1a32223c016866f0cce3cbc06983410b2a0adc3ac80150d9d13a6235912e848b20cc2994193a1fa458a049c50d0326024c274858f048a15da3cac7790a7115de2bb83ec848b0914414884c8da318d489444e98da213a48a98091894a007c25380270bfa15dc2c7809089d31aac0ec84e88da3167c25386012116091612286d08edb080c12f472383b605e2286c09303261c8c4e282450a191c8e0ec80928cb3129400f803119f6406c3c7816889f707644e54215830244620c9c09302de13ec00f8031005a009c0c987970eda20bc10a81d909d237ac0f78a81150629f432c872289d327144e486330f7908560c981d90c62159c28187970eda20bc10a88190b2a068c26283f10c7e204c4e281ef1e722a4c2cb84ad0f82215c21588df11e221f41a1879509d1204e3188503042a068c31f87bd0bfe1a840f786470c32204c54c89c31549204e281863f087242f43cf897b11721f0450c89e10fb703cc59247bd894a272c4e484390f3e18240899127137d1e5e414876d8646165442683f10eda07643cb4799872e2a023cbc4a5137209b4215476d913a21340d1863f0a0618c43b281d913921e5c4df476583b227120c9c50d0eda20a43b281931a7a18c428181a30c7e076c1f88d11134a1e5e41089c28327194c0ec81928ecb02b43b2476d8a1a1b460ed81d9131617fc17581ef0da11d960ed899c8da3269c4d281790cb310e4304450d83b62682056c4a5003e12a401680ac89f7024c53784fb03b6266a27dc59509f629cc414884d03b226da27dc4390b2a0c8c85d8a710c1229b2136c58d019e09b2048c09109ed0eae32c89988127024c4cc865901262664531816f003e19e401686670bfe) (ReplayFast.packedGroup 6 0x1f2c30b86690f26094470c4027804e160470c90e30c010d5605d8bac828f091c1aa40278c02009c30b85d91ac1009e30b861b0fae1f2c3e987b10c02119c41588f70e4e1cb40a38601105623dc39385530c4e1c6c39684670b0211ac01387cb0c2e05b433283a302120f640e580990e6e2f643538c43089a1dec7a147378efe378a396c61722511c6e30085810c2e0e8c384c1cb039a2aba313c6010b02185c3138b8b07461bae0eb8aca8c4f180441588f70b02009c30b86eb07461dec39387131056189c0eb8ad72252223c69e8ad315aa44740bc46278e4e1c4c4158b972252223c69e8b93172a44745cc41478bee189c12b81468dd718042c0861717360e8c374c1d715b5160630b85810c01101620288b08dcf056c0aa8c1c8dab006441346cf839a2e42352ccc10d2f07345ab446b8fae11ac3e5842888d711ac0e58696836311b441587d30faa1f2c3eb86230c2e32841a4865502fa09ac0c381b1002e3864477910b085a032c35287928d2f1f5c30b88c10746075c567446b8fae185c33a869707461fc210ac82b0faa185c2358729042a020a34bc8c1171d1966422800886bf063c865425188da061c13588ee842b1a741288750804f188c1af8027042a18063e587d70851009e1af87cb0c02196433a86171d22009c346c1cd16b119663e5861719861606416853284a31a6434b825086bf0d7c2c0882d11ee438c70c435f8cb20d7c30087cb0d17072c66146599182188c32a83e886bf160432c86010f9630841af88c117390d7e3e587d718261f0c41688f718060d7c62445818d16201c30087cb0c2e16042998c208b03185c3e187cb0e26201c345853311822e740e6864b1a7a0dbc56085650b1616046228c2d186e06d461f468b900e185c18788070f961f5c30b8649085209ac0eb81cb15b9196630087cb1bf619644608c948cb31f2c32c87cb0c0237ec33ac82d1a1119be0e68b288cb3072c5f84657855e0672313c5f706e1187e31981a3080622c20a3c14707a118160ec8b9c8c031f5c3e5848d085111d640c86a081fb11d407e417f897605fc25c45438d1a150c44545fb8f8e068c8af83f68bbf105c05844c189823d3a2d5c20f057104ce30985d30266191a2cfc77f0ef6367a2c6cd5d0ef2356a2bcc5d30c4912c608c851909610a462bc828d05220a0c81245798af23e0c1408f948af30a141478f788aef0734671456f8ebe3a021c2c5eb0709158e5bf881d170115064108d58820739d42568e8c8047008c014810289c3424c24144b18962138486a88fd0add14363bc914e8a1710dc56c44fb82e6142a1fdc81b07f50eae31583aa823f049c08f41698c5e05a20a4c62902910bc641582f0836311b40d844bf8bde16aa023c5f7008d12c634584b0894b0a3486f44739036240a238c639227502e605c913688b702e4375440d8ed2007a197d02d065d0fee31788e6875717b422d43a58bf611c21b0c82106c10c0e41083fa85f318a446d42f78c562582164c08d11c10b1e31a913484f7011449c424b82ae2fca11cc3031e2907be0eb8c4883ab18942ef81c282ff198c00c827a82df1dec58041698ad21f72092c601010e067208fc125023e3e6a098ccc301ef32fc3bc8cc0815b459431b8407097d029e240872d0202029c2b188050cad024e2c590c8804f25d4350401f8126009c00f80ad039e07340e58999136a03dc082c8190df902b600f86790cce02b43c88635074619e400f8667015a1e440f7824b004d02b600f8027012605bc31f84a5203607340e58833015a346408281310b2a092c4cd8179133a0f6c26285f10b2e1de48a7899322e62402098c4a5203621341644105934a1bf44e440318bda165c31f84c50dd1007e018801f0fb2009c0dd816f0c7220bc0b986ab0836041485381310746165452b8a530186159c2bc4131804e00c40e68853133102462eb88a6803f007c419801f1032009c04986a10122290401381d51329007e048801f148200c60e78026803f024c048816f003e19e401886671a32290c0988d3d072e0c8c2ca8a49148a1e4442682c902d61432098c027012207344ca4027812205bc0988169004e08e41638a410c720dbc00f80310cb205ac4d8888f064605fc52242c7826202440b481d9136108e6098809102d226c401388310471009e0b480910126009c09882c714a226c400f86790062199c526881b05f229243c8816b0ef2055c0ec82f720210be604881690126009c09882c714a226c42fa84a50bee406c31a876f0c92043417bc83314810b1e4d888c1047307645204169804e046c11c8093026205a42ec82c705fe16543268819106626d486d8708858f04c411c83ab106634f42088e188473024c098802705f2129424683e9074a06ac11c848d058e0bdc0ec876313910be601381690bca11e4414891482d3009c17c8027035608e404991190bd217dc0b482cb211e299c5308a690862135a0b4c093004e44642fb85fd0bd206ac11c813102de3c94847843102d210c424682c7104220e417bc1d9137d05a631f89c9152a28f45108e4514e22a942cb81770e2e1314400897d0c3d04c60138181026205a42ff840c82d3009c24d8131804e060404980910cea19e433385ff107e1e6c2398a4102d20bdc5178a4d03de18cc4108a490f22356432d85ed0ef2053c22d89310262186431b81c30382)) (q (ReplayFast.packedGroup 6 0x28c44bd853112fd11260ea8d191182223c03d8631188e399c75481a30f8e1c7c764863f0a0613142b381d31da634644608ea90be620cc18785950c323bc410588491c8236040bb86b2841b113c45c41d583aa2e643218c45181e1f1c2f2888f00f618c46218833041a2ffc0bd87a30892073468c817918520e8c2ca86150c2e19342ea85d70e16311c45a846d130230ec28185671de2213a385c833092212cc4068c3b17b21c4c0aec56702b9083662281cd02f20e8c30b8003188e1e7c6288d0104190756447807b0c62075c0e5823702f232c467187c70f7a33940ea870b194625ec32881f50d821f8c41983490b2a45ba3dec1cb19c632c43e382370bea075c0bc85e5111e01ec318882d0152331c0ea8ca302ee1e8c2ca849119b218fc2818567098a3bc442a45e58342068c65841d5839617943de40b9817207523eec32303a50bc63e390ed12d621bc10287930cba2f641788c4684b312848084083810609623c0c78119211f5e07980928f771eec0bc47d599c6072c62247c3839a2e6211bc23718851ef63c083d319211eee0e681d717311e665d981d28f2f073467245e587a617923c0cb9919ca338c4848ce08e171e0465143558dde0d52376c315092918f60c380f9038d13ee3d3866889c3112c2198e8e86e7438415c42758f921f1c76a420d87a62fb20cdc435089e3a3a0b9c42303361e243c687cb02e61c2c31e84fb04b208342ee837309c2141c3768625035209d23c9c44718ad1e165ff84db17d91da621f84431b751d967468e8b1b963a0c747875f8e2e11ca066c0c901991cb618a841717850b960e58cbe80f70b94414807a88f320f40e9407b85ca01ec4198e7a80f711e475d8ebd0e5a334453c8a7703b230cc0ed807b02f213246e9426b8fae09aa172c2e50e5a334423c8ebb0ebe39ec4608ebd10363ae23afc2e508f23aec4108eb885cb1cb466882e502f2430418780a90b2a3ac430c8e971d72213432684c50be230cc2ec81c3038210c406e80f31ba61d7c0ec8e7a8ebf1cb466884791d7623041058ebd1b0238cc3e287171242181e303836485cb0b943968cd103b639ec39bc4970b011cb61cc81cf1cf6072c1a98c3288f313cc191817905cb075c619426b835611e448b826b213105be350817880f705bc03d872282df073c668407b80f61c4c38b82e51d6101ee40e87c514f229dc0ec8c330e5a1ffc4bd81f500221cdc188816f1ba603cc2ca807a82df0c64697816f07c6381a39bc1d9186620743e2872d00261ffa396c4310872003472b471f83ae072c0bc90c119c91b8e31c8b788d23072c67245538aa62e9a347c257000e1eca310c635074516f62058409017218922dbc6190b3f082c70c44678bfe119a2c6c59f0b19011609e8045027514be297834700fa04f2172c0f50b06157c17286211e95164e3478a008a5f12a429742fd894e12a42ad801e818b1d5417e80c502750e1631483848abb1b8c60440a58db60292297c4a70502007a26fc72b003e1c7a00ec02b00390c4e31f9120852316745af42818b0615720c5c5930b4d052e0ad84ef025f42846aa4129864604bc094841f0295054e0ad862d222a13ba0a5cf1f031504be20f812903ae072c5658639074504a624b86391062251c20f830b0c96159409788f5020203cc06e836f1e3e04a463288310c720dbc4a3864b0aca107c2fb81d715c605e458f86c502a61ea4590412997de2f9c5578beb174602f4190807709d616dc094412f893e3c7c2de84150842107c4fd872d0c7220c418585f711ea192c2ec816d21ce251c0e186230422052c131812f1c2e344c0ab83131fe5052e31c88310c9615941b78db31a0a0a446d88dad00f21b140a58daf09821a42097c263089e407c82a84df050204bc297472d97e62f2c5f781a30f92113c62b879f071219a44bd881910ce2fac31c8d628e37075c595469183ae2c22148cdb102ae2f2a068c29101a119ee0d186698f92098c227863b8f7628122dec415083e20c431c8f1f17c6075c1878b1a898320c41cb44378896115c64341e98c7622bc0f485bc86fb056c0aa8c4685070df4141828b1fed0df67b682851ee5034621b80d105260df2068cf7b05123e3a01ec0a1098200f200dc02900360342140c28f0501006600c8de085030a0482c462788961822048c09105e508e648c8239038d01063488041116d186e3e290ab217118060d1893e8bcb009c00143eb800a0faa2c0c5bf0c3214ca2abc5810aae2e122c0c1cd1552155e0e581d71589154e5d484ad17550ad634482b48a170e6462a449991aa221c48543c58dee1f9210ac6190c2e0f1410a446d8ab6157438980dd1186200a0b8d17702e111ae3ef80e781ce3cd2233c1810339113624b85be886f0a448179057050e3e7a1e4c79f077f1de43c28ba084ef12641e441af84f2116c13b81af0c490dc621b850b06e2111c2298caa86e3259c64d426b8bba43c2128c319092908a680d88a104b902ce0598106842b0efc20741c58d0e092483d41b182360fb20c5c7091715029e2fb88ee804f160430087d30f96188c30b882b004e11b4053855704a209ac0e181c50bca062c40a8727003e06c408386d506e23862053c6010b02154c70c86011056009c11485d70c46029c00f83370b021f2c30b867b0429020e3e987d5041a020a128c7d30c02009c2ab882b0b02) (ReplayFast.packedGroup 6 0x110c089877b17da207c467898306ce1cb424a408d811a0d5c10b825e83a7162429f4151808207540208045012e05440cd8c0f00fa068c31988210f8e124461d863f1052076c8ab855102f201ec6148595061e0bfc28185670c32176477881c110ae03741b188e883370764020415183b2054403ec07d188905460ec8c0f188e1f240d18bd9088642f44bd838907ee07d44c0881f0f3e18cc34f86ef04c2303c5ec8c47034619a45e187c9088619040ed81790b2a43041a18c3b014601ec29885031172037416082cd109e30a48648ee9018e0f3c24240a38686033c136840706e5010604b8c1d05ca028c04b8c1d10521f7402780971c92068c0518045183a3a3431981d3012e392474687c709223a0c31f88291d1630742fa8dcb14be296c2ca830f0152455c17f86170c3220dc738807b0bae176471484c50a06159c4068207038205dc3d1885508521c74387827d0b32166c7758eed07da0e7c1cd839d043a087c1338265057a0d1c833902b00823b82051c045012e3a2c60e80a30fba025c0e98e8f1d163a344848df70f8a206c0d5879f0bea372c860811b1d061d94714871712f625f422a817703ea0a9c27f866d21b2348c3608219068e054403d87251e6a39c4134808d0ed9054620389491ce2176426281c11242037430340a3812e30743ee8e8f1c921f246e5819b03461e7c746863310361b6448488d1016225ec4be838903ea0a9c1fb82210fc609843b887770dde028c0c681d321820d0c74180c71ce222e403d826d019e0dca063d0b3080e186403d81c101ba14c2051cdcb1c92099c6fb80b103363a3c52f8a5b090a38a40bb85450ca2436469186af057a0cf41018845205221ec0fd4045808a054413a882903b901160228151046e07640a8404582a207540a8804500fb0c8c391404582a20c040a8804517661c8a022c1d9137a26fc6238c45181e2ffc320881f087e18cc3e287df034625ec4be89811306076c1c481f5054e0d9c0bc83f70d3e12542ca90c101e60ce41428c3b027a011409d8bc3019e031c03d80a30a06070442781a70b96170403e90d90cda09045d541518546206415a81dd02a10ad604b82a31d163a3c40d8e8d0fba3072151c0971d1630741908151066638a423c8177012e3a3c3cf86411c9219742708cfd0f9219444bd897d054e0edc1dd83590fba1abc0fa83890d06025c72481a314be296c15d8e8d0c661f8c1fb86d7108a226c44881d702f2430407983391d060cdc15a82a30652140c76e8848866f025c13f842a8667025c3cc8c1c864320a40ee82e4863717fc23f83b10caa246469f90b30c3a1564845430782f22ecc670413581120ccc0c080f308ce070409a83e3034e35ea180c83d0e45054604b8151197d09d60ec8237839e2e620eac1d9188505460e58c1c812f025c78f809710663464426857f0b2a08dc0ea809702a242fc1cc8ce319c2339464883df198d0756447807b02f202fc04b8151217e25dc879866502121cfc39c80150826142c0ea80d706363e747d08f5d1f461ed406f8af0846f0f8404b420f841e1d520a8c09702a2088e2268619048905f61b4897a82a3025c78f809702a232c4419822282a3025c0be8819109a16540bc857702fa054404b823719ca206c67042379032088e267884c82a3025c40c884d0b2a05e42bf85650bfe192430b8d19111e01ec00181510aee1f1c0ea81cd198e3364651850301c6111c47488f107121e4c180809b083a3242106c583060d05f604b817d106621342ca817907b6073404b8ca309b60f84648417d8bca025c447807b02fa05e42ff88331a32192442686170aca15fc10684b30f2d08360bc81090aee18c43e381d5039a331c66c863f0a06038c11141d5839a31f20bec353012d054633a84b2812f223c03d8151106607540be81ab08c20d7404b81c31a32311406e85d9185219342b285950afe05e461d850311d223c443a841302d22f0a0bec1d502a22e641cc883306461654622817d0c9a310c62385e908221d9c5f641d5906605440ea81ab08c2070c2ec864d0b2a074a0eac7dd02a205f420881cb0f0105f64168411002a0faa0a8c151064605e4224888f00f605440be832302f202fc31c88311ac60dbc46081d5046e30a46238c4318761f243cf8275041a2f6213ac32302f220c431c836f111e0cdc21080150136035c5d586a701320c8477b42378fba05420eac15102fa07543ee8c0e83ab0c8c0bc88c1111e01ec3ee8c47188613ac20f878482fb054419181790fba1f0a0a8c88f00f6075440c8151118208dc6228e6504ea074c1878619041638fc4608ed5218202a40be8ec71d4e1c946ee423782a207544608cf31032152c0e941518faa075411b81508893075c6074237903608da0a8c5e503aa223c0a8807a85e30d043a841518f7620641d185950152185c32685d705e22e646238c29092213a40018811101a30ec5ec8bff08621c4c262856701ca0542178c6911032165432685d70cfe0e8a0eac88f00f6075446088331a320bc46228e651daa3a9c13a81d321820c3c7688ec70c321e7c28184c50ace05f448f87171bb90bc60ea84490be60bc40e98c0e85e305e4447807b03a6310c2758bff0f0a0bc420e8bc289d73464614856d106611941d888f51ac6037461d850311d223cc370801509d62eaa2f9c8330a9514c632085030e2e))) (q (q (ReplayFast.packedGroup 6 0x87a235c1bd227a13cc020445f917a270415c42af8a060aba103c181040e195a1f5c6670cf20faa1aac3f706aa1f8a222c18121050e3669e817886e71f2410f42c98632315215ac6330c010abe2b388e8846f053c1c642338c6607e210fc717052e28c210ecdf1116238720dec0f11032087c0ec81db043a207411985b9037a2132119c0f1043e07640ed821d103a08da10ec81917021bf462541f783b208720cdc59501e60c3c30c864d0bb2070209ac1d9033503c615781db039e03c41c0813503ee17fc1198529056a0bac4a4850b1bbe39a475f8b7f2182068c3e482bd1d9508ce0fb85ff026a03c40ed82af05d608cc2bb8b7f06e62d22119c13501e2073c15784810a7d07de09a80f103b607641578abf182210e415a8323189104d607881db055e04d42ff81f7088a0ad411982eb16fd08ce07882af026a07dc22282b502b60e040e782330646142a119cdeb0bfe0e042d2848d2182046c1918ebf1bbe3b2c38b8b7b05923aaa0fbc1350bfe03c40ad8381039e076c157862d0b4a12343e68adb1bd6334c1918595067219942788ce70c8e1f140cb82b50fc2184c2f5848f12e633247fc90670a6a1dd40fb85b10a3241a209ac0f1039e076c0ec854508d608cc62440f1839e076c0ec82af0b4a12340788b2719262fbc6f58135218217fc7048db31c1e110c22f8ded099b068c3e482bc88bf36cc38b8e090302169408d9083029e2dec1648e0081e3117c07884f301e2076c0ec846a81e3073c0ed82af043e12342a585ff0b2214a42cc8adb08f2339c63f8cb3091237ac2ca87c519a60f8c32382bd127a0acc30a8cdb18de0c6426680f1068608c4820821b09bd166615785910a52152c0ed821f0c5a12342cc8b7f16921f140d183d70b3516b60fd86468b3717fc4a48b6b162a121446385bf01ba186429886470afe2dca2ccc5ff0b2a13ac323454d8bd6159c2a644eb8c3213ac2df45918a9617fc0e781db055e164456d847919ce32cc6f585950f8a334c3238615041a336c189897b0cba137a2c8c54b0bfe076c15786410c5a165c4a4857716fe2d245b583d70f8a068c59c87df12f62124189850116e6040489f45778bfe1f6c2ca90c68a97073c0ed81d9055e18b42d28abf1736304462490c103461f2421c8c3d0a962f6c518897b071207d418988d507ee1a7c61a8bc504c21bbc051454b83b6076455f862d055e073c5cd90c1187a304421c87c9034631242d2848d176630043ef897b071207d418983f70d3e30d413086ef014610aa22fc1db03b2117c279846a89bf0f5c652446b86462afa22fc1cf03b615dc22f84df16fd117e157854b088a073c0ed87c508d62b6c63f8deb19a60f8c159831908be3cd420b8c6e88d715f42ff81ab02361c044a48417055e1f140ed821f0b222dac59c846b1605164686083e303060acc7a682f70ce219dc51b8a1b14f6282c00e8a870b071cbc10d80c30e2e3e32222c431001a11122bbc54b039e076c0ec82af157e2e6c5ed8c492182110c3e28c3d1462260c1b386ed082e2f122a5c1cf03b6076415785450bfe1f3456d8ce705621f1466983d7194a1f7c4bd81f51e6a105c62e4545957e20f45cd453f856a339a119c2af0f8a08cc15a844317b5074e31b81d28a53110c21c8dc08a17324c6738445056913ae1eb848489bf15f46738a9b0e0212a607682f78302081c860801f09510abe10f848d03b2076c0e78c4b170233a415790c11d9a37ac2b785ff0c5a16942cb8e1b026a16541918ed70cca1dfc26f811b1cd6068c17b87c709d3133c4b544df8ade06042d2908309be0b261f3821781120d1c16487a50d9a085a26fc5a51d5a0154256856720e104d65d9813507cd0abe0c082070bfe2a7c550848d07ae137c2ca86470c3216fc242857d055e13861ce846689bf2a7c55084c8899f18fc49944a9855e00cc0b18466888b110c2228c7e890310e42228cb288f306840d18cb288c3076c56e435988860d62223c4471c4210d46de44499f2e3e141448fb8888f10ec2198dc287d7137c2548ae1003d0f3e221843f16150eee58b8b3b16ea1e9c1d743b78bd624421bbc1db155d0dce21c82b486d32ebc18f825481eb03d43804359891a10fc36f8c7486af2c6432e8b2a866f32b42568cae86672cdc646432983b23132190c1cf159d0c060ec8ab280db073c56e40078bce001c03642e583b22b02166c1db03b22b0a125c15b04950b063e481a30cba136c4bd8e0b0626384215eca31062625ea104c47b04110ad640e862d0efe3c6448842a3888610fc5e642859b5616b2133c76f03f1087e10f81db039e194c8aa826715b509f626285670a5622fa13ac82905c109960ed826484cf126c0c08b4916fe068c3e388290922455c42685330aa22dcc5b585650c322d842818313118a0702132c1cf15b509062568cc884432d2421a8b14843f076410f8221046f3124191821c8443077460887c7092230f441481db22ae154455f8c3518560c3c17f8567036a185c2eb8376843f073c5cd421d83b62afa10cc62d155e2ac410c8ab2842f085c2c8421982b60d3c8438f37114a171c2e2852883f718640e041d5973a0734560419b83b603fa0a8c1d903b62b0207fc1cf154d01f62408580808b03ec07f80328083011413a8040808b01040ea8151008201140cd807d188e0776414804e80fb01f43cf863317b2) (ReplayFast.packedGroup 6 0x37ac2ca83230bfe01ec32386310c2e186407a843d19c607e43b3894d0022328c2f88431088610e44b88185198e31f46588877011604e40ce834d046d03d62ff86470c3237ac03d879f103e060486087db0b7e070421880dd129a3b1c6ee85030e2e0a5c1b28ea709861684045882281130224279810c81130e042468089085103c60fd85328113031c00481db021a02240b085ed09de428c4ad80f122aa2b74410917922662b32078c0c70012076c086816109de05044b8890b0dfe3b8c0f0815b0c5a07241c086650bfe33ac56f89eb0b2a25244108d5901e20c0c04787b90f421e7437b86f50de2183c639865f03720d0c438851b05f6419a044c0c70012076c08681c9070219940c0849b023600343e68431043217b4316815b1e6e0d3411080f51bd6031c277890b06ce3b8c0f885ff0012165437e86471032184c30b87b901a6125436082470f36345c18885850112085c347825e84432e0c784854084331c0406e87cd0236126c2ff81db018e0e04004817912963b5472080f5011e2084764829f042e3aa42f882af0e0645e20e4c3810efa0de43bd91551da905860bc915519c904360ed8161021a07640e483230269072631c80c7001201043be83810392209441a864b0b2a08620e4c323158504360048381021a38620b0c381091a0fa4214810d83b2046c8998b9e81a718b40ad8b4680cb167433586770ce61ecc2f3806900ca0582004d13d001101b62fb8635117a034c36a82c680130024110810d001300241eb848d00da10a2086d0bb0b2a04d41868d3d103242ec004806d03b6031c0e4858f06021f1c08681d915862adc21c85f10cda1b141ea8aa8832718ac0c94357887a2bc218dc2fd0a1102061ab8080860b0c6c182403d851200f201dc03b09610cae19580c6840318ac10043618bda135a1abc4a707d502464128090838b00e40e2427b825609ea183c62d097d0bee34384a485df1c8438e8727003e19f2172c567093902b62c580ac832720840c942358c56196a119c5f506e903c611a80f0836b159c0da42019042458a02fc68700bd07de037881681ff159c5aa4009a176165400481db039e2b740ec830701fd044e1f18ac4801342ec2ca806d03b618d4089818102ca34f440c90bb0aca17dc06389490b1e15fc41484d1029e059c0048b3b16962e0c59481a305f50026063800916622cf41ef8b188013031c0048b65163e08045ae40098c66031c784880b0be207dc17281a30f8e10cc67a898f13222c8c5958357098a140c11988b90cda25ec4be891f0ee21ddc36286c300860e2442482a70e2a21146aa800907ed0b965a68b1b040310fc4a641f7968633d45904113a17616540ed82e50c6601b40ed8d3d103242ec2b285f7018e25242c7857f1052202c1808f0903461f1c0ec8ab11312261455c8ab715762b0c21982010a061c942f884c5046619b44bd897d123e1dc43bb86c50d860e240fa8849054e1c5442283f721da00262e5800921b104360ec81f680db0c34089811b03b601b408983610236076c69e90bb0c6a031c0e782ef018e163c4148ad3021a2b7a1b0c30d0226046c09a411382260d8418681db00d90d860ed8d3d103242ec2fb80c70442126c00687cd0e02391421880dd129216542c7857f16da2e0c58b8b6316fa2dd2110c1db21761654172411382260884183c0c7039e076c69e90bb0c6a16544148adf162608cc177c76f0ef60bbc56542218226073c0ed90bb0b2a0764553411383b634f440c90bb0c6a17dc06382210936060400687cd0e02059421880dd129216542c7857f09a23c240b3811316562c7c5908b2309022c22089c633018e1dec089808f16ca2ddc2f882af0e060d82110c1db217618d42ce8957060e16542c7857f03b22b0c55b8abb15622ae43e287df0e4a25fc5568363044220ea1cfc39f05dd095e1e58256863b2d3418e8dc2875b110c21c8bce821b17c408641398272103a175c2eb039e10ec56442eb99de2b3210fc1cf171d07de0638aaf15860f7c55b41bd915e0eb2063c1bd03ee01042ff80c705d63b42063c1f7037a1c8c10f81bd03ee01042ff80c715222a4c24682ff0b2a191c30c81cf19c21324133c4850b7d087e0fb81bd0e4606f406381f71c7a099c03d80410bfe0bfc2ca8ed3020a191c0e7843f0fbe1f1430c8ce113061f6c07a83671bb63b14128821f0566085c7524267929601020fbc0c70bee18d40ed90bb1a7a11ac1758595129220a40fb8b3916d62dfc5c082ef0c62099a235cd3d103242ec0e781db0bee031c17585951292163c2bf882903ee2ce456d8b2716d62dfc5b98b8116c2136c21f87c51692087c235450b98222fbc26d8c4a89bf31fc0718cda88d71f3458a42978e2e0a5c1d7430783561552132c39d08d5031e0de80c704ca076c0e7830688d70e7c12e42658c6a031c132818d08f62ecc0ed81f70e32061c0b2899f134203e21b9c1010e5615fc4694265861a0992110c0dd055d031e0de8221008217fc06389491d71031e23581bd04423b443198041030a376c0e78ce10236398c0d184350f8e076c0bc90c122aa04147628ed3018e087c752422192ae076c110830d1629088631a85f70c92206432381cf03b6123c08d830d0392163c2bf8b6b169208845c08b6106e62dca247c59515b507260c687b108fe20a432787110c4642c40e444818f8a)) (q (ReplayFast.packedGroup 6 0xb60168013011a02042218595001201043168597018e1e7c40f864103b22e7408d90c1182630fc0d187c9217a19a415e897b02ea30dc42486370e1a033c8b6408d8102110c01680c7001201042f680130f3e207c00881d917e22e748608c3f0c060ebc360898306ce094424a8baf06220c540ba8203011a30b414b8c370e1a033c05184171a1a074a044c1db162d00b60a88013810200b404485ff0c66031c40f8011001216543238619011e0f7400985bf08620e84468898306ce032c12883d71b61032e0c183dd1a1e27e40c482f68027031c195881f18fa3154221831900262342047c5950bfe191c30c881f0fea123404784850b7e121c1d088d118fa32444c183e306ce032a047c08f074210c40068358811f1f1440f876911a225ec4c181f506ce1a7c377808f18fa32441f180cb85921252047c5950bfe191c30c86131bd643043808183011e285c07a8db0811f207c3b4849506221fd40c091190632023c10b818b0eea27e4687857d0195023e0c087690fea023c40f849506220c643a986c10cda17c46ff83e31a55023e2ac85e70d6e0b0c3d940898012031c02081d90742110c1d682a302362e22016c0810012031c01681db02f20e842218439161900b60448009018e046c0ed8179005a2b22044c009018e076c0bc83cf074102060e781050112076c040862d018e17b4004810d011d04e61eb8ca6821b04348aa857719d5023e082808f0112076c040862d018e17b40088009091a17fc08691550b2a191c67584eb1c3904362ff8b8315ba1244414827503022dd4299884d16da154430c85650a062d8c8b381c101ba23a42a688f100de428c2fc8466820b073c09c810d020a02243028819072e02a48608089018e02042f6830f05fe185c30c85d70bb220340e0871301ba076461f8c2d186e1314157911d095a159c2734139820a022409c81d9043e2e7209cc10d020a023c04480810c5a0024246860503b2430461f88290b2a0bfc18791570152175c2ec86170c3230dc616880d038212b426285670e261c84076889920e61bbc497860b00ae12e434c842b06760fb2086c08902a104160448328811f073c04481db020a0044044808f021a046c1eb8c94821b023c04481db00221234086849b22aa2b72089c3e318b104365c18ceb154638740e488c6811f073c047410588ee2e0c41e8cea811f02240ec8c4d03ba2e72044c1cf0102076c0898089011e44e48aa80c7020a2b343d1819308ee2b3a082c82900f9023e04481130102076406381db001244e40478105171a1e8c0c98477171d041641e8206811f11dc09c40898226031c04081db0c5a0044044808f03f207ea047c105011e15dc654810d196d023e0828deb011e20843bc883d03c2325c4f487a3046a15f41d589230dee12b40a78c73199a16546db832e820b2b7c78487cd03262d32044c113010207640ed8ac3011220f45d981048227031c41080810ef2076c31685ed002200240b08113043208742ff8305030a08846f58237040222a44b9814f0a6a0f5c0ce85a901160cca11bc3d7190d088604081db02c2044c10c821d060a00441eb8aca843b02040ed8161022608640ec80c70ef218b42f685970022087410f8b89171e10d40d187c7040225ac4b9886f0a6a23542d48b87095612441368b97099e2e5210fc8290b9108763d881d9018e20843bc8aaf154e2ab4559818d08fe10d415a834d07a20f5411c42198432455410c80c7043a0c840868acc843b06043168597018e124441491570a66154430c81c101ba08745968b351666068c3e384e90401087641087790bda1e8c3c1819312b22d0c5a2827d168108660ec80c70272086410f810d1719086606381d90012081e860877910520bfc8ab80a9061e175c30b880d0e26081c41087a30756064c2ae420797fa2fec88e8bf882732ac40868ab28227058404081db226607640638011040e4554063801103b2081c24d88210ef217b45648acd05d62b2c09c83190225081e41087790bda07745c58b89171a10ec09c8315082e2e1a0b0c1db010200440b08207043207ee11081fb018e37ac0478081002208744b98535221214340a783d70b42381210ec0c710421de41eb821c84430f5c595421982c202040ec80c70ef2076c31685ed0b2e2b0c0448bdf182a43040d187c7040210d4620896b12e618fc43784cf109614d446a808f0a0216a45e486370b16033c4b44207818e20843bc862d0bda00442468105088e12142ff82190f4604e44918193063a053c65b8a4f14a2061c1034219967a32a46f48a3f118e061c25441618102076c0fc80c7002217b43bc882103b205843168009091a08642ff81e10f4608d43c1892312b6053c8518949011e143437b82690442105c64b42218bfe088420b84448443105c595421990422b0c5ef8d7f062a0c641d58bc9176212ac3d2826d219d07e600881f9023607ee1eb8c9683f3046c044416182c207843c1896506ce1254218843b001a320a0f0cb3d195237a451f8701039315f4254416197be301421d81398e621e0a086c7a30325041606381d91afe064c60a408983b22e7a040c0110012031c24680410bfe076c0bc91550b2a022454b8ce51c2e191c040861907ae16fc0c1848501eb15f417b4011839e0042044c1050d41004604481db018e0e04004848d103e1e7c06981790082) (q (ReplayFast.packedGroup 6 0x88c65b8ceb1952279c4f58c9719d2068c3e3834f011218cc3d1877b12d625c467a840506fe21bc1a888770b86171c2e083f907160ee436e8687047a1abc32c41398272058c0b986330f8a250404b85ed05ce24444b58be119ee2f8a0b9cc131806136c5f8416397e6312c6bf80d302bd0586086842882a31dfc09dc633001d043608684130f9a00246448c9b00121f346618cc50f4e17fc660876701a617c465f8cb90c6a274a086c413001230846118bf70f4e2f9460f876701a617c460e806992be305a032c06500d204341ed8428821b01a4004813b17ca2e2c5e58be317e62fc4105844f0c32069c5f7810d0306049209dc06902a204ec105818d08ca18640cf81c702e2058c6098bdd18921f2422790b912f6428c0b0416381ba18cc3e2816318222f6c227817283071dbc053809682e7223c5dd8c350a6230f20b1c6330ef6058c0074171989a305462581658112058e4b9853502c313bc0afc941012d05460048c0718422f44611844f026a307a034c00900d2046c0a883db191105461ed811b001231e46628cc10012046c66186330ef6003c4b58973040a14d43af84ef197a32fc2bf90ba80d301a408d8b8a80d301a408d813b973a2e7c5c48b9b0c661dec007896b12e6081429a875f09de2e5c04b857f0c6a17dc419864480d3002408d8b9080cb0194034813b044605440af8ca5044605440af8c9309b632ca0afc96d02c2329c0af8c9482c304940828ae882bf136c09a8cb482a333ac6548c83192e32dc31985af03462bac3bd8ce88277019477780688273142c60041358ef60492086cbe30c122fc2034c009021a01a464d8cab198a136c6444069890a34fc2df85ff0c32191c29981a90c3a06044a585950b1e1d342bf8749020e019c034806307ce179c233825f0ec244440b8410d8012301c5f28bf709b6308a032c41300c9041631a824480cb00240328105198101960868065026903d66f58009061a03d2032c00d0862060438085ff035600244a4806501eb3a4c7158e9100220c2407a4135821a044e0048c1e821b06ac086894b001a1c040c0843100ca002486d8f0f0226049474680d31bf50496319861a8227002486d8dfd01a63a3a032c59d08020192082c009193631e46618cc5020a322205ac00916b22c745ad86330ef603d2032c5ff223218d485d81650c4a15fc05a8065097904360048c2117ca2f445fb8c23020b18cc3bd845501eb42ac49340ef831a11fc3d88f50819717c426c40c98e1a161a063c5190945028e19e83e6811318cc1ff40138686033c8b54009839e0022008c62d0c6201ea004c011002613cc004402da16a140406e83648013004c4178323001201043168597018e190431c802d03b607646b187a915722aec04485031566068c88f408fa0e624bc7da40898832004a016c013064600b2040c60b00aa119a008c0110646004a00ed1410d6a1fca008c013003a020432981db0022076400984b5154d004604481db0012010431680c70bda004c00881d909221aac3e588250c721f642468aad130e2abc55b8abb02e6108c55c8175095a159c3d6831504c6427c4a988ed0ede22243f986ef052902260ed83008103004c27982cc803b004c27981d903b6004c09a824f1585004e0e78011003a02240478c9502720074047800919c6022400980810c82031c0518deb19aa032465a81a30f9242f44bd87c1062614041068cdc81930224051801d011e004400980c7010232540648113063e105c0ba40c9992a10fc40f8113092a233443c8deb1252332c2ca8339082e169a051c01d08c2023e0ed80c70012020400e801301121f342bb8723129606042ff8b4b16da068c3e490bd12f60c4c5ba8101038218642bf864681130074302801d002602245d9883d01e6076486080090082031c040881f138e300c61f8c13087e068c3e490bd12f6260c1898367186e12542c582b1062204ec2ec80cf019207041b481a70a5d02260a8801d8026020400e80890aee023c008800906560f5c648408f865637ac2ff87c5018e207c00880091946277c4f08c9100f60ce43ef83e312f625f462a81f510f23cd44948c6d198e022c8a185b502be03ba044c08100120222046c5ed0ef20a12044c32b0e4500b60ec801106ed0076040800906560102009c0810fea00442468013005a022400e8c81143e36d41eb88c701da0bdc0518186803b00b404485ff002600442ca8647003a32541eb8013005a02242ff85950c8e00740088c9507c6316418c80c70c261bf404084430fea12342458ca700d6086c820874b208e1b14665839d0f9d007630c8081088637ac063881f002200240c090c10b7e060c0e0801d02360f5c70a8def1c221334705401d81ba43046f580810fea004400480c7091a121404683e30afa3d3420b82f704aa19c433b8a7f151628ec4ff801d0b0502362218deb0f3e207c70a8e111c1617b438b86030a060a5c36083651c06130c04583948113004c044802d0026023400881db07ae2ca2046c02d002611842ff80c701021e7c40f87f5002200242468181118e44644a480dd03b62ca44d18b6d011a15fc323808f0c3201142df80a38afa1212047cb3b0302058c1f18467024a3d3457680ab0c16459c10d8f89036e3fc2046cb3b08862dd41dd87170a0625f41b282a70b9a0f8c27f8aec805b004c01681d917b9) (ReplayFast.packedGroup 6 0x19bc2ff88330aa21efc0e68b1f16462c9c59080c301fd071e0e0810506a6025c0ad883304fe035c0088665039a0de47dd80c30ee602345b641858392250404b816d0cca20cc0c2415182a204a40a881b790623c7c31c90af012e05b40ad81b7074609fc3d680d71eed06de41887a882a306dc08281c102a209fc0e3866504fe0d5c0e78c8c82a30704082815104fe19940e3835719aa073e41983530186035c7dd41c7a17e10b20a8c105012e056c31687c51222054404685c50bd625ac10287fd0862071c68c8cc8838f20cc2c041c18bfe071a0dbc941111e19940b68097106634640c28bf117de2fa45f383fb032f1fa4286418582b64044069c77f1a023122034c0b500ca01a4069410d801202f40618b5081a7002460f8be50f3e043489e827f085d02d603280d3030a065c05a41a98dee149a0cbc1b7020a07340e040b597e6061405a90af012e10540cb40b598962fcc0c28c4d0ef602d4332837d02da0962069c06501a62fcc64b80091bfa42fc0ec40d380ca034c0d481cf012e065c0eccf1f04fe10b20cbc15b0c5a312c60a84ef034622a4485814b189a1bfc61c81b9098202f456140d38352076c0ec81cf012e056c06985ff217e33a42f681970c1e052c0e38cd681a72e7c625811b1afe034a0edcf1f06ba2e7a0eccceb217e31320e7c94103530024611806984fe13cc217406580ca072c034409d8f8a097404e876f030f0ba44b841358686033c8b0406980ca01a43ec8175084213cc0048c1f0d42073455a406980ca01a40d4813500ca041404b818704aa09a42c685eb027624444b5820507b60e0c6a8418787b6025c0e681cf0826061c5948de71bde37ac16084a1084d061e1de8186839f073404b81cf08260d4c1bc8b27210204920e7c62d02b624443bf808d0bd604ec4b5820507062ce48a88e30826b01a409a81c997e22fbc31987c50f3e07241df809683931884384413580d204d412a8bc50c661f143bd87e112e614d427780970c420e4a09ac1cd026a025c0e48c4909de24042098205116a304a0e4c15b0c5a24443bf808d0b8a31442098c10826b188455f8ac1026a11442098ab2838f20cc17041a980ca01a40d48bf3036f0d4c0e68b2a8353019403481a9036e04140e0c3db012e0d4c5c08f0901a506de0e68064835301a46258c4d179207345618621012e0df445480f58826305205ac621039a2b0a034c069001237e435081cd163901a600480b1016a061403480f51d2205be350868c81eb10a43e28633001202c40d08643039a03d4184813b12d625cc42f8535129605bc2cb815b09de16c442581b90a2a39f20b7c16f1d1503d6004830d16ae1e7c09a877b0862116409d8b0f12d625c4198820510f211cc389827304562b94382895f169d01a60048c21183e18cc3e2879f026a1dec3f08c51086211644b5897312e2301c5e882050a6a21e4198847309de1c4c60e827304562e948ad8068816b061400483e9039a069c22b80b50d4203d20d3ce2b0d422cba0cec1cd165d06160048e9302bf1a847b7406582be01940b1c7d9084205d2032c15f00ca0614191800902c506160af8065227a0612039c07315ca01e45a7407380ea01cc68e4185831e01041918009030a064c0b2418ba17608a43319106830b00240eb8b5a82e700240eb8ad082bf01940b9815f030a324c64a8c970c66062c04b81570119062e31086ea830b057c0c28ce719d6064c04b862103ae2b720c2c15502be063c0c2816d0cca0d5c12c418582be1884374890903ae2b7a0afc18502be0d7c23283b103ae0e8c594415f9a3218cc0c2815f08ca046c1d881d71282025c2f7815703160a141d183788317386c4548df082bf06140c5819d1aa23574152845d02bd067631981d71282025c2f78157011a38046f28b2702ee1e9c860833f1c1e17446a08e088317386c882845d012e188438d4185830a075c0c484650762062c4a0809703260e8c5bf41938f3e1d5a0c5c3a3170506260c78eee830f390c26d8e6883071f140c1418582aa063c4a0809702da19943bf825883071f1c735417380ca05cc0048c89198633144848cc082e70b1408d842882e30c340b2c1d716ad058e0eb8b1c816b002405a8b568247075c85d859516b50196091806482c31c5c2b480e3076904e62678c1882471f640ba84f30842002460f8be518461e7c89e810d81a63072044c11b07d10196032810d04aa0024058813904d2022408281228113002405887cd07b6022209ccbc517922ed41ef8268821b0194086829c8247317c63983b718d9043612a842d001202c408690bf04d231bc62f8c730be224440af410d978a2f245c38bb5026a046c22a8bb680cb019408681390852048c1ed8b8f173a2e2c0b28b9a82470cb45d983db0e320824080819f02c2250404b816d0cca058c3168bf118922b040ad8d0109de3fe44858123212d058e2cb86330f8a058c5f78beb05ce25ac267888f17d1058e3bf891102b63fe42f68c11157e048c30f416187b605c45f94139821a104c2378009023632246618cc519821f143cf877b027625ac4b98971040a14d443c87fb09de1c4c65f833104e608ac629870512be32e2086c10d02c204e4044c163044602246428c871926325421b860902e502260c18ca7194a326404489730a6a13bc0b941838f4e136c65980d302e7041404b41638576))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc14482df20b900fe7e28fe504760a247e682df1fa100a608c854900522d4c028804d098e33ec0504039903220bc41988290e7a1d1c3a5874d006e02c401e834b05761ab405789f313de349c572811100721a1c06c803f1fbe1b4c14486f71f9e0b7c7e5805d044a224c0f1887f1fae3f8c439885b0d4607fc3ad80da807f139468e909d1a4215a42038d1e80372b944f882fd0a0a34840708c53129601cc27c85fd09fa01442f184cb0856006c01f80fc822320cc40c882f10521d1c3a5874d006e00f40578ae50222049c7e141119066206441788290e8e1d2c3a68037007a0d2c05780d9822e2b92057c0b1049202bc7e18fc7024e0272057c249069602c40579035022e02765ab8b5916b61b1437b879f169e2d4427c84b709560eac0bc405f80be0364088812102322b940f9809c82433d841498fe4822341dc1498fac813b04642a48b5716b22d6c58e8b530a0a131c5a880a1169e076c31785f102ce027206ccfc520663e0481c85490232146c5a9850516a1017e15d86ad02562b9406c822105be0794343805f02223f7c1498f5e8223139409086c91eb224d402e87b680bf2b9469380af02223ebc7c586f700be347c269894b00e507960f28fc302423d5a0f2c0af02223dfa06cc0d9050e0a247b180af1f5d04ae124824301b204ac0578fc105be3efa095d02105be07da06cc0d9015e3d5c1458fc681b33dfc1459034815f04642a484e516a6131c5a7403d8e9a00f405786f3026d02be01e8339006e1d343a587470e7a20a4419882f1032079409990bb042a14b4108812b004302bc22d8021111a02b406c42118162084483c8289207508566938d251a52348c84284730c5642aa108c261217614b41248fc9206e13940358dc51ce239dc7398e7505a20d82035d0b30bfa10ac10a806a83cb00f40e2c74d026d00f601b874d0e961cf44148833105e206401e82bf00a6434c12e84f901421bcc1158f6502423f82050cae516ae2d645ad8179169e1e7c3e285eb0e8100f64198037069602c43a6874b0e8e1cf4414882f103200f405081271fc1028640c882f106620a439e87470e961d34058834b022e00f65728b5716b22d6c29684730f3e0b7c4be8879007a41e481d828920c100f612486c5174240f45a781790dee13e425b8b50806f1d343a587470e7a20a4419882f10320cc41a182ad05320aac0048037007a08ac5ab8b5916b611cc4bd81f5014104ae8308249204d02865ac8b5b0f8a18cc1738071a17605e201ecfe71fc23d947e4812104922b9201bc27f006e08845728b5716b22c3c5ad806502561e7c3e28417045a2cfc16e81a30c7500de01b82d51a0e2c3c08c81111efe09247d64037806e2c3c167822c806f00dc7ee81211ec100de36d81e50d5a08447ef8f5f1f861a0401b80a1049200f40e2821b13e6349c694832705a621c43cf87c511a201c486e82a10cbe25ec137835b0ee221aa108c4e502423d5c1248210845b2b945ab8b0f16b61c5c5a984c70ac22d3c2ea85e30bc2176c36280071f9908ae08c81111f6108861108f9302323d6a110c11102423f3a095c2430476408a06ac12b230100a64cb8b53063623ec01480d48043198433180210461087e0048b0e843b2d6403b8e7484271b9c5f240b380ce02ca08bc117023a000200bc22f045a198400b821284371a1c12487ed0389086610c85631042207c5c14021804209e210ccb5b16b2206c5ab407380e62e92108c687042207120f1c1e30d5a1b4c35886c710fe220442d87710df1085e14d8a02842321ec4368f44841317ac2e842078dee08d2078c18101e108060b3804681bf080479d80df01ca2d4a100cad1197a038c63c41fb962203945b341f999a6090467041e1866e32c20eecccb095a338a0edc0731569076661b81d3839633520e7c0bd01862db20e4c3a9074e094a0e3c79f0f8a1e520dbc0090c6218cc73f419d9d221a846614161a01632ea022ca6514ce003438081810f9a10c40228dcf02c23a1a0c9c8d1124e330408d8e2a83171f1465f83c9198104d631691091216050437f89710372183c1734043834618cc32e844b12f6010c1c481f506aa06e2067c34304da101c38680cf03a604d487082b90a0e03cc8854189983a1de460f41858012067464d417d8cba112c0be41738012330c6558c9b19f204ea0a2c009198632ac65f8cc10c4e326a053c0090d9e2ad2034c00915a202fc65d406580d2019413f8009014e05140948425058a046c0e58c88828b01a40328185028a09fc217842d0312046c04b8157031e05ca0c4c18f1c31061669e814580ca09fc419842e814f01a40c7806502aa029c0a281850942062404b816d03ae072c1ec8497093e3fec0db818b03263b8c0f98c5a836f09fc10583b1033e188c1088fef03e60a340a982b28317123c37141899282029a0c2c145014e01a40aa818f00ca09fc21684a1023634f40b9c16d0cca40440e58356828b029c0c48068814f01a40328173030a09fc212811b031e0024053804103260702053c27f085e17dc17981b704fe10bc31c84250fa2063c3f580a704ba00a40a28291216645940c541c1839633020dbc15104fe046c212418584fe1094004811b039633120b9c2c500d105460e58172820b07cc1c740b584363e1a034c0b500ca01a408281b7025104160a88185038e07040828353012e) (ReplayFast.packedGroup 6 0x306a038c009105220cc4178819129601c404e804d1989027604e807081431624206873305f902762c4807300f342ec02040738d16055c00740718b122e4403290bb0073308c61087c50c66010402e81890bda071c19284570d8225cc5fb853507aa16a45d284ab09f200e2035c7790a1a428c0a0895b12e2168c1928e2f0236448a026c1d10d422d6a011c6a1033a32e465f8cbb0f8a008a01fc80f02d100f63148142806f30546178bc9188e065c8764023832e0c9200cc62f00f5003e2f687790c560a12000c829106620bc40c800101ba00240078e911d261f1400c803f198201940d083d71c56115c0fe817b1185006660f81c102ca0d1c1a181b10855003e00480010e9a1d2c3a38829106620bc40c8019007e42ec011833d06860ab400d800f006d008e01f90bb008210ac08d90db004600f41a3812d001e1174611403d8236436c85d80410eba00de01e8b5a8047006c1a383ec801f010431587790bda003c0e389730a6a16a425584f90a7a00e41e0855280330024000874d0e961d1c39e8829106620bc40c90bb00320d1c0ce86a1198a314c0988cbf0f3e1f1431985ed0a72023401b814f02ae1f3c5c84019a17601c408490e50046131c2ba804d0bfe191c30a801901d1013625d816b00d602c419e82ad055602842ab8039009a3d4c7888f551e363cac36986e70a8501ae02080731d2a308c113806a80e733fc020801b1e7a1f143bc862b064a25cc29a85a9039a058200dc01b16b101c685d82ed05c60cc4215842f016201c42ff86470c2e186480a40718082017c79e8029184602f4035c1570269017e3458c2080b72d6402d817880bb308c6108c1d00b71f1439d88d0807f1384214842f0236028a003c007038500662ad8537073a0062003c5d90c8d0006419882f00020d1c19e80090856001c5ab803f0e02014e0e68cc0807f00845ab400780020cf4419882f085e0f8c0034017839a330a003c001067a20cc417881910521d341a38335001210ac003801721764324020843100361de4092803d83ae308a00dc1d71841005e0eb80a6800f087c5ac8b5b1e7a0f34597845506c201c2000c009103220bc41988290e9a00046928d29000e34742f88d270f8a18cc69290bb1a4642140c382e6800f20bc40c88291066000439e87470e961d3400b801b15ca17f427e85e30bfa16b40e68c5280032064417883310521cf43a3874b0e9a005c00d8007000200f4785803f21760474050403f80023d547858549213a04745a9403d906620bc0038331002e1d34000881910521cf43a3874b003600fc85d80a1007a141401c8e730ad63a1201ec03d016100fe419882f000e0cc400b874d00022064414873d0e8e1d2c00d80b1080e00f606b810d1dfa3bcc08e809c800f2064417883310521cf43a3874b0e9a005c00d834b055a0a640038f551e923c2c77d8f31022a0b5410f40079066206441788290e7a1d1c3a5874d002e006c1a582ab0532001c85d80a1007237347818065082e1224242818d0b5a17fc010c1d7183d001e84e85fd09fa178c2f085db000e00842d680de80433c0411e8efe80370d0c00d8020806f1b143508cb880430d0c19c8009085e10ac0588021006e00fc85d8214804302c47a98f1b1e160a4c1448efb1e620ff401090bb1e7e3c9c16b805e806f00dc09b90bb00723a4401e83cd0e020fb201ece8b1ce63a4c6e68cc108b2072c60f8deb07ae24bc73e848b1b0900e63628038806f42742fe83950bc617842ed80070a5a00ec85a86a1006d00ee83e8dcc806f32f4662871718f1006e1cd842e802f002401b874d0e961d1c4148833105e206401e801b057e014c869825d09f2005c050803b009a349c6928d291a4634742f8862b038d013610e80771ce239dc02e8e72807700ec8428d1d09ca138c838403b80ee00e200bd0d309f2014c15f825d021e0ce401f801700be00ec7ee82d505b64174126904c8077434c15f803b1fca3fa47ec8689018d00ee86982d505b60b7401d824d0d360ff4823403ba0be00ec82d4017a1a6090c01c86c500f213942718c1f209217fc2d983d7002d00e67388e771ce639d4014c62b0ef217b485b401b807a00dc41980b10e9a1d2c3a3873d105220bc40c801b067200e409990bb007e00a402f805b05aa0b74026905d20de0ff412d405b9f8a3f9411d82891f9a00847e8404d8672017c09982d505b6013402d405f9b9a37446e78dcb00bb18ac2f681c680b7152482f903f007601ac82d892f125a14148318e871d0a1de4741404d80420134827803b20950136028821708b6198c0568684807f34946838d290d421c5c62990c11a4100a6124802903ee3f0c010806b20420b546e686c51b8900a61218249217613940148fbf004201ac7e08dc51ce239dc7398e7505a60d82014c4e5021e15242b888ff0d7242ec21580290376430408d81df1d0e3a1474190db08b900a6215854909ca090c12490bb021e067401486150abe426c74287631d0500e60e2801a805313941f8805b0a92029401482dd1b8a42746e440298052116c1fe840b08123b9c3124029a0263d0480f401b807a00dc41980b10e9a1d2c3a3873d105220bc40c834b00be00e40148d27007e3f7483b801b0dee347a01fc833103220bc414873d0e8e1d2c3a68037007a00e4014812715c900a6058834b00be00fc01490772066)) (q (ReplayFast.packedGroup 6 0xbdc0e78b59008a0c5c0428d2706963d3405a4039929639fc74680651c9a068c1eb8e951c9a1f240c085ff1c5a19744bd83131d0e15fc32385ad0c320404133403389420034011882f10320132011c82f1d21003601184a1103200e44148065001a00cc0038047103212840118039105200340198957000f18cc02085ed0ef2021c00781c7024a04ec0ab86c1086225cc29a80070b52306425584ad182e163c2fe84f50bc6423a043c77918460f04851811b12b6168c71740078b1218dc02087790356049421880068067008c01c800d103220a403287d909420004215803312ae011e85d8047000100ce89180650c661f6402085970bda0c944b58973040a14d41e08c23180e01743cf81c7015a11cc0d18a0508621b043898bd117660f541b983310132306c0648138801b2064414806503761284000894b01d6002c006811b082e10c405880331d1e01ec03fc7c5011500ce4a58779024a3a041038e2e801701941eb80652246016c7248e8f1c5205f41a681991d1e3924714865d12fa21e45308a5d030217fc3b583e31a4624a4738858f010e01fc2d6803301f21214005405b864a25c443c83d721b62e8201cc63300461f64250800100de206441480651d261f1402d8c1f03ae2d5c860830d1d0a00e40208e7d0b2e17bc0ab809d034606cc7258417023620f40588e2b1b9a1bdc0bb87a708aa151c0ca409d82ae165c3e28633099e2164480896b03720c1c28e897880b712844148e930f8a2064032802303760004075894b1d1639f402d800d082e10c4058808b81ce064a02dc94b030217fc03286331c96068c1eb8e4b0b2e39f474987c50c8238ac225865d12f607d4189884912f23a1428b850f0afe430407d85ad095e04042428fa480472064011882900c9008e41480f30fb2128440c8023031e02746628073008217dc31a80a28047016c07987d90942000440c809d172233140458deb01da008a04ec05b094211d4079405b89421f6407980011032016c0c781cb198a01cc02085f721762524023c58f073a011a02dc05b09420f5c053405b8942206402d8b91198a03ac04e40a1828a11a40b9405b81e61f642508819014e07345ad80a100b611a409240f3903220a403284a10382000425080f302220f5c60f4111838220a440c8595183e33047158e930bfe022c6f580ed0342115c0bd83830f4e1f147398e7d0c8e3a2c4bd85eb0c2a165c18989451d0a130c23640518ef20142085c1cb183d03f60e68cba81e7128435240ed9bd6022c10040eb8c6a0e7a074c00914a903860048cbe81b7002459f40d980122b4206ac009197103360048b4e818f2f2437d8d768127072c665404b856217642c5863721821f5c04980eb03860354025810a8173075c62640af989600dc61c40ad980e19745fb40a5839a339a050cad116b6115c597407996ae05e43be8b1c80e3304c2288b9c8087010c5cd406b8202306a028d0510781010e6258451182100fe0e68b50802733042708c1e8003206441788331052000400480131d223a4c032803f09c233040d081cd07ae2d5c0d38595027a115c1c1817b01ba230a01fce9100ca00fc0218171183d010e73e8c1f0c663a4c3e28e8b039633040eb8b570b2a04f486080dd01e63a146e6803b036a39cc0218e4b082e046c26e83ec8087068c056403f983e162485d80398c6e3a4c74887c51d16165c2f781cb198200e40b28e932182046c41e90b31d0a38ac01d8af91ce500e621581d7019e2d5a009c009000220a441988190072004c01f8e8100ca1384611804302460102021c82f105220cc74a88190142163c0358e76807f00e44148819007e1384032403f80a2004c01c8009000220a4419881900ca02941868635039200fc0d584170162035c85d857f0e8a03441fe840b017100fe01f8819105e20cc41480010012004c02880a50c6a01940e485f700720c342ce842b2176163c2bf874903ae2cfc0218b2f031a0f545728257047d00fe40c882f106620a4000800900260144052863500ca072401c830d0f8a1e7c60c8ab5217615942bf87450e92306c28183f517a201c420b80b1007e3cd2038c9b5136618d42fb842b180e010c5fb818d08f60f5438c863d00e22e92021c7c50896010c1e1812480e3117c17a823e80a300e40048829106620bc40c806509c201c4009882f106600240db88191052019473f879f0072000461080791c9a105c00d811b0b2a04fc09e90c1107a38b447580dd1d0e373c0bb80510a06115438b820906ca39d426185fd09ed01e600d859521823a1c0d187c900f238b409e8bb301ba373c056c44f0a6101e60d187c90cba006c4bd90c106263a1a009c009000220a4419882f103216244a580131d2a308c03c80a182ae04d40eb80bb027e2d6a009c0a1007220bc41488331296162400480011032004c85d80a58f8a1e7c3a180408027252c009806480e3010402fc30d0035004e53285890036252409f813d01da004c2ec80cd085606b41b6839d029900e60048829106620bc40c80710072057c66240398072017c31a839f00c9017e026806500be0276319818a80bf1a841eb81cd030a115c02d404d82de330a01cc039198a0134611403980be00e42fb8635013a2e44051c1d722ba3cf204ec1cb0d42029a01cc7c50082165c039862b064a2e4460c896b00ca068426780390afe) (ReplayFast.packedGroup 6 0x305a035c009000201ac69e8e8c80d7014c0168001001239fc00486fd1842055c03990c10152066c0438e7504e2373a029c065000e00b40008053082210740358b83169a2c1c5b790ed12e614d469e8d19012e14345b2406b800e00041c6802900ca014c1f0800700ca014c20e8175005a073c06b80011582055c1ce8f7680a70024003800116b60e34004802916b100665b58abf164e2dfc1bc81790c521f146bc4017a00e24bc305813e801734f41f94007800234f405580170016001c02984130306028404085ff012e165c0168019016a073423c81f90f7e01ac66d40b5800e088c04040ab9a32001a029c0ab00ca028405f8007010200042ff864d0aca025c00b87d9001610b404d90bf0dee34640e68053192502ae00383e1010102962678e9e8143001c00080810a661864005802d039a11346694081800e025c016801700321f6400580a1010202fc052841303ae30445f780d30346056c0dc885d1a3205042498c2a814b020405f87d90cca05b404b810f01ae075c5f780d302b63dd2050c007012e00b400b80190016104420e81830102346422086f7021e035c05f859703ae304461581a30ada12b40358c3d0afe3ea48a48fae8103075c61a4053999213c429340178016001c00b8f1f0446029200bc0070016025c016800103de1054210863902ea0dbc094815b03ae304461a8c2b034604bc6f9400b800e000400585ff012e193400b805300ca206c0508223017e15fc04080ff039a337a050c001005a073439b8cd6810334640e68ccc802f014c003800b0002025c00b85ff0c9a3c7c39b807f817e15942f68d190afe073403bc35703ba254c66e4053800e0f840054017800214cc30c8f1f005a11340e68cd48017001c087802d0002002c00b87d9082a107c210863906161b8c0b680d702ea025c1b785e90aca04a40608629004213bc0a989070c1a068c43e855d0a410086094877d02b238ec7ba849f03e21fbc7b440178016001c087802d0022010405f80170042206c3bc81d700a62fcc332816d0496054c7ba81a301ea035a029c1d70ef2206c0038411083a026c37b8cf10f8e1f944b985350a1a34646174021801602fc003802103ae008e0208bf11c32054c0cf81a104162e72010c0b9000e1074016810f01ae10440208597001602fc00881d718261f240d18d19185a15b4256806b187e15fc3c38077023e0d145d7401780160104003810f005a0194208841d01ae008405c8779002e031a010c02d021e001c032841d01ae002c05f804100220084016810f000e019420e80d7082200040eb8c13092e3e9c22583d3180500863e287790fc225cc29a850d04d2005e0168001018202d2005c007005a01ec0058415083e1084032809b025202f40eb81530346302a005c02d0016075c61c400b805a01ec00b881b0015005e01680290017075c61b4007805a0004003800b001234f473e8e8b00a6213407880dd0b1e15fc7398e85095a0abc2b98b708017001c2ff80010012002c1798001002e34f474740179d2a00040168e81017e21342c7857f1cee03fc744400b800e17fc00082f3000234f40048001000e00b401080c9004600b4003800100120084064807f019e005c00581cd07ae0282005c00b09c1005e05f8103002e000401680f1010213840558faa81930c24032881b00ba3a3473a8103017e17b42b689531a063a1a03fc0210012001c03f80239036005c0168001109a03c4270857f01ba01bc011407f805a043c004841701620434000800701ae0084073807f039a032203fc1bb0b0202042188fab00fe040a073ce7f00f61f1402d40cf9c8e39fc03d87c900b50326058802d0002330c07b80b58dee3eec7dc80ada2060dea010c0010aa1001e0048007004101762b7881b1cfd001e0048007005a00040eb8c191846301c3e486310346017440d8c210c721aac60b8d3d1ac6010460d8597095a01ae26788e516e1017600481d7000e301c0d1802d183202fc318810f000201940538d3d0082017431c842306de02c406b8c17095a3eac02b817f2292112202ec5971a7a308c3e48c2100ba0c94218844f12d623d45e884cf00d5028e0d184ce800f002401080011a7a002408780a30036075c0538c231036001a051c0011a7a0104087802d0c72106c20c836f0162035c0b681d718322f943d68c170dce1df42568f7512863dc204cc78b04510236262823281170024748408780123a1a042c0091985017e30787e4809b39d4757881f1d55011664a8045192d012e01380031c31011e0008d3c808b206c04640399a7a025a019cd3d008100b600087a880473a3473a8e870a9a39fa00cc62b0031003656e8ce31996335466e85ed018200f2000c00909420034417803900be00cc250800d004620bc01c8c210bea20a474a879f10320004037804102ae00b473f80451c9a006c860811b107a3a1c7168dcf0e2e05dc22a819509da16ea022c1a30f92006c8608e87062625ec32e8a051c5a2ecc6e7402d894200340118039006620a44178e950f3e20645328a67000218dc02281ab008e4304859804b107a25247438e75086210046e785d90af2131438b802c808f003441784a10072006a022c42b019e006a01cc4a1001a008c414882f1d2a1e7c40c806514ca000401980eb129639fc01c87cd0e02046c20b857d1b9e018c13d8e2d0162))) (q (q (ReplayFast.packedGroup 6 0x16541d18c350c9a18640e585d919a621841058dd509f638d2003c00700020e34016800b000e2dac0078001002a18e420f841508423c7c1b780651692026c55f804516c10056005800717022dfc3e285970c8200b45b58631001e000400a8d1916c217ac00c8abf0a6617fc30c87bf16e6140c26281b50fee113456d83db03422ce40bd885480332dac5b084ad16fe1f142d286310012063c0ab8307028225c4010866506f200640b687e50136401c37a834100ae227c25d8ff91fda403401a81468043104420e8b490136068c02d40158016001c2d2802d16d6003c0008065083a2c0c06b87730dee3ee468c8b6122921af2007c00b0012001c5ab8001001e3a2c2ca889c801f00240058001000e2d5c37e8c1f001600240168e7d000e2d5c00081570396330486080a91d0a39cc5bd819b0075002e0058639006e0e8c00580371e3e107c0008d3d02da025c0078421013604a418585e9082a001c01680d7002a030c0a5802103462aca00ac02d001600dc210800f013604a40008d3d012e056c3be84ef1216220c0828007002a2b9a01bc00b064600da029c5a50012055c10940518ace12b42d28b7b200a1c4c44f91490e9d01360048c170396035201bc00b001e0024003800116b60e343cf8639000214cc016800916a21aac06684ad0b4a17c431887d9156a055c183890711c600dc03c8b1d00c238ec362804d08e22d4a026c4ad0ace140c5bd917f12a60be40868694806f1064211805101b5002e000804d0dfa002c0168037009a18840088097000202a400780530ef20174038850d095a05044b880810b2a0d240448665049605b400b408988221074678809b0f8e0f12040c037009a188404b8053005a0004054800b001e017400880710a1a05044b884ad0ef2055c040809b083a0cfc332816d200e24bc3058a2681031bdc02f802880e3188404b8597015230bc2ca83c1039619344808ccd0bb243041658ea31caa1f1c051405d8c42025c2cb8e9d18720f040e583a31202335c30c90c104163adc71c863f0119014e005802d006e01343108011012e0004054800f1d863abc62684ad02ae0c1c48089070a5621f402986651c3a05b43be81cb200e33ac24f860b21820b947674053882210747368051813601160d180288017013400086fd001e206c01b804d0c42025c00080a9005a0144029866502da002c5f890ef004630b40ad80bb0b2a0d24256813f0c16401a005c00f006e01340288621012e055c00080a91036014c02e8df3120208143cf85ed0b2a0e8c1a4864d0c2a18642ea800b008a01c4040820d0ab61c4c0e58cb510d23202040c1cb19b901c66f9890711c612b4104819122fd0116310859e801700dc0268621012e055c6f9890710fa12b40b686650bda00b4008800f0002104c005809b018600a430681a10a4a10f40228ff9051e38ea02ec62103960e8c2db8cca80a7206c3cf8621012e165c0168011000202a4208841d0136030c0298c13185a068c3e48595074612b432686150c32175402e807100d630fc106855b17ba1c4c05b8c5680d7159c26788e5213d01762ca864d0bb243040cd81c3187e1afc5ee40538186055c02984ad005237cc30681a10346241c65a887d218214842b38e6080a7055c2cb8e5303461f240e58d551996216486084cf1d41014640d802d000230dc0288e5b0822002c0e94051874618640548e9b0f3e190431080970bda165c0e58cd52182066c1058eb51bae38dc262891310cd01360038001071a001c0268b830c6600b45b7800f006e00043bc8d1916ca1434256890710fa01442ff884d0f7e15945bb850301fe052488e851f01861b0438986ef05e2026a028cb8316de2d94286890b0dfe12b43bc85ed0b4a2b0c0ab80510cca2cac0b690071c76127c00a889f1ff22bbc123900c80a3104420e8b4d00d6026a026c00700020e34003800f10361e7c01b8d1916c6013459485a508fa00543628aec809b00b468c8b6316da104420e8b4b0136068c01483e1158100de0078009000e00b4000805d0432165437e889d008200dc74a8c230782072c4808cc50a564304054830f1d1239dc3268619055e17644ae403780120004007800704321bf42ca889d008200b40db805d103630840ab80a9009a040c6f9890100a202c401b8e4d082e072c0448cc2806f165c00481a30f92072c2678037198501460ab8df3120e21f400480c3005218340d085211986159c01bd0c11d0d003e032800f000e0c8c21187d902ea106431c841f001200b40008b5101b6068c35580cd04ca05e40148533156900a6256805a801f0194016800100a6003c0148411083a02a431080970102023c1f08037018e1bdc028408f8c42025c05480651cba1bec1f080ae8103188404b80a900ca05d47578ec31cda12b40d1805b07c2313202dc157025e0c1a014c00f00a60194004802d000215bc74a80471d1e00a437e8c228053002402886fb0dee177c727400f80a6003c3108097005200b4029800f0002019420e841107c205d4310809701521e7c2ca83a30c2a186402d80c309aa02046168c13095a19ec0478bdd0ace083461f408182ae024c6f981cb121632d437f806b8346355202dc1d91cb6066c33d8dd6801f014c016800100d6003c37e80010065003e3e281b700ca002400782e702ae25cc29a805b0012306428680738152) (ReplayFast.packedGroup 6 0x1c01680011a32003401583e10342190c2cb88c1018609fc24880210746165430b864d000612cc2eb8811101a10c4389803d00b603fc2868c0d09322f5a02dc63100b62f4a01ecc2d187e45a40ae8bdc8043030c0ea8779007a2aec613856d004100f607f8c4e8057025c00688c1018612441f08019972e2e7407f8b92801b072c46086310922055c00683a30b2a185c32685d7101a1c4c00c86f70ef20f0448581410dfe25c402f8d54803333745bd8cca801b16940c780c3001a075c56b80ff15a5004e00b80c304fe001c2488009005a000400c802b08561f2c35580651ce6392c7458e850bd600f40d1806f0052004c0899155009100ae00c80070056044c8aa849b009f0074024c0090d2d00ae00380190002013c0e5801d8012330200cc27f000e00b4000802b08561f2c3558065003216e40204019800200b413f802b0856001c00c8017009206ec00e4049818618c400486530d5612445c88c1b182e0c8c25a84ad156a2f4476f80e300b900ae00c8017000e00240008419005601244b7915504ca0e62024c0170032106401580070002013c022cd3d01c100ae00384770002030c13f8491001200b42d2802b0376010c37b8779008a455406b810901be3d8c0568f66808b002460d81cd01fe01cc55a4043801230840e6915516b100ae23b827f092200ac0278cbd172203fc8aa80d501ae036408480df0b1e01aa015c0850936308200cc01704fe0024003802d0002063c00c842b0f961aac03283230082075c59f8045169d00660c78017000e00b400084191a7a01040e58631001216940ab80190782241c4858551009e21f437f8161008500660278084802f001c01680171182006401581cb009201c661a915516d5012600b8019000e23040e6802b805a334a00cc017008e025c2cb84110092001c248802d000217b401580710c8601d403c87c700fa0e8c8aa80a90c2e30c46128003096613145fd8bd50f4605ec00c407d87c22ae203ccc0b22aa2d0a03ac049002e1044023809700560734038c017000e230401683e1172900ae00388c10c6609fc01680010ef20f040ab81cb1216050465786ff12e2075c0d187c703722b543f280bb0b2a0d2437780c500561d6200bc0490fb209fc0048007005a0004215801700e2306200bc00922aa126c00b40718012072c0278cba80930124016841f000e230466a8071039630da038c8c119aa45540e68b6c8093001c004802d01d239fc024878d0f120bbc0484049805a001c248801f01d21f2c31c80010fe60b6438383910b2500be3d1817b006100365ce8add1996339c03a800c805704fc02480d0803b18e43e5809f0922192400e85d30bae00ac01788a70dca3ca2012c00106de185c2c780070922007c25991310e5210ac8ba83310f5e1eac012820e80d715a47af406782ee1e8c0184063800e1244000807d01e21384031810707c6025200ec7cb0c7219242eb88a7228a1c8438e836b003901962fb878f013101860038491003e0004077864f0e22079c89c81eb0d76019c05983870fa6225c101833d0b55017613e88e480b31f1c02c405b984e09a4604850304c617ea02cc1a31095015e0e58c18802b34f400a403b801207346444037801203340eb8c16806b002400bc0fd16a100560bc81cd01c1003e0eb8b50801734f403d4007805a0004005800f000e02a431080970022165c00a80170c72107c20a84210dc628a4032809b0aca04a4061815b006a12b46f98907121621f437f909f00b2355201acead1d3e3944320850303461f2428986108043030c0d44017802a003c0038621012e0004054800b005a0d4c2ca8349006a19940b68021189230ac5f784ad02b61dfc00b4021801e001c1a98621006a05b433280210002165432685d90692005404b8597005a0044054800b02ae00dc25680511be62404483890b10fa1bfc01d80430136104c02c818300ae1904772877f1c3501660d184792182397a02bc0110372212c05d8511027e182c802404381861bdc4878d5480773b2c86082a8806f188404b85971d563ab470087c5123a072c4808cc921820b2c74f80a31ca100d6010800f000e00042ca864d0baa0e8c30a8353002a188404b8597005a0044054800b0822107404d80c3006a312c6248c1118561f140d184ad00d630f4860820d0ab60a045cd804317b61c4c06e8c5711760e2402c897b0b9e06fa01ac0c302ae00d425680291be618340d189071cd221f437b8524806b055c2cb8eab1d5a39443e281a303963554664885921820292010c00f000e0e8c30a8353002a188404b8597005a004400080a900160194208841d0042312c6248c1118562f143e281a3095a030c0358c3d21820834021893d17b500861d1861906a6188404b8157004237cc4808205006a09546b981ed2182082c6d381a30cba02746b2403582ae37cc0a089710052183c0d18f351cd100867558d8d1ca243b406181a3080500560038323005a002c760800f000e188404b80011d7e1f1400a83530b2a0e8c61a864d0c3217640108e09123a072c4808cd3040a4304430820b05963acc6ea8e351cb21e9c43340218c42025c00080a9005a3a642f586410b2e104420e8e590136072c66990c110c2082c7598dd51c6a13143d3817700330ecc3c94015805a002c760800f000e00040328411083a39646c981a306a6)) (q (ReplayFast.packedGroup 6 0x37a009c009197a01a406c8edf0aa20582005c0070002126c2dc8428800b0004019800b0012003c0038491005a00042d2805302da004c00281cb1836029c2a8859500a20132002c001005a001c00780090016004c2d2816d00a6124465e8b9102a2165400286ab00a20352002c007000210a400280208027009c32783e8801700240168c190002002c007802d0012001c0138001039632ec3278020801f0034007841d000e23040098c6f039a2c0c8aa83e48027003c0008039001a003c20e8411000e2304016801307c205d43bc809b04d214340a0897111620fba009c8c118d2072c5df91550d25003e0168009001a02c421181b7082e001c2488001001e39f40458e851c9618fc2818013003a01242ca9155113a307c00b804080270024016800f1cfa001c2488e850a0618fc00680b1082e392c211808b036e00040098c1f0066005e004859702ae01644808df30aa239ca007c02d001200340588423082e001c000800f002e455400d8d3d0731006e003800f001200340588423000200b420b8017031e006c0219155036e124400f8023039a2d4a011c5970012140c0e68b3f169e0694480850c803f001c0078009001a02c42118001005a105c00b818f00861de42d291550bfe06ec248858f06de009430b80df02120f5c8ba8371090617843d58fd50f221b2c87a401b800e4554004802d007d005e0db8491001234f40208597002e072c6108c1b180e140c0d2801a802f002402b400f805a002400680b10846001c2488001001e005c8aa8013010a32f4034804501fe154406a4013800e45540008012802f0004019800f005a002400680b1084606dc20b8007092200042cb80171842306c603863f0a06016400dc9010a1a154460b40178b2e003c0168009001a02c421181b7082e001c2488017010a32f465583c10c7e140c00cc0591201005e0ab85ed001200340588423000e124400080170b2a0c3c2e482ff068602a430b85d7101a1c4c00c83c11216211c00d81770af60654360806f0eb20adc09f401b9c4e2dec71140198012021c5bd8e74802f002400680b10846001c248800100c2075c00d855116a62cbc3bc8067006d003e0048007005a000465d800f18324554009c84d0b1e018a007c02d0012003405884231cfe001c000801300f60c3400740138012124473c863f0b2e0f0448085510b9239bc0468e24801b005c009827f000e00b4000802b0186006421690f3001a008c00f8d3d22aa199442680d700b61cd437b8fb7039a0de200fc463004e12cc001801f012e19940b681cb18922f6c5f78c0108a62252011c1a121e6030c460827f004634f48aa80970cca213406b81530e6a00ec37b853a8077025c03f8b28804706840618491003e025c0a981cb00462fac07f81cd17ce02a4557401fa1e61c7487585dd004e12cc13f803c801b005c0008007002609fc01580c3003210b48798713118212440068c9319b634f404b855102b62dec6644019800e004c0138017096609fc0168001082a3c7c3718323025209dc69e80910e6a035c04b816d1c26056c1418f6a801b00ac0618007002e2304009827f092200b4000842d21d6118c87985d70bba003400c8d3d22aa025c33283570aa2213406b85ed0aca1cd403b86f71f6d006638e80c3004e12cc460827f0922007c4d480830032025c44e86350c4206f4368806d0d3a1cfc01d40199a320062006c71d004e12cc13f818f008e063c06188c104fe169400681570cca0d5c0b680a901ae3dd2015c007005a00ac02e81cb039a01c202ec0070026009c00b84b300061244016800100ba3c7c37183230d5634f40488565012e1c4c02f81cb186101760038013004e005c259800304fe12440168001085a43ac879879b0e26072c02e8d3d22aa025c2a8884d0aca017c0e68b6680bf068402f815300cb0734590405f834202f47918b111a162d7202ec1a1004e12cc001849118622fa45ea8bfb01ca114c0bd81bf10ca032c8518c25039a13bc05486d102f1011e04b803d913a18d431081bd0da201b439f8735007706bc068402b800e005c5fa8007002e2304009802d191a334c01384b318f61244667827f000233543bd802b172a34f48aa866501ae2b5408487e701c63d9a015c007002e00040098027000600e4010c18f0b4a386200bc001005a001c009827f085e10940048021002e01248aa810a802f00040168007002609fc212842f000a11dc31c826b002e030c01081a10d56009c2488009039600a40a9896f0bfe455406b839901be04242ce83a503d21fbc7ab8f63051216f47ad4029801200ec5f2915516390086002863904d61aac2488009191232f46608cb9193618fc0108653172100863d1818f02aa05dc69e83c70081005e3558491001237d473c8e251b8e39bc65d817b01ca114c0d08e7d037e1e8c2f8886512c6428c5a884ef0b2a227403d4013807a068401480210026011c04b8597083e104400b80c30c62001c24880011a3200ac2ff91550c9a159402d86f700ba07345b9405d834218c40e685230f8e2d2202dc1cd16fd00ae6088c3d189200ac615403d8042004c02380970b2e107c20880071182005c0618631092232cc23c8ce71a32336c664802b8f8e1bdc2b385228053072c0108013008e025c20880071182005c23c8d1900523322010c013008e025c20f8411002e) (q (ReplayFast.packedGroup 4 0x4404b85510b2e000c00586430026016c00a877f039a2c0c5b98b610826140c1c28019169100560e68b26802707345b5400b8212199456d8357001607e426f80551fb5000e0008009000a21342a88d3d012e001c8aa800f004e12cc001800d02c62304248802d0026005400b81cd00362bfc59a84130a9e2d1200dc4ef2146256c480852b039a1df42f6801b02f61e8c2a787830062026c2098b4080372c2c8a38b30802f025c01d8779039a2c8c58c802f163d00560d0806509de24040e6886316222ccc0fd845322e1004e0028001001234f404b85ed109a15942a8800722aa003c0138003001a058c4608491005a10f40098015002e2b1c56684130a9e2b3a00bc0050002002469e8097005a001c248800f118245542a8884d0aca17b40068163087a004c00a84ef120e21f40ad8011017e01fc0a981350c1a068c04d85210826078200acacb191e0ccc3544013800a000469e8097000e003c0138003118200340168c69191a327c209854f195d002e649815b0212199456d835709be3ef2004c007001e00140008d3d00950016003800f000a002c0049155009d002600780050016001c8aa8001002a003c002800b000e45540c78491001200b400085a50c5a00d401484ef1202241c295887d002607342a8865316a62d3c21482af08ee) (ReplayFast.packedGroup 0 0x7005a0004248800d001e009c00288c102c612cc0048d3d22aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34011 : (runProg 6 (evenMask 217) (s34011,get4 s34011 0) p34011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3236,Z7270,(R u1 Z3 1)⟩,⟨Z908,Z4332,Z908,Z908⟩,⟨(R u94 Z1496 94),(R Z4999 u124 124),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2277 107),(R Z5622 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z178,Z3501,Z178,Z178⟩,⟨Z1096,Z4644,Z1096,Z1096⟩,⟨Z1618,Z5233,Z1618,Z1618⟩,⟨(R u49 Z2523 49),Z5767,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z346,Z3707,Z346,Z346⟩,⟨Z1192,Z4807,Z1192,Z1192⟩,⟨Z1890,Z5325,Z1890,Z1890⟩,⟨(R u120 Z2762 120),Z6734,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3885,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1307,(R Z4902 u124 124),Z1307,Z1307⟩,⟨(R u112 Z2084 112),(R Z5470 u124 124),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2966,Z6941,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3277,Z7417,(R u65 Z24 65)⟩,⟨Z957,Z4416,Z957,Z957⟩,⟨(R u94 Z1560 94),Z5019,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u109 Z2326 109),Z5662,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3557,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,(R Z4728 u124 124),Z1127,Z1127⟩,⟨(R u94 (R u92 Z1664 92) 94),Z5251,(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,⟨(R u113 Z2555 113),Z5800,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z3739,Z366,Z366⟩,⟨Z1213,Z4830,Z1213,Z1213⟩,⟨Z1965,Z5375,Z1965,Z1965⟩,⟨(R u120 Z2818 120),Z6794,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4040 u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u92 Z1347 92),Z4937,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5497,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3007 43),Z6980,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,Z7504,(R u1 Z43 1)⟩,⟨Z996,Z4516,Z996,Z996⟩,⟨Z1580,Z5041,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5697,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z263,Z3608,Z263,Z263⟩,⟨Z1151,Z4749,Z1151,Z1151⟩,⟨Z1782,(R Z5274 u124 124),Z1782,Z1782⟩,⟨Z2628,(R Z5836 u124 124),Z2628,Z2628⟩⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨(R u120 Z1242 120),Z4850,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1994,Z5420,Z1994,Z1994⟩,⟨(R u120 Z2877 120),Z6860,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4109 u124 124),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u92 Z1389 92),Z4959,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2210 43),(R Z5539 u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3078 u28 28),Z7069,(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z7624,(R u1 Z104 1)⟩,⟨Z1042,Z4568,Z1042,Z1042⟩,⟨Z1601,Z5210,Z1601,Z1601⟩,⟨(R u113 Z2506 113),Z5736,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z309,Z3654,Z309,Z309⟩,⟨Z1176,Z4784,Z1176,Z1176⟩,⟨Z1850,(R Z5300 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z6209,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z3862,Z489,Z489⟩,⟨Z1278,(R Z4873 u124 124),Z1278,Z1278⟩,⟨(R Z2047 u111 111),Z5442,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2921 113),Z6896,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4232,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1451 92),Z4979,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2238 107),Z5590,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3181 u30 30),Z7160,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3244,Z7277,(R u1 Z8 1)⟩,⟨Z925,Z4344,Z925,Z925⟩,⟨(R u94 Z1500 94),Z5003,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2308 45),(R Z5629 u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z184,Z3519,Z184,Z184⟩,⟨Z1102,(R Z4664 u124 124),Z1102,Z1102⟩,⟨Z1622,Z5237,Z1622,Z1622⟩,⟨(R u49 Z2527 49),Z5773,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z350,Z3713,Z350,Z350⟩,⟨Z1197,Z4813,Z1197,Z1197⟩,⟨(R u109 Z1931 109),(R Z5337 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2773 120),Z6742,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3975,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1327,Z4923,Z1327,Z1327⟩,⟨(R u120 (R u112 Z2089 112) 120),Z5474,(R u120 (R u112 Z2089 112) 120),(R u120 (R u112 Z2089 112) 120)⟩,⟨Z2979,Z6952,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 (R u112 Z3298 112) 120),Z7426,(R u65 Z28 65)⟩,⟨Z962,Z4447,Z962,Z962⟩,⟨(R u94 (R Z1568 u78 78) 94),Z5023,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u45 Z2334 45),Z5666,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3569,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1131,Z4735,Z1131,Z1131⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5257,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,Z5806,Z2574,Z2574⟩⟩,⟨⟨Z376,Z3765,Z376,Z376⟩,⟨(R Z1225 u56 56),Z4836,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1975,Z5381,Z1975,Z1975⟩,⟨(R u120 Z2822 120),Z6803,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4054,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1351 94),Z4944,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2176,Z5508,Z2176,Z2176⟩,⟨(R u43 Z3019 43),Z7016,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z7546,(R u65 Z64 65)⟩,⟨Z1005,Z4532,Z1005,Z1005⟩,⟨Z1584,(R Z5054 u124 124),Z1584,Z1584⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z5711,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z277,Z3614,Z277,Z277⟩,⟨Z1155,Z4770,Z1155,Z1155⟩,⟨(R u107 Z1818 107),(R Z5282 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2651 u56 56),Z5842,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u120 Z1247 120),(R Z4856 u124 124),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2006,Z5425,Z2006,Z2006⟩,⟨(R u120 Z2883 120),Z6869,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z776 u111 111),Z4116,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1394 92),Z4965,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2216 43),Z5544,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3121 45),Z7079,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,Z7683,(R u65 Z127 65)⟩,⟨Z1063,Z4588,Z1063,Z1063⟩,⟨Z1606,Z5214,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z5750 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z323,Z3675,Z323,Z323⟩,⟨Z1180,Z4793,Z1180,Z1180⟩,⟨Z1859,(R Z5311 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2725 113),Z6353,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3868,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1283,Z4877,Z1283,Z1283⟩,⟨Z2053,Z5452,Z2053,Z2053⟩,⟨(R u113 Z2934 113),Z6902,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4250,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u92 Z1462 92) u124 124),Z4983,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2242,Z5597,Z2242,Z2242⟩,⟨(R u94 Z3193 94),Z7165,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3260 u111 111),Z7292,(R u1 Z14 1)⟩,⟨Z931,Z4364,Z931,Z931⟩,⟨(R u94 Z1546 94),(R Z5009 u124 124),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 Z2312 45),Z5636,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z188,Z3525,Z188,Z188⟩,⟨Z1111,(R Z4682 u124 124),Z1111,Z1111⟩,⟨Z1634,Z5241,Z1634,Z1634⟩,⟨(R u49 Z2531 49),(R Z5786 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3719,Z354,Z354⟩,⟨Z1201,Z4818,Z1201,Z1201⟩,⟨Z1947,(R Z5349 u124 124),Z1947,Z1947⟩,⟨Z2785,Z6759,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z570 16),Z3999,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u94 (R u92 Z1334 92) 94),Z4927,(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨(R u112 Z2093 112),Z5480,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R Z2993 u124 124),Z6963,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u112 Z3306 112),Z7442,(R u65 Z32 65)⟩,⟨Z985,Z4472,Z985,Z985⟩,⟨Z1572,Z5029,Z1572,Z1572⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5677 u124 124),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1138 94),Z4739,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1754,Z5262,Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z5817,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z386,Z3773,Z386,Z386⟩,⟨(R u120 Z1231 120),Z4840,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1986,(R Z5394 u124 124),Z1986,Z1986⟩,⟨(R u120 Z2867 120),Z6813,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z665 u78 78),Z4080,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1371,Z4951,Z1371,Z1371⟩,⟨Z2180,Z5515,Z2180,Z2180⟩,⟨(R u107 Z3044 107),Z7024,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,Z7558,(R u65 Z68 65)⟩,⟨(R u92 Z1020 92),Z4552,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1588,Z5195,Z1588,Z1588⟩,⟨(R u49 Z2491 49),(R Z5722 u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3620,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1162,Z4774,Z1162,Z1162⟩,⟨Z1833,Z5286,Z1833,Z1833⟩,⟨Z2681,(R Z5860 u124 124),Z2681,Z2681⟩⟩,⟨⟨Z469,Z3835,Z469,Z469⟩,⟨Z1258,Z4860,Z1258,Z1258⟩,⟨Z2021,Z5431,Z2021,Z2021⟩,⟨(R u120 Z2888 120),Z6873,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u16 Z782 16),Z4206,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1412,Z4969,Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z5550,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3141 109),Z7102,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z148,Z3488,Z7821,Z148⟩,⟨Z1068,Z4616,Z1068,Z1068⟩,⟨Z1610,Z5220,Z1610,Z1610⟩,⟨(R u113 Z2514 113),Z5755,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z333,Z3682,Z333,Z333⟩,⟨Z1184,Z4799,Z1184,Z1184⟩,⟨Z1870,Z5315,Z1870,Z1870⟩,⟨Z2742,Z6669,Z2742,Z2742⟩⟩,⟨⟨(R Z510 u78 78),Z3876,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1292,Z4883,Z1292,Z1292⟩,⟨(R (R Z2074 u48 48) u56 56),Z5458,(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,⟨Z2947,Z6910,Z2947,Z2947⟩⟩,⟨⟨Z883,Z4274,Z883,Z883⟩,⟨Z1466,Z4989,Z1466,Z1466⟩,⟨(R u43 Z2250 43),Z5607,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u94 Z3204 94),Z7208,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,Z7406,(R u65 Z20 65)⟩,⟨Z936,Z4400,Z936,Z936⟩,⟨(R u94 Z1552 94),Z5013,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u109 Z2317 109),(R Z5650 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z192,Z3547,Z192,Z192⟩,⟨(R u94 Z1123 94),Z4692,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u94 Z1653 94),Z5247,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2551 113),(R Z5793 u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3733,Z360,Z360⟩,⟨Z1206,Z4826,Z1206,Z1206⟩,⟨Z1955,(R Z5370 u124 124),Z1955,Z1955⟩,⟨(R Z2809 u56 56),Z6787,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u92 Z605 92),Z4012,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u94 Z1338 94),Z4931,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5491 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2998 u124 124),Z6974,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z7479,(R u1 Z38 1)⟩,⟨Z990,(R Z4504 u124 124),Z990,Z990⟩,⟨Z1576,Z5035,Z1576,Z1576⟩,⟨(R u112 (R u109 Z2358 109) 112),Z5686,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3593,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1144,Z4743,Z1144,Z1144⟩,⟨Z1778,Z5268,Z1778,Z1778⟩,⟨(R u113 Z2613 113),(R Z5825 u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,Z3800,Z402,Z402⟩,⟨(R u120 Z1237 120),(R Z4846 u124 124),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1990,(R Z5415 u124 124),Z1990,Z1990⟩,⟨(R u120 Z2872 120),Z6824,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4092,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1384 u28 28),Z4955,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2202,Z5522,Z2202,Z2202⟩,⟨(R Z3074 u28 28),Z7033,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7608,Z88⟩,⟨(R u92 Z1030 92),Z4564,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1592,Z5206,Z1592,Z1592⟩,⟨(R u49 Z2496 49),(R Z5729 u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3639,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1166,Z4778,Z1166,Z1166⟩,⟨Z1841,Z5292,Z1841,Z1841⟩,⟨(R u49 Z2693 49),Z6006,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z475,Z3858,Z475,Z475⟩,⟨Z1267,Z4866,Z1267,Z1267⟩,⟨Z2041,Z5435,Z2041,Z2041⟩,⟨(R u120 Z2892 120),Z6887,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4220,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u92 Z1444 92),Z4973,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2230 107),Z5565,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3158,Z7153,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,Z3495,Z7843,Z161⟩,⟨Z1091,Z4628,Z1091,Z1091⟩,⟨Z1614,Z5225,Z1614,Z1614⟩,⟨(R u113 Z2518 113),Z5761,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3688,Z340,Z340⟩,⟨Z1188,Z4803,Z1188,Z1188⟩,⟨Z1886,Z5319,Z1886,Z1886⟩,⟨(R Z2755 u56 56),Z6725,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u43 Z528 43),Z3881,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1302,(R Z4891 u124 124),Z1302,Z1302⟩,⟨(R u112 Z2080 112),Z5464,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2958,Z6933,Z2958,Z2958⟩⟩,⟨⟨Z904,Z4290,Z904,Z904⟩,⟨(R Z1491 u30 30),Z4993,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2270 107),(R Z5614 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3220,Z7236,Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,Z7271,(R u1 Z4 1)⟩,⟨Z920,Z4337,Z920,Z920⟩,⟨(R u94 Z1497 94),Z5000,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2297 45),Z5623,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z179,Z3503,Z179,Z179⟩,⟨Z1098,Z4648,Z1098,Z1098⟩,⟨Z1619,Z5234,Z1619,Z1619⟩,⟨(R u49 Z2524 49),Z5768,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z347,Z3708,Z347,Z347⟩,⟨Z1193,(R Z4810 u124 124),Z1193,Z1193⟩,⟨(R u45 Z1892 45),Z5326,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2764 120),Z6735,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3886,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1315,Z4903,Z1315,Z1315⟩,⟨(R u120 Z2085 120),Z5471,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2967,Z6942,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z3292 120),Z7418,(R u65 Z25 65)⟩,⟨Z958,Z4440,Z958,Z958⟩,⟨(R u94 Z1563 94),Z5020,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u109 Z2327 109),Z5663,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3559,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1128,Z4730,Z1128,Z1128⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5252,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),Z5801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3741,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,Z4831,Z1222,Z1222⟩,⟨Z1967,Z5376,Z1967,Z1967⟩,⟨(R u120 Z2819 120),Z6798,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4042,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1348 92),Z4939,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5498,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),Z6981,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,Z7507,(R u1 Z45 1)⟩,⟨Z999,Z4520,Z999,Z999⟩,⟨Z1581,(R Z5044 u124 124),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5705 u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3609,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1152,Z4750,Z1152,Z1152⟩,⟨Z1784,Z5275,Z1784,Z1784⟩,⟨Z2636,Z5837,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z414 1),Z3818,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 Z1243 120),Z4851,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1995,Z5422,Z1995,Z1995⟩,⟨(R u120 Z2879 120),Z6861,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4111 u124 124),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u92 Z1390 92),Z4960,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2211 43),Z5541,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3105,Z7076,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z7625,(R u65 Z115 65)⟩,⟨Z1044,(R Z4580 u124 124),Z1044,Z1044⟩,⟨Z1602,Z5211,Z1602,Z1602⟩,⟨(R u113 Z2507 113),(R Z5740 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z310,Z3656,Z310,Z310⟩,⟨Z1177,Z4786,Z1177,Z1177⟩,⟨Z1853,Z5301,Z1853,Z1853⟩,⟨(R u113 Z2718 113),Z6225,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z499,Z3863,Z499,Z499⟩,⟨Z1279,Z4874,Z1279,Z1279⟩,⟨(R Z2048 u111 111),Z5444,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2924 113),Z6897,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4244 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1453 92),Z4980,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u107 Z2239 107),Z5592,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3182 u30 30),Z7161,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3246,Z7281,(R u1 Z9 1)⟩,⟨Z928,(R Z4358 u124 124),Z928,Z928⟩,⟨(R u94 Z1501 94),Z5004,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2309 45),Z5630,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z185,Z3521,Z185,Z185⟩,⟨Z1105,Z4666,Z1105,Z1105⟩,⟨Z1623,Z5238,Z1623,Z1623⟩,⟨(R u49 Z2528 49),(R Z5776 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z351,Z3715,Z351,Z351⟩,⟨Z1198,Z4814,Z1198,Z1198⟩,⟨Z1939,Z5341,Z1939,Z1939⟩,⟨(R u120 Z2774 120),Z6743,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u107 Z556 107),Z3976,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1329 u28 28) u30 30),Z4924,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u112 Z2090 112),Z5475,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2989,Z6953,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3299 120),Z7428,(R u65 Z29 65)⟩,⟨Z967,(R Z4458 u124 124),Z967,Z967⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z5026 u124 124),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u45 Z2335 45),(R Z5669 u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3570,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1132 94),Z4736,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1731,Z5258,Z1731,Z1731⟩,⟨Z2575,(R Z5814 u124 124),Z2575,Z2575⟩⟩,⟨⟨Z380,Z3767,Z380,Z380⟩,⟨(R Z1227 u56 56),Z4837,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1976,Z5384,Z1976,Z1976⟩,⟨(R u120 Z2823 120),Z6806,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4056,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1352 94),Z4946,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2177,Z5510,Z2177,Z2177⟩,⟨(R u107 Z3037 107),Z7021,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,Z7547,(R u65 Z65 65)⟩,⟨Z1008,(R Z4544 u124 124),Z1008,Z1008⟩,⟨Z1585,(R Z5055 u124 124),Z1585,Z1585⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R Z5714 u124 124),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z285,Z3615,Z285,Z285⟩,⟨Z1159,Z4771,Z1159,Z1159⟩,⟨(R u107 Z1819 107),Z5283,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2666 120),(R Z5850 u124 124),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3825,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1248,Z4857,Z1248,Z1248⟩,⟨Z2017,(R Z5428 u124 124),Z2017,Z2017⟩,⟨(R u120 Z2884 120),Z6870,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4120,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u92 Z1395 92),Z4966,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2218 43),Z5545,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3134 109),Z7089,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,Z7687,(R u65 Z128 65)⟩,⟨Z1064,Z4596,Z1064,Z1064⟩,⟨Z1607,Z5215,Z1607,Z1607⟩,⟨(R u113 Z2511 113),(R Z5751 u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z3677,Z328,Z328⟩,⟨Z1181,(R Z4796 u124 124),Z1181,Z1181⟩,⟨Z1862,Z5312,Z1862,Z1862⟩,⟨(R u113 Z2726 113),Z6377,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3873,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1284,(R Z4880 u124 124),Z1284,Z1284⟩,⟨Z2056,Z5453,Z2056,Z2056⟩,⟨(R u113 Z2937 113),Z6904,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4251,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u92 Z1463 92) u124 124),Z4984,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u43 Z2244 43),Z5602,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u94 Z3197 94),Z7172,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3261 u111 111),Z7398,(R u1 Z16 1)⟩,⟨Z932,Z4384,Z932,Z932⟩,⟨(R u94 Z1547 94),Z5010,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u109 Z2314 109),(R Z5640 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3534,Z189,Z189⟩,⟨Z1114,(R Z4684 u124 124),Z1114,Z1114⟩,⟨(R u16 Z1635 16),(R Z5244 u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2532 49),(R Z5787 u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3721,Z356,Z356⟩,⟨Z1202,Z4820,Z1202,Z1202⟩,⟨Z1949,Z5351,Z1949,Z1949⟩,⟨Z2787,Z6763,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z576 16),Z4004,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1335 92),Z4928,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u120 Z2094 120),(R Z5485 u124 124),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R Z2994 u124 124),Z6965,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 (R u112 Z3310 112) 120),Z7474,(R u65 Z34 65)⟩,⟨Z986,Z4484,Z986,Z986⟩,⟨Z1573,Z5030,Z1573,Z1573⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5681,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1139 94),Z4740,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1755,(R Z5265 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z5820 u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z395,Z3774,Z395,Z395⟩,⟨Z1233,Z4841,Z1233,Z1233⟩,⟨Z1987,Z5396,Z1987,Z1987⟩,⟨(R u120 Z2868 120),Z6815,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z4082,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨(R Z1381 u28 28),Z4952,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2199,(R Z5518 u124 124),Z2199,Z2199⟩,⟨(R Z3047 u124 124),Z7025,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,Z7566,(R u65 Z69 65)⟩,⟨Z1022,Z4556,Z1022,Z1022⟩,⟨Z1589,Z5198,Z1589,Z1589⟩,⟨(R u49 Z2492 49),Z5723,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3632,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1163,Z4775,Z1163,Z1163⟩,⟨Z1837,(R Z5289 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z5861 u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z470 14),Z3842,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1260,Z4861,Z1260,Z1260⟩,⟨Z2022,Z5432,Z2022,Z2022⟩,⟨(R u120 Z2889 120),Z6874,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u16 Z783 16),Z4208,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1440 92),Z4970,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2226 107),Z5560,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),Z7110,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z158,Z3489,Z7822,Z158⟩,⟨Z1070,Z4620,Z1070,Z1070⟩,⟨Z1611,Z5221,Z1611,Z1611⟩,⟨(R u113 Z2515 113),(R Z5758 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3683,Z334,Z334⟩,⟨Z1185,Z4800,Z1185,Z1185⟩,⟨Z1877,Z5316,Z1877,Z1877⟩,⟨Z2744,Z6713,Z2744,Z2744⟩⟩,⟨⟨(R Z511 u78 78),Z3878,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1293,(R Z4886 u124 124),Z1293,Z1293⟩,⟨(R (R Z2075 u48 48) u56 56),(R Z5461 u124 124),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨Z2950,Z6913,Z2950,Z2950⟩⟩,⟨⟨Z894,Z4275,Z894,Z894⟩,⟨Z1477,Z4990,Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z5608,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3205,Z7215,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3265,Z7408,(R u65 Z21 65)⟩,⟨Z941,(R Z4410 u124 124),Z941,Z941⟩,⟨(R u94 Z1554 94),Z5014,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 Z2323 109),(R Z5651 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z193,Z3551,Z193,Z193⟩,⟨Z1124,(R Z4722 u124 124),Z1124,Z1124⟩,⟨(R u92 Z1656 92),Z5248,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2552 113),Z5794,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3735,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1207,Z4827,Z1207,Z1207⟩,⟨Z1959,Z5372,Z1959,Z1959⟩,⟨(R Z2810 u56 56),Z6788,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u92 Z607 92),Z4016,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u94 (R u92 Z1344 92) 94),(R Z4934 u124 124),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5492,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2999,Z6976,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z7480,(R u1 Z39 1)⟩,⟨Z992,Z4506,Z992,Z992⟩,⟨Z1577,Z5036,Z1577,Z1577⟩,⟨(R u109 Z2361 109),(R Z5690 u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z247,Z3595,Z247,Z247⟩,⟨Z1148,Z4744,Z1148,Z1148⟩,⟨Z1779,Z5269,Z1779,Z1779⟩,⟨(R u113 Z2614 113),Z5826,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3810,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1239,Z4847,Z1239,Z1239⟩,⟨Z1991,(R Z5416 u124 124),Z1991,Z1991⟩,⟨(R u120 Z2873 120),Z6833,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z724,Z4096,Z724,Z724⟩,⟨(R Z1385 u28 28),Z4956,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2203,Z5526,Z2203,Z2203⟩,⟨(R Z3075 u28 28),Z7036,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7613,(R u1 Z89 1)⟩,⟨Z1031,Z4565,Z1031,Z1031⟩,⟨Z1593,Z5207,Z1593,Z1593⟩,⟨(R u49 Z2499 49),Z5730,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3641,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1167,(R Z4781 u124 124),Z1167,Z1167⟩,⟨Z1843,(R Z5295 u124 124),Z1843,Z1843⟩,⟨(R u49 Z2694 49),Z6033,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3859,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1273,Z4867,Z1273,Z1273⟩,⟨(R Z2043 u111 111),Z5437,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2893,Z6888,Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4224,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u92 Z1445 92),(R Z4976 u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2232 107),(R Z5574 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3169,Z7156,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z172,Z3496,Z172,Z172⟩,⟨Z1093,(R Z4638 u124 124),Z1093,Z1093⟩,⟨Z1615,Z5227,Z1615,Z1615⟩,⟨(R u113 Z2519 113),Z5762,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z341,Z3690,Z341,Z341⟩,⟨Z1189,Z4804,Z1189,Z1189⟩,⟨Z1887,Z5320,Z1887,Z1887⟩,⟨(R Z2756 u56 56),Z6726,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z3882,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1304,Z4892,Z1304,Z1304⟩,⟨(R u120 Z2081 120),Z5465,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2959,Z6934,Z2959,Z2959⟩⟩,⟨⟨Z905,(R Z4302 u124 124),Z905,Z905⟩,⟨(R u94 Z1493 94),Z4994,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2272 107),Z5615,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3232,Z7237,Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3238,Z7272,(R u1 Z5 1)⟩,⟨Z922,Z4338,Z922,Z922⟩,⟨(R u94 Z1498 94),Z5001,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2300 45),Z5624,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z181,Z3506,Z181,Z181⟩,⟨Z1099,Z4652,Z1099,Z1099⟩,⟨Z1620,Z5235,Z1620,Z1620⟩,⟨(R u49 Z2525 49),(R Z5771 u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z3710,Z348,Z348⟩,⟨Z1194,Z4811,Z1194,Z1194⟩,⟨(R u109 Z1918 109),Z5327,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2769,Z6736,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z548 107),Z3973,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1316,Z4921,Z1316,Z1316⟩,⟨(R u112 Z2086 112),Z5472,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2971,Z6945,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u112 Z3293 112),Z7419,(R u65 Z26 65)⟩,⟨Z959,Z4444,Z959,Z959⟩,⟨(R u94 (R Z1566 u78 78) 94),Z5021,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5664,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u1 Z206 1),Z3563,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1129 94),Z4732,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5255 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R Z5804 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3756,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1223 u56 56),Z4832,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1968,(R Z5379 u124 124),Z1968,Z1968⟩,⟨(R u120 Z2820 120),Z6800,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4044,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1349 92),Z4942,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2155,(R Z5506 u124 124),Z2155,Z2155⟩,⟨(R u43 Z3015 43),Z7010,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,Z7520,(R u65 Z62 65)⟩,⟨Z1001,Z4524,Z1001,Z1001⟩,⟨Z1582,Z5045,Z1582,Z1582⟩,⟨(R u112 (R Z2482 u111 111) 112),Z5707,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z270,Z3612,Z270,Z270⟩,⟨Z1153,Z4768,Z1153,Z1153⟩,⟨(R u43 Z1789 43),Z5276,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,(R Z5840 u124 124),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z437 65),Z3820,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 Z1245 120),Z4852,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1996,Z5423,Z1996,Z1996⟩,⟨(R u120 Z2880 120),Z6863,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4112 u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u92 Z1391 92),(R Z4963 u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2213 43),Z5542,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3108 45),Z7077,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z7641,(R u65 Z118 65)⟩,⟨Z1056,Z4582,Z1056,Z1056⟩,⟨Z1604,Z5212,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z5741,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z320,Z3671,Z320,Z320⟩,⟨Z1178,Z4789,Z1178,Z1178⟩,⟨Z1856,Z5302,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6227,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,Z3864,Z500,Z500⟩,⟨Z1280,Z4875,Z1280,Z1280⟩,⟨Z2049,Z5447,Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z6898,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4248,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1456 92),Z4981,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2240 107),(R Z5595 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3183 u30 30),Z7163,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3258 u111 111),Z7285,(R u1 Z11 1)⟩,⟨Z929,(R Z4360 u124 124),Z929,Z929⟩,⟨Z1503,Z5005,Z1503,Z1503⟩,⟨(R u45 Z2310 45),Z5631,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z186,Z3522,Z186,Z186⟩,⟨Z1107,Z4668,Z1107,Z1107⟩,⟨Z1625,Z5239,Z1625,Z1625⟩,⟨(R u49 Z2529 49),Z5777,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z352,Z3716,Z352,Z352⟩,⟨Z1199,Z4815,Z1199,Z1199⟩,⟨Z1943,Z5342,Z1943,Z1943⟩,⟨(R u120 Z2776 120),Z6745,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u107 Z557 107),Z3984,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1330 u28 28) u30 30),Z4925,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u120 Z2091 120),(R Z5478 u124 124),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2990,Z6956,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u112 Z3300 112),Z7429,(R u65 Z30 65)⟩,⟨Z983,(R Z4460 u124 124),Z983,Z983⟩,⟨(R u94 (R Z1570 u78 78) 94),Z5027,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5670,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3572,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1135 94),Z4737,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1742,Z5259,Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z5815 u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z382,Z3769,Z382,Z382⟩,⟨Z1229,Z4838,Z1229,Z1229⟩,⟨Z1979,(R Z5387 u124 124),Z1979,Z1979⟩,⟨Z2833,Z6810,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z663 109),Z4062,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1353,(R Z4949 u124 124),Z1353,Z1353⟩,⟨Z2178,Z5512,Z2178,Z2178⟩,⟨(R u107 Z3041 107),Z7022,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3388,Z7552,(R u65 Z66 65)⟩,⟨Z1016,Z4548,Z1016,Z1016⟩,⟨Z1586,Z5056,Z1586,Z1586⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z5715,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z286,Z3616,Z286,Z286⟩,⟨Z1160,Z4772,Z1160,Z1160⟩,⟨(R u107 Z1827 107),Z5284,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2673 120),(R Z5851 u124 124),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨Z1254,Z4858,Z1254,Z1254⟩,⟨Z2018,Z5429,Z2018,Z2018⟩,⟨(R u120 Z2886 120),Z6871,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4200,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1397,Z4967,Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R Z5548 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3137 109),Z7090,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,Z7799,(R u65 Z130 65)⟩,⟨Z1065,Z4600,Z1065,Z1065⟩,⟨Z1608,Z5216,Z1608,Z1608⟩,⟨(R u113 Z2512 113),Z5752,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z331,Z3679,Z331,Z331⟩,⟨Z1182,Z4797,Z1182,Z1182⟩,⟨Z1863,Z5313,Z1863,Z1863⟩,⟨Z2731,Z6425,Z2731,Z2731⟩⟩,⟨⟨(R Z508 u78 78),Z3874,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1286,Z4881,Z1286,Z1286⟩,⟨Z2062,Z5454,Z2062,Z2062⟩,⟨Z2942,Z6905,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4252,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u92 Z1464 92) u124 124),Z4985,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u43 Z2245 43),(R Z5605 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u94 Z3199 94),Z7200,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3262 u111 111),Z7399,(R u1 Z18 1)⟩,⟨Z933,Z4396,Z933,Z933⟩,⟨(R u94 Z1549 94),Z5011,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u109 Z2315 109),Z5641,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z190,Z3545,Z190,Z190⟩,⟨(R Z1119 u30 30),Z4688,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R (R Z1647 u28 28) u30 30),Z5245,(R (R Z1647 u28 28) u30 30),(R (R Z1647 u28 28) u30 30)⟩,⟨(R u113 Z2549 113),Z5788,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3722,Z357,Z357⟩,⟨Z1203,(R Z4823 u124 124),Z1203,Z1203⟩,⟨Z1950,(R Z5360 u124 124),Z1950,Z1950⟩,⟨Z2801,Z6779,Z2801,Z2801⟩⟩,⟨⟨(R Z589 u28 28),Z4008,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1336 92),Z4929,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u120 (R u112 Z2095 112) 120),Z5486,(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,⟨(R Z2995 u124 124),Z6967,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z7475,Z35⟩,⟨Z988,Z4488,Z988,Z988⟩,⟨Z1574,(R Z5033 u124 124),Z1574,Z1574⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z5684 u124 124),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z4741,Z1140,Z1140⟩,⟨Z1756,Z5266,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z5821,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3793,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 Z1234 120),Z4842,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1988,(R Z5400 u124 124),Z1988,Z1988⟩,⟨(R u120 Z2869 120),Z6821,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u14 Z676 14),Z4084,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1382 u28 28),Z4953,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2200,Z5519,Z2200,Z2200⟩,⟨Z3063,Z7026,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,Z7570,(R u65 Z70 65)⟩,⟨(R u92 Z1024 92),Z4558,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1590,Z5202,Z1590,Z1590⟩,⟨(R u49 Z2493 49),Z5724,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z296,Z3633,Z296,Z296⟩,⟨Z1164,Z4776,Z1164,Z1164⟩,⟨Z1838,Z5290,Z1838,Z1838⟩,⟨(R u49 Z2687 49),Z5862,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z471 14),Z3847,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1261,Z4862,Z1261,Z1261⟩,⟨Z2029,Z5433,Z2029,Z2029⟩,⟨(R u120 Z2890 120),Z6875,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u16 Z785 16),Z4212,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1441 92),Z4971,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2228 107),(R Z5563 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),Z7150,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z159,Z3491,Z7832,Z159⟩,⟨Z1089,Z4624,Z1089,Z1089⟩,⟨Z1612,Z5223,Z1612,Z1612⟩,⟨(R u113 Z2516 113),Z5759,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3684,Z335,Z335⟩,⟨Z1186,Z4801,Z1186,Z1186⟩,⟨Z1884,Z5317,Z1884,Z1884⟩,⟨Z2751,Z6714,Z2751,Z2751⟩⟩,⟨⟨(R u43 Z519 43),Z3879,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1299,Z4887,Z1299,Z1299⟩,⟨(R u112 Z2077 112),Z5462,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2956,Z6915,Z2956,Z2956⟩⟩,⟨⟨Z898,Z4276,Z898,Z898⟩,⟨(R Z1489 u30 30),Z4991,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2252 43),Z5609,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3211,Z7225,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3268,Z7411,(R u65 Z22 65)⟩,⟨Z953,(R Z4412 u124 124),Z953,Z953⟩,⟨(R u94 Z1556 94),Z5015,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u109 Z2324 109),Z5652,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z3553,Z194,Z194⟩,⟨Z1125,(R Z4724 u124 124),Z1125,Z1125⟩,⟨(R u92 Z1658 92),Z5249,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2553 113),Z5795,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3737,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1209,Z4828,Z1209,Z1209⟩,⟨Z1962,Z5373,Z1962,Z1962⟩,⟨(R u120 Z2815 120),Z6790,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4020,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u94 (R u92 Z1345 92) 94),Z4935,(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5493,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3002 43),Z6977,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,Z7483,(R u1 Z41 1)⟩,⟨Z993,Z4508,Z993,Z993⟩,⟨Z1578,(R Z5039 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2363 109),(R Z5695 u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3596,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1149,Z4745,Z1149,Z1149⟩,⟨Z1780,Z5270,Z1780,Z1780⟩,⟨(R u113 Z2616 113),Z5827,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3811,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 Z1240 120),Z4848,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1992,Z5418,Z1992,Z1992⟩,⟨(R u120 Z2875 120),Z6857,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4098,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1387 92),Z4957,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2204,Z5531,Z2204,Z2204⟩,⟨(R Z3076 u28 28),Z7051,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,Z7618,(R u1 Z91 1)⟩,⟨(R u92 Z1033 92),Z4566,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1594,Z5208,Z1594,Z1594⟩,⟨(R u49 Z2500 49),Z5731,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z300,Z3652,Z300,Z300⟩,⟨Z1168,Z4782,Z1168,Z1168⟩,⟨Z1844,Z5296,Z1844,Z1844⟩,⟨(R u49 Z2699 49),Z6121,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z479,Z3860,Z479,Z479⟩,⟨Z1275,Z4868,Z1275,Z1275⟩,⟨(R Z2044 u111 111),(R Z5440 u124 124),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u49 Z2902 49),Z6889,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z794 16),Z4228,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u92 Z1447 92),Z4977,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2233 107),Z5575,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3179,Z7158,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z173,Z3498,Z173,Z173⟩,⟨Z1094,(R Z4640 u124 124),Z1094,Z1094⟩,⟨Z1616,Z5229,Z1616,Z1616⟩,⟨(R u113 Z2521 113),(R Z5765 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z3691,Z343,Z343⟩,⟨Z1190,Z4805,Z1190,Z1190⟩,⟨Z1888,Z5321,Z1888,Z1888⟩,⟨(R Z2757 u56 56),Z6727,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u43 Z532 43),Z3883,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1305,Z4893,Z1305,Z1305⟩,⟨Z2082,Z5466,Z2082,Z2082⟩,⟨Z2962,Z6938,Z2962,Z2962⟩⟩,⟨⟨Z906,(R Z4304 u124 124),Z906,Z906⟩,⟨(R u94 Z1494 94),Z4995,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5616,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3234,Z7246,Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3239,Z7276,(R u1 Z7 1)⟩,⟨Z924,Z4339,Z924,Z924⟩,⟨(R u94 Z1499 94),Z5002,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2306 45),Z5626,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z182,Z3517,Z182,Z182⟩,⟨Z1101,(R Z4662 u124 124),Z1101,Z1101⟩,⟨Z1621,Z5236,Z1621,Z1621⟩,⟨(R u49 Z2526 49),Z5772,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z349,Z3712,Z349,Z349⟩,⟨Z1196,Z4812,Z1196,Z1196⟩,⟨(R u109 Z1924 109),Z5330,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2771 120),Z6740,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3974,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1317,Z4922,Z1317,Z1317⟩,⟨(R u120 Z2087 120),Z5473,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2978,Z6947,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3294,Z7420,(R u65 Z27 65)⟩,⟨Z960,Z4445,Z960,Z960⟩,⟨(R u94 Z1567 94),Z5022,(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨Z2329,Z5665,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z207 1),Z3566,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 Z1130 94),Z4734,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5256,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z5805,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3763,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1224 u56 56),(R Z4835 u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1969,Z5380,Z1969,Z1969⟩,⟨(R u120 Z2821 120),Z6801,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4048,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1350 94),Z4943,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2175,(R Z5507 u124 124),Z2175,Z2175⟩,⟨(R u43 Z3018 43),Z7015,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,Z7541,(R u65 Z63 65)⟩,⟨Z1002,Z4528,Z1002,Z1002⟩,⟨Z1583,Z5046,Z1583,Z1583⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z5709,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z276,Z3613,Z276,Z276⟩,⟨Z1154,Z4769,Z1154,Z1154⟩,⟨(R u107 Z1815 107),Z5279,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2650 u56 56),Z5841,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u120 Z1246 120),Z4853,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2002,Z5424,Z2002,Z2002⟩,⟨(R u120 Z2881 120),Z6864,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4114,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u92 Z1393 92),Z4964,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2214 43),Z5543,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3115 45),Z7078,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7676,(R u65 Z126 65)⟩,⟨Z1057,Z4584,Z1057,Z1057⟩,⟨Z1605,Z5213,Z1605,Z1605⟩,⟨(R u113 Z2509 113),Z5742,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z321,Z3672,Z321,Z321⟩,⟨Z1179,Z4791,Z1179,Z1179⟩,⟨Z1858,(R Z5310 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2720 113),Z6318,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,⟨Z1281,Z4876,Z1281,Z1281⟩,⟨Z2050,(R Z5451 u124 124),Z2050,Z2050⟩,⟨(R u113 Z2930 113),Z6899,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4249,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u92 Z1461 92) u124 124),Z4982,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5596,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3184 u30 30),Z7164,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3259,Z7290,(R u1 Z12 1)⟩,⟨Z930,Z4362,Z930,Z930⟩,⟨Z1518,Z5006,Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R Z5635 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z187,Z3524,Z187,Z187⟩,⟨Z1108,Z4672,Z1108,Z1108⟩,⟨(R u16 Z1633 16),Z5240,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2530 49),Z5778,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3718,Z353,Z353⟩,⟨Z1200,Z4816,Z1200,Z1200⟩,⟨Z1946,Z5346,Z1946,Z1946⟩,⟨Z2778,Z6758,Z2778,Z2778⟩⟩,⟨⟨Z565,Z3997,Z565,Z565⟩,⟨(R (R Z1333 u28 28) u30 30),Z4926,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u120 (R u112 Z2092 112) 120),Z5479,(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨Z2991,Z6959,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 (R u112 Z3304 112) 120),Z7430,(R u65 Z31 65)⟩,⟨Z984,Z4470,Z984,Z984⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5028,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u45 Z2337 45),Z5671,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3574,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1136 94),Z4738,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1746,Z5260,Z1746,Z1746⟩,⟨(R u49 Z2579 49),Z5816,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z383,Z3771,Z383,Z383⟩,⟨Z1230,Z4839,Z1230,Z1230⟩,⟨Z1985,Z5391,Z1985,Z1985⟩,⟨Z2839,Z6812,Z2839,Z2839⟩⟩,⟨⟨(R u109 Z664 109),Z4064,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1360,Z4950,Z1360,Z1360⟩,⟨Z2179,Z5513,Z2179,Z2179⟩,⟨(R u107 Z3042 107),Z7023,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3394,Z7557,(R u65 Z67 65)⟩,⟨(R u92 Z1017 92),Z4550,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1587,Z5193,Z1587,Z1587⟩,⟨(R u49 Z2490 49),Z5716,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z289,Z3619,Z289,Z289⟩,⟨Z1161,Z4773,Z1161,Z1161⟩,⟨(R u107 Z1828 107),Z5285,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2678 u124 124),Z5852,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,⟨Z1255,Z4859,Z1255,Z1255⟩,⟨Z2020,Z5430,Z2020,Z2020⟩,⟨(R u120 Z2887 120),Z6872,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4204,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1403,Z4968,Z1403,Z1403⟩,⟨(R u43 Z2224 43),Z5549,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3139 109),Z7101,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z141,Z3472,Z7803,Z141⟩,⟨Z1067,(R Z4612 u124 124),Z1067,Z1067⟩,⟨Z1609,(R Z5219 u124 124),Z1609,Z1609⟩,⟨(R u113 Z2513 113),Z5753,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z332,Z3680,Z332,Z332⟩,⟨Z1183,Z4798,Z1183,Z1183⟩,⟨Z1866,Z5314,Z1866,Z1866⟩,⟨Z2734,Z6625,Z2734,Z2734⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1287,Z4882,Z1287,Z1287⟩,⟨(R Z2072 u56 56),Z5455,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2946,Z6909,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4273,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u92 Z1465 92) u124 124),(R Z4988 u124 124),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u43 Z2246 43),Z5606,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u94 Z3202 94),Z7201,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3263 u111 111),Z7405,(R u65 Z19 65)⟩,⟨Z934,Z4398,Z934,Z934⟩,⟨(R u94 Z1550 94),Z5012,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u109 Z2316 109),Z5642,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z191,Z3546,Z191,Z191⟩,⟨Z1122,Z4690,Z1122,Z1122⟩,⟨(R u94 (R u92 Z1652 92) 94),Z5246,(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,⟨(R u113 Z2550 113),Z5790,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3724,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1204,Z4824,Z1204,Z1204⟩,⟨Z1953,Z5362,Z1953,Z1953⟩,⟨Z2807,Z6781,Z2807,Z2807⟩⟩,⟨⟨(R u92 Z594 92),Z4010,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1337 92),Z4930,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5487,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2996 u124 124),Z6970,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,Z7476,(R u1 Z36 1)⟩,⟨Z989,(R Z4502 u124 124),Z989,Z989⟩,⟨Z1575,Z5034,Z1575,Z1575⟩,⟨(R u112 (R u109 Z2357 109) 112),Z5685,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1141 94),Z4742,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1768,Z5267,Z1768,Z1768⟩,⟨(R u113 Z2612 113),Z5822,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3795,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 Z1236 120),Z4843,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1989,(R Z5405 u124 124),Z1989,Z1989⟩,⟨(R u120 Z2870 120),Z6823,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4088,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1383 u28 28),Z4954,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2201,Z5521,Z2201,Z2201⟩,⟨Z3073,Z7032,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,Z7574,(R u65 Z71 65)⟩,⟨(R u92 Z1026 92),Z4560,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1591,(R Z5205 u124 124),Z1591,Z1591⟩,⟨(R u49 Z2495 49),Z5726,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3635,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1165,Z4777,Z1165,Z1165⟩,⟨Z1840,Z5291,Z1840,Z1840⟩,⟨(R u49 Z2688 49),(R Z5872 u124 124),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3854,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1266,(R Z4865 u124 124),Z1266,Z1266⟩,⟨Z2038,Z5434,Z2038,Z2038⟩,⟨(R u120 Z2891 120),Z6886,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4216,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u92 Z1442 92),Z4972,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2229 107),Z5564,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),Z7152,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z160,Z3493,Z7833,Z160⟩,⟨Z1090,Z4626,Z1090,Z1090⟩,⟨Z1613,Z5224,Z1613,Z1613⟩,⟨(R u113 Z2517 113),Z5760,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z336,Z3686,Z336,Z336⟩,⟨Z1187,Z4802,Z1187,Z1187⟩,⟨Z1885,Z5318,Z1885,Z1885⟩,⟨Z2754,Z6719,Z2754,Z2754⟩⟩,⟨⟨(R u43 Z522 43),Z3880,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1301,Z4888,Z1301,Z1301⟩,⟨(R u120 Z2078 120),Z5463,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2957,Z6916,Z2957,Z2957⟩⟩,⟨⟨Z899,Z4288,Z899,Z899⟩,⟨(R Z1490 u30 30),Z4992,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5611,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3216,Z7234,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3271,Z7415,(R u65 Z23 65)⟩,⟨Z954,Z4414,Z954,Z954⟩,⟨(R u94 Z1558 94),(R Z5018 u124 124),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u109 Z2325 109),Z5653,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3555,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1126 94),(R Z4726 u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u94 (R u92 Z1662 92) 94),Z5250,(R u94 (R u92 Z1662 92) 94),(R u94 (R u92 Z1662 92) 94)⟩,⟨(R u113 Z2554 113),(R Z5799 u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3738,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1212,Z4829,Z1212,Z1212⟩,⟨Z1964,Z5374,Z1964,Z1964⟩,⟨(R u120 Z2817 120),Z6793,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z618,(R Z4038 u124 124),Z618,Z618⟩,⟨(R u94 (R u92 Z1346 92) 94),Z4936,(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5496 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),Z6978,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,Z7496,(R u1 Z42 1)⟩,⟨Z995,Z4510,Z995,Z995⟩,⟨Z1579,Z5040,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5696,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3606,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1150,(R Z4748 u124 124),Z1150,Z1150⟩,⟨Z1781,Z5271,Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R Z5835 u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3813,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1241,Z4849,Z1241,Z1241⟩,⟨Z1993,Z5419,Z1993,Z1993⟩,⟨(R u120 Z2876 120),Z6858,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z750,Z4100,Z750,Z750⟩,⟨(R u92 Z1388 92),Z4958,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2206,Z5532,Z2206,Z2206⟩,⟨(R Z3077 u28 28),Z7068,(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,Z7623,(R u1 Z100 1)⟩,⟨Z1038,Z4567,Z1038,Z1038⟩,⟨Z1596,Z5209,Z1596,Z1596⟩,⟨(R u49 Z2505 49),(R Z5735 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z308,Z3653,Z308,Z308⟩,⟨Z1175,Z4783,Z1175,Z1175⟩,⟨Z1847,Z5297,Z1847,Z1847⟩,⟨(R u49 Z2700 49),Z6165,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,⟨Z1276,Z4870,Z1276,Z1276⟩,⟨(R Z2046 u111 111),Z5441,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2916,Z6895,Z2916,Z2916⟩⟩,⟨⟨(R (R u16 Z802 16) u48 48),Z4230,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R u92 Z1450 92),Z4978,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u107 Z2234 107),(R Z5584 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3180 u30 30),Z7159,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨Z176,Z3500,Z176,Z176⟩,⟨Z1095,Z4642,Z1095,Z1095⟩,⟨Z1617,(R Z5232 u124 124),Z1617,Z1617⟩,⟨Z2522,Z5766,Z2522,Z2522⟩⟩,⟨⟨Z344,Z3692,Z344,Z344⟩,⟨Z1191,Z4806,Z1191,Z1191⟩,⟨Z1889,(R Z5324 u124 124),Z1889,Z1889⟩,⟨Z2759,Z6733,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z542 107),Z3884,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1306,(R Z4901 u124 124),Z1306,Z1306⟩,⟨(R u120 (R u112 Z2083 112) 120),Z5467,(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨Z2965,Z6940,Z2965,Z2965⟩⟩,⟨⟨Z907,Z4306,Z907,Z907⟩,⟨(R u94 Z1495 94),Z4996,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5619,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3235,Z7265,Z3235,Z3235⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34011 ok34011)
