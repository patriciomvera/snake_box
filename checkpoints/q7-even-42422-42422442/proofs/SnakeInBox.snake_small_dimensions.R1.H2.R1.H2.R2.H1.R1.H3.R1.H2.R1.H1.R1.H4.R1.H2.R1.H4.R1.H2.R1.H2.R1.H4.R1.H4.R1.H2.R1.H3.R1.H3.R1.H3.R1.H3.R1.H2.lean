import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s22941 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135007172595253302) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 94569274638376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8657575999) (lf 8707601870102859120652) (lf 8657575999) (lf 8657575999)) (lf 1135037413930401964)) (node (node (lf 11476885643) (lf 94567664025616) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 7527109347266800336942) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 8707709960891962720276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114816755)) (node (node (lf 114908697059465) (lf 954857684640038940) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 7822338321638029361206) (lf 134702322458773) (lf 134702322458773)) (node (lf 778329) (lf 9002857878166480322602) (lf 778329) (lf 778329)) (lf 3359007)) (node (node (lf 855771350710796430) (lf 6715371534432717832222) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33538661785629) (lf 138552290541646) (lf 33538661785629) (lf 33538661785629)) (lf 1876131) (lf 3342691))) (node (node (node (lf 1409392645) (lf 1135012670153392192) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 837761897721184296) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663171) (lf 9002803818478277361676) (lf 1663171) (lf 1663171)) (lf 111830139851395719213236274)) (node (node (lf 112711552835717) (lf 819734305072136208) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524493969) (lf 11677925422) (lf 97318524493969) (lf 97318524493969)) (node (lf 8707854107422429315212) (lf 7010555471708161441828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141304224719085)) (node (node (lf 46731190509587) (lf 837768490630152220) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953510069) (lf 864793391090106426) (lf 12953510069) (lf 12953510069)) (node (lf 5973385289) (lf 9445579739234849751088) (lf 5973385289) (lf 5973385289)) (lf 3359031)) (node (node (lf 99517413531813) (lf 6862972508620426952734) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135012671898730668) (lf 1098981670956720188) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16443580645) (lf 3506557))) (node (node (node (lf 11208302727) (lf 17047249022) (lf 11208302727) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 98967589650476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512007) (lf 9445795892225754628108) (lf 13490512007) (lf 13490512007)) (lf 139104664330421)) (node (node (lf 96216999387271) (lf 9298086833846011674640) (lf 96216999387271) (lf 96216999387271)) (node (lf 102816485367955) (lf 9298023803242437673012) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 8560226089090658467876) (lf 1712209) (lf 1712209)) (lf 141304358985967)) (node (node (lf 1237127) (lf 918836583665713180) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665770) (lf 1144016568390189114) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728667) (lf 8707709977384637136946) (lf 1728667) (lf 1728667)) (lf 3375433)) (node (node (lf 6715398561535624495238) (lf 6863008537417445982238) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216705591) (lf 6493992579054663139336) (lf 69823216705591) (lf 69823216705591)) (lf 16577781927) (lf 98966985670684))) (node (node (node (lf 13490004101) (lf 6420178585559972954128) (lf 13490004101) (lf 13490004101)) (node (lf 61026049777679) (lf 139649520484396) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 9002857862773317533710) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1144050111280365750)) (node (node (lf 1187857) (lf 954849988058529820) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 139650057355316) (lf 64325524299797) (lf 64325524299797)) (node (lf 1745107) (lf 9002857875967457067046) (lf 1745107) (lf 1745107)) (lf 17249067261)) (node (node (lf 12550627475) (lf 13690830876) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1144019866925072448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 9445795918614033694780) (lf 16980353237) (lf 16980353237)) (lf 3473749)) (node (node (lf 92919941079177) (lf 9371810767442782191646) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200686117023) (lf 9445795890026731372552) (lf 140200686117023) (lf 140200686117023)) (lf 16846266603) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 6862999535715749363752) (lf 26941055131685) (lf 26941055131685)) (node (lf 12953575613) (lf 8560036924712169029644) (lf 12953575613) (lf 12953575613)) (lf 69826438094895)) (node (node (lf 42333143932939) (lf 95667175669776) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737416622125) (lf 9371783754641110941742) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 6936723459416915230756) (lf 114912724082829) (lf 114912724082829)) (lf 70926889558125)) (node (node (lf 114910844559501) (lf 810743593928343580) (lf 114910844559501) (lf 114910844559501)) (node (lf 11437512784544503578662) (lf 9371864823832450269238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 679959) (lf 8707908131370195288106) (lf 679959) (lf 679959)) (lf 3326247)) (node (node (lf 4362313745) (lf 92369580261406) (lf 4362313745) (lf 4362313745)) (node (lf 106115557187765) (lf 139652204838996) (lf 106115557187765) (lf 106115557187765)) (lf 1892515) (lf 3408249))) (node (node (node (lf 10000343173) (lf 13691805772) (lf 10000343173) (lf 10000343173)) (node (lf 33538124849165) (lf 109962437656616) (lf 33538124849165) (lf 33538124849165)) (node (lf 97926681115941660810297348) (lf 7231970430594467725324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846315699)) (node (node (lf 918828891648401546) (lf 102264245534736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751766673) (lf 100067638165556) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465358) (lf 6936777502612443775012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664527037)) (node (node (lf 14295408787) (lf 12080021532) (lf 14295408787) (lf 14295408787)) (node (lf 12953493673) (lf 7822338323837052616762) (lf 12953493673) (lf 12953493673)) (node (lf 761883) (lf 9002866888664269963312) (lf 761883) (lf 761883)) (lf 3359035)) (node (node (lf 125905692565637) (lf 9297942726354516951070) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356244535) (lf 1098994320306765886) (lf 35738356244535) (lf 35738356244535)) (lf 15906676933) (lf 3408255))) (node (node (node (lf 13355835527) (lf 774698303697944592) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 9371765739143089799212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486430125394151096454) (lf 6936714440123032567822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135041812513849524)) (node (node (lf 113811198713999) (lf 138548129792016) (lf 113811198713999) (lf 113811198713999)) (node (lf 8929043885775664726162) (lf 9371846808334429126708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 9445831934216913190948) (lf 44535388905489) (lf 44535388905489)) (lf 141304358887615)) (node (node (lf 12282224791) (lf 1135009369000722460) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124557991190806554) (lf 112163071557696) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867216195738) (lf 8707718984583891894322) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3375437)) (node (node (lf 8486322024707295297670) (lf 9297978755151535980574) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638307647519) (lf 6494001586253917896712) (lf 34638307647519) (lf 34638307647519)) (lf 66527500755017) (lf 107215269134364))) (node (node (node (lf 13490266249) (lf 7084261372214724771856) (lf 13490266249) (lf 13490266249)) (node (lf 97318524510351) (lf 7527082325669036064814) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249731208) (lf 6936714443421567451156) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13872496543863466164312)) (node (node (lf 1140973577) (lf 1144001175226662940) (lf 1140973577) (lf 1140973577)) (node (lf 11363716799950764670996) (lf 7084387493895012302902) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1744981) (lf 9445777892120896274470) (lf 1744981) (lf 1744981)) (lf 141304291885248)) (node (node (lf 4093878285) (lf 13825064988) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026781) (lf 116561655005256) (lf 35738222026781) (lf 35738222026781)) (node (lf 778271) (lf 9002947961154144174142) (lf 778271) (lf 778271)) (lf 3408215)) (node (node (lf 128104447385737) (lf 918821193455861790) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015911243935) (lf 8559928838321111941132) (lf 105015911243935) (lf 105015911243935)) (lf 16040943819) (lf 1144001175226966046)))) (node (node (node (node (lf 1204359) (lf 1144021520219095098) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 9371756729744811786280) (lf 33538124898341) (lf 33538124898341)) (node (lf 12953559217) (lf 6936741460621285212172) (lf 12953559217) (lf 12953559217)) (lf 140203773452463)) (node (node (lf 42334217805837) (lf 6862999522521609830416) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622097) (lf 9298023799943902789678) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 6494019616045590200356) (lf 114912724033677) (lf 114912724033677)) (lf 114852675792889672658419772)) (node (node (lf 936845489248256136) (lf 918829986595848220) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282388647) (lf 9298113876334496874550) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038938879508502) (lf 6936777509209513541680) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3375405)) (node (node (lf 417827) (lf 6641602572536254922782) (lf 417827) (lf 417827)) (node (lf 139100906021045) (lf 139654889193596) (lf 139100906021045) (lf 139100906021045)) (lf 1990851) (lf 3506553))) (node (node (node (lf 11074117765) (lf 13826023502) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 11275272232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7822338331541218279556) (lf 8781496932788888633356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528306159669)) (node (node (lf 25840603766799) (lf 7527136352371890192400) (lf 25840603766799) (lf 25840603766799)) (node (lf 864788446912512144) (lf 7084387492795500675124) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912858267791) (lf 8560136017098110894116) (lf 114912858267791) (lf 114912858267791)) (lf 9335178535360133824700)) (node (node (lf 117110136283269) (lf 837769590141796380) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565331554472) (lf 113262180548666) (lf 105565331554472) (lf 105565331554472)) (node (lf 614427) (lf 9002947953457562779696) (lf 614427) (lf 614427)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 7084360459103108497438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356211759) (lf 6493884492663606050824) (lf 35738356211759) (lf 35738356211759)) (lf 15369543845) (lf 3539327))) (node (node (node (lf 1122313) (lf 837748699420655632) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 105564659515436) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135164195684672269221896) (lf 6936741461720796839950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2023543)) (node (node (lf 113810124955783) (lf 756691601501437980) (lf 113810124955783) (lf 113810124955783)) (node (lf 33538661834789) (lf 113261777895476) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 8560081975002093977638) (lf 14027448465) (lf 14027448465)) (lf 1153061709118554302)) (node (node (lf 10067542152) (lf 954868679756480540) (lf 10067542152) (lf 10067542152)) (node (lf 138001528610987) (lf 116561118134336) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 8707718990081450033212) (lf 6241820701) (lf 6241820701)) (lf 3490125)) (node (node (lf 57727112241189) (lf 102265185058846) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405487) (lf 7010555456314998652936) (lf 106115691405487) (lf 106115691405487)) (lf 128108541542568) (lf 1597468))) (node (node (node (lf 2885804043) (lf 9371657637358869921808) (lf 2885804043) (lf 2885804043)) (node (lf 131404458762415) (lf 9371756733043346669614) (lf 131404458762415) (lf 131404458762415)) (node (lf 8634004080183119200394) (lf 6936768486617095995412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523849851)) (node (node (lf 3288473613) (lf 837761893560287260) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573477) (lf 9297996782744185028662) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 8707655929791062081578) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935)) (node (node (lf 4228112407) (lf 1144030862041055260) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860085) (lf 116561923440716) (lf 68723570860085) (lf 68723570860085)) (node (lf 2097372) (lf 9003056050843736145988) (lf 2097372) (lf 2097372)) (lf 3359067)) (node (node (lf 32438747504683) (lf 954849990474891294) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551833775) (lf 6936642381429482881036) (lf 140200551833775) (lf 140200551833775)) (lf 1941613) (lf 13087653934)))) (node (node (node (node (lf 1335435) (lf 12885450816) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 9297978760649094119464) (lf 59927477723179) (lf 59927477723179)) (node (lf 1153027620231151792) (lf 7010555458514021908492) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1076488969238724782)) (node (node (lf 112711552835723) (lf 9297969740255699828752) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 9371864819434403758126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130306960629901) (lf 8560054952304818077732) (lf 130306960629901) (lf 130306960629901)) (lf 114852675792886373586534460)) (node (node (lf 12013723795) (lf 95665565057052) (lf 12013723795) (lf 12013723795)) (node (lf 12282290327) (lf 1135007169977974838) (lf 12282290327) (lf 12282290327)) (node (lf 2023623) (lf 7674692308155511570480) (lf 2023623) (lf 2023623)) (lf 3391797)) (node (node (lf 1466531) (lf 774706005379743774) (lf 1466531) (lf 1466531)) (node (lf 139101174472877) (lf 1044926379995062310) (lf 139101174472877) (lf 139101174472877)) (lf 7047258181) (lf 3375485))) (node (node (node (lf 13221798021) (lf 1597560) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 9372080988917983051816) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302198343) (lf 8707745985290935238668) (lf 5302198343) (lf 5302198343)) (lf 66528305913909)) (node (node (lf 81604190059559036492267526) (lf 9371810759746200797200) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 63225610018867) (lf 9371783757939645825076) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405532684431) (lf 9445579732637779984420) (lf 131405532684431) (lf 131405532684431)) (lf 115457138711704186097745982)) (node (node (lf 3691241495) (lf 1135007169977434140) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 12483231802) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810635) (lf 9445795912016963928112) (lf 1810635) (lf 1810635)) (lf 3440961)) (node (node (lf 30239321546759) (lf 98966650126366) (lf 30239321546759) (lf 30239321546759)) (node (lf 69823350956079) (lf 9445363544462503018504) (lf 69823350956079) (lf 69823350956079)) (lf 16577798375) (lf 89619862323216))) (node (node (node (lf 11342520455) (lf 79172890492944) (lf 11342520455) (lf 11342520455)) (node (lf 61026049810471) (lf 116559775957036) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 9002803819577788989454) (lf 114912455614601) (lf 114912455614601)) (lf 17114783987)) (node (node (lf 7600842263877932630150) (lf 819741997224149020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 9298113875234985246772) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 6936777503711955402790) (lf 14027399313) (lf 14027399313)) (lf 70927023841401)) (node (node (lf 3959676955) (lf 1144019866924613660) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029098) (lf 12885884992) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810645) (lf 8707908141265799938108) (lf 1810645) (lf 1810645)) (lf 3457359)) (node (node (lf 26940786647049) (lf 7822284265248361283614) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691372703) (lf 9002857859474782650376) (lf 106115691372703) (lf 106115691372703)) (lf 7449960491) (lf 139648916504604))) (node (node (node (lf 11476770955) (lf 92368640737296) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 100067235512366) (lf 105015105904783) (lf 105015105904783)) (node (lf 42336231399437) (lf 6936777493816350752788) (lf 42336231399437) (lf 42336231399437)) (lf 8523833403)) (node (node (lf 5436219409) (lf 1144006672784883740) (lf 5436219409) (lf 5436219409)) (node (lf 16443220149) (lf 9298023804341949300790) (lf 16443220149) (lf 16443220149)) (node (lf 990909030104334484) (lf 7010609518202224869418) (lf 990909030104334484) (lf 990909030104334484)) (lf 3391773)) (node (node (lf 87421510402190) (lf 138546787581980) (lf 87421510402190) (lf 87421510402190)) (node (lf 35738221977629) (lf 139651667968076) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 9445831973799331790956) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 102815948431499) (lf 139648580960286) (lf 102815948431499) (lf 102815948431499)) (node (lf 9371806279240076607646) (lf 6493992581253686394892) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139104127393965) (lf 12080930868))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144014371850010678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 6715398561528040243240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4362575921) (lf 9445471633052583362572) (lf 4362575921) (lf 4362575921)) (lf 9298226494919463764140)) (node (node (lf 13624500363) (lf 9371720687753653223440) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959783715651726) (lf 102266258800686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 9002857866071852417044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114816747)) (node (node (lf 114910844559503) (lf 11543085084) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 9445579735936314867754) (lf 974937) (lf 974937)) (lf 3440927)) (node (node (lf 2080612369) (lf 6862945487022662680606) (lf 2080612369) (lf 2080612369)) (node (lf 68723570810925) (lf 139651802185806) (lf 68723570810925) (lf 68723570810925)) (lf 1925351) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1144019869408149568) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350157) (lf 9297996775047603634216) (lf 33538393350157) (lf 33538393350157)) (node (lf 1613893) (lf 9445525676248111906828) (lf 1613893) (lf 1613893)) (lf 16577896691)) (node (node (lf 774698310208405636) (lf 9297978747454954586128) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751783057) (lf 138550143057966) (lf 106114751783057) (lf 106114751783057)) (node (lf 1695823) (lf 7674638258362913259556) (lf 1695823) (lf 1695823)) (lf 141304224719037)) (node (node (lf 46731190509573) (lf 864790088797028380) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499317) (lf 9298023806540972556346) (lf 1499317) (lf 1499317)) (node (lf 8120901717) (lf 7231979457584931782704) (lf 8120901717) (lf 8120901717)) (lf 3408183)) (node (node (lf 125905692598437) (lf 7084333437505344225310) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135011022429913260) (lf 1098994320172548156) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 15638241477) (lf 3539325))) (node (node (node (lf 13355786375) (lf 1144052854756982908) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 810742498980167724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503843527) (lf 9445831921022773657612) (lf 15503843527) (lf 15503843527)) (lf 134705544077493)) (node (node (lf 113809185431687) (lf 116557896908816) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816619585683) (lf 9371810779537410097204) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 8707908128071660404772) (lf 44535523156041) (lf 44535523156041)) (lf 141304358985919)) (node (node (lf 1499287) (lf 954865381221548060) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 9372080998813587701818) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 8781496953679609561138) (lf 2056395) (lf 2056395)) (lf 3408201)) (node (node (lf 8486322024707362447522) (lf 7084369466302363254814) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 34638576082975) (lf 6936714436824497684488) (lf 34638576082975) (lf 34638576082975)) (lf 15503777959) (lf 100066497314844))) (node (node (node (lf 11342585993) (lf 6641539514444890226704) (lf 11342585993) (lf 11342585993)) (node (lf 61027123585039) (lf 6715425586424339398702) (lf 61027123585039) (lf 61027123585039)) (node (lf 936859236700815496) (lf 9003056021156922195982) (lf 936859236700815496) (lf 936859236700815496)) (lf 113643749955258445950943320)) (node (node (lf 1140973581) (lf 10603446300) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 1135006070466347060) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 9445579733737291612198) (lf 1728707) (lf 1728707)) (lf 141304359002305)) (node (node (lf 12550627467) (lf 112158239719452) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 9372081002112122585152) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 9003083068043453907004) (lf 16980353229) (lf 16980353229)) (lf 3490133)) (node (node (lf 97318121808009) (lf 109961766567966) (lf 97318121808009) (lf 97318121808009)) (node (lf 105015911309487) (lf 9445831918823750402056) (lf 105015911309487) (lf 105015911309487)) (lf 15906726091) (lf 10603749406)))) (node (node (node (node (lf 1335429) (lf 1135009371618508858) (lf 1335429) (lf 1335429)) (node (lf 33538393350187) (lf 98967321215016) (lf 33538393350187) (lf 33538393350187)) (node (lf 12953575601) (lf 8781397853597086302220) (lf 12953575601) (lf 12953575601)) (lf 140203773485263)) (node (node (lf 24740957921293) (lf 783705508053106704) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365777) (lf 7527136368864564609070) (lf 26941189365777) (lf 26941189365777)) (node (lf 112713566560397) (lf 7674593222366639472676) (lf 112713566560397) (lf 112713566560397)) (lf 70926889558077)) (node (node (lf 114910844559497) (lf 819750793317302300) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512784544503578646) (lf 113261912113206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974919) (lf 9445777894319919530026) (lf 974919) (lf 974919)) (lf 3195179)) (node (node (lf 303139) (lf 756691606870229022) (lf 303139) (lf 303139)) (node (lf 106115557187757) (lf 1135023662652391508) (lf 106115557187757) (lf 106115557187757)) (lf 1990891) (lf 3424633))) (node (node (node (lf 11074084997) (lf 112163273244748) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 112161460944936) (lf 59927477723173) (lf 59927477723173)) (node (lf 117111747322053) (lf 7674692288364302270476) (lf 117111747322053) (lf 117111747322053)) (lf 9224480056519836713138)) (node (node (lf 918828891447050372) (lf 837748703581650960) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751733905) (lf 819754096281436212) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644900102929432590) (lf 9002812838871671652388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9445872513900345131228)) (node (node (lf 12147925125) (lf 98964099989532) (lf 12147925125) (lf 12147925125)) (node (lf 1581237) (lf 112162668904506) (lf 1581237) (lf 1581237)) (node (lf 1007699) (lf 8707746005082144538672) (lf 1007699) (lf 1007699)) (lf 3391803)) (node (node (lf 6641602578041397330052) (lf 9371729702649489375262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244527) (lf 1153055653616320595) (lf 35738356244527) (lf 35738356244527)) (lf 15906676901) (lf 3441023))) (node (node (node (lf 11208417415) (lf 783705503086903312) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 102266124582956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 8707601871202370748430) (lf 1646665) (lf 1646665)) (lf 1103514964915290292)) (node (node (lf 96217938911371) (lf 139647641436176) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929061900174174208146) (lf 112162266251316) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027448525) (lf 6936768496512700645414) (lf 14027448525) (lf 14027448525)) (lf 140204310388927)) (node (node (lf 1237141) (lf 1144016568389681180) (lf 1237141) (lf 1237141)) (node (lf 105016045559979) (lf 918839885153534016) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 9445831941913494585394) (lf 1810525) (lf 1810525)) (lf 3391821)) (node (node (lf 1384489) (lf 9371765731446508404766) (lf 1384489) (lf 1384489)) (node (lf 69823216672815) (lf 8560036922513145774088) (lf 69823216672815) (lf 69823216672815)) (lf 66527500754985) (lf 116559171977244))) (node (node (node (lf 7379454313395251101828) (lf 86871082516496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403519221931) (lf 98967723868206) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663051) (lf 9002749779680795328532) (lf 1663051) (lf 1663051)) (lf 13872528070710259417176)) (node (node (lf 3288473615) (lf 783718697226534940) (lf 3288473615) (lf 3288473615)) (node (lf 12148170917) (lf 7527109351664846848054) (lf 12148170917) (lf 12148170917)) (node (lf 64327135043605) (lf 9445831935316424818726) (lf 64327135043605) (lf 64327135043605)) (lf 3252619)) (node (node (lf 85837127663780156267462668) (lf 1135020364117164060) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 13422755912) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248788689) (lf 9003056047545201262654) (lf 17248788689) (lf 17248788689)) (lf 3424599)) (node (node (lf 11879653513) (lf 9298077834343338311710) (lf 11879653513) (lf 11879653513)) (node (lf 140200551866543) (lf 6051198665889813790732) (lf 140200551866543) (lf 140200551866543)) (lf 16040943787) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 918841539252813888) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 6863008542915004121128) (lf 24741897609229) (lf 24741897609229)) (node (lf 17248559293) (lf 7010528436916257636364) (lf 17248559293) (lf 17248559293)) (lf 140203773255855)) (node (node (lf 80999653353768227677749252) (lf 7084360451406527102992) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 109962840309806) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323533) (lf 6567806592340562624548) (lf 130306155323533) (lf 130306155323533)) (lf 114852675792889672658288700)) (node (node (lf 936845489248239752) (lf 927837185984806940) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388631) (lf 12214796342) (lf 12282388631) (lf 12282388631)) (node (lf 1728711) (lf 9445534703238575964208) (lf 1728711) (lf 1728711)) (lf 3506477)) (node (node (lf 1351843) (lf 6715389548831227346974) (lf 1351843) (lf 1351843)) (node (lf 139100906021037) (lf 1144052852273938552) (lf 139100906021037) (lf 139100906021037)) (lf 1990819) (lf 3539321))) (node (node (node (lf 13221601413) (lf 1135020366734786638) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 138549740404776) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 9002857861673805905932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727597867093)) (node (node (lf 43432789811215) (lf 105562780467216) (lf 43432789811215) (lf 43432789811215)) (node (lf 864788446778294416) (lf 102266661453876) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405666967695) (lf 8707709969688055742500) (lf 131405666967695) (lf 131405666967695)) (lf 2089087)) (node (node (lf 954862087049461892) (lf 918834384642424860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 8707908134668730171440) (lf 1007643) (lf 1007643)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 7379508364282998194206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356211743) (lf 6936606350433440595976) (lf 35738356211743) (lf 35738356211743)) (lf 7047274535) (lf 864780748316999696))) (node (node (node (lf 40134926016521) (lf 864770297587531792) (lf 40134926016521) (lf 40134926016521)) (node (lf 61027123601455) (lf 109962706092076) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135754527527676485877768) (lf 8707628892800135020558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8523817079)) (node (node (lf 113811198828687) (lf 774706000279355420) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661834773) (lf 9298086853637220974644) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 8781442903887011250214) (lf 14027432137) (lf 14027432137)) (lf 1153061708850118846)) (node (node (lf 1269787) (lf 12885426204) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 954868682172563520) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 9002866895261339729980) (lf 8389369933) (lf 8389369933)) (lf 3359055)) (node (node (lf 26940786663433) (lf 837756400163045406) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405471) (lf 8560081958509419560968) (lf 106115691405471) (lf 106115691405471)) (lf 128108541313192) (lf 10939727900))) (node (node (node (lf 5033517067) (lf 6641584550441164013584) (lf 5033517067) (lf 5033517067)) (node (lf 131403519221903) (lf 6863008546213539004462) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 7010555462912068419604) (lf 1679437) (lf 1679437)) (lf 8389615731)) (node (node (lf 5435957261) (lf 11274616860) (lf 5435957261) (lf 5435957261)) (node (lf 134702322573461) (lf 9371783759039157452854) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 9445525692740786323498) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178765)) (node (node (lf 4228112399) (lf 983068) (lf 4228112399) (lf 4228112399)) (node (lf 33539064438813) (lf 954875279242330188) (lf 33539064438813) (lf 33539064438813)) (node (lf 17181671632) (lf 9003074085033454960744) (lf 17181671632) (lf 17181671632)) (lf 3391835)) (node (node (lf 90068884478223274941366282) (lf 9298113863140357341214) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551833759) (lf 8707529812508821061644) (lf 140200551833759) (lf 140200551833759)) (lf 68726792478797) (lf 1135002774548742190)))) (node (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 9371765736944066543656) (lf 59926403964941) (lf 59926403964941)) (node (lf 565315) (lf 7231916387398939181068) (lf 565315) (lf 565315)) (lf 1144045712696787118)) (node (node (lf 95117487743109) (lf 9371756716550672252944) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 9371873826633658515502) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 8707628904894762926116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141304224768245)) (node (node (lf 12013756563) (lf 1135002771930857500) (lf 12013756563) (lf 12013756563)) (node (lf 16577388711) (lf 1144014369366933558) (lf 16577388711) (lf 16577388711)) (node (lf 1630359) (lf 8560136023695180660784) (lf 1630359) (lf 1630359)) (lf 3424565)) (node (node (lf 1351717) (lf 9371720695450234617886) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 950367285326413872) (lf 139100905971885) (lf 139100905971885)) (lf 7047258149) (lf 3391869))) (node (node (node (lf 7231862348606289805445) (lf 16912769148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 95669054717996) (lf 130303739125925) (lf 130303739125925)) (node (lf 6912811079) (lf 8707908114877520871436) (lf 6912811079) (lf 6912811079)) (lf 68727329169461)) (node (node (lf 87420906365067) (lf 109960827043856) (lf 87420906365067) (lf 87420906365067)) (node (lf 32439284424723) (lf 7822284277342989189172) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071971074416656582) (lf 8560145024297365651492) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 115457138711701987074490430)) (node (node (lf 3691175943) (lf 1144014369366392860) (lf 3691175943) (lf 3691175943)) (node (lf 33539064487963) (lf 138550948364346) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056413) (lf 9445804919216218685488) (lf 2056413) (lf 2056413)) (lf 3522881)) (node (node (lf 88859811084653856798556166) (lf 810734802398773278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 6493893499862860808200) (lf 69823350956063) (lf 69823350956063)) (lf 15638257863) (lf 107212048367632))) (node (node (node (lf 13490004103) (lf 1134986279256293392) (lf 13490004103) (lf 13490004103)) (node (lf 61027123585067) (lf 954857687056285740) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035269) (lf 6936777490517815869454) (lf 128107132035269) (lf 128107132035269)) (lf 17114783975)) (node (node (lf 7600842271574581174410) (lf 837756396002066460) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64324987412501) (lf 9371900851529957670964) (lf 64324987412501) (lf 64324987412501)) (node (lf 941365585509941392) (lf 7010609516003201613862) (lf 941365585509941392) (lf 941365585509941392)) (lf 70927023841345)) (node (node (lf 10671579283) (lf 13422362652) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 138551351017536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810637) (lf 9003056046445689634876) (lf 1810637) (lf 1810637)) (lf 3375445)) (node (node (lf 57727649128485) (lf 105563719991326) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200686117047) (lf 9445579717244617195528) (lf 140200686117047) (lf 140200686117047)) (lf 8255266859) (lf 864780749256523806))) (node (node (node (lf 13624254603) (lf 9297915697060171284496) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 819750797746552878) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710733) (lf 9002812830075578630164) (lf 59928551710733) (lf 59928551710733)) (lf 17114833147)) (node (node (lf 79724190736521) (lf 810742494416699420) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148056213) (lf 9371810780636921724982) (lf 12148056213) (lf 12148056213)) (node (lf 1098999269653364884) (lf 8560136020396645777450) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3440925)) (node (node (lf 104464276209814) (lf 1144052852273938460) (lf 104464276209814) (lf 104464276209814)) (node (lf 68723839311925) (lf 1135019264605880396) (lf 68723839311925) (lf 68723839311925)) (lf 1925349) (lf 3228003)) (node (node (lf 129205167038635) (lf 1134993975838441502) (lf 129205167038635) (lf 129205167038635)) (node (lf 1581121) (lf 6567779557548658819084) (lf 1581121) (lf 1581121)) (lf 1135037413930598604) (lf 864791194952532022))))) (node (node (node (node (node (lf 1106053) (lf 864793393975787578) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 95668786282536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8657575985) (lf 6494001588452941152268) (lf 8657575985) (lf 8657575985)) (lf 1135037413527748780)) (node (node (lf 7453250302387237781643) (lf 6641611572038928285712) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 837765196256067630) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 9445831925420820168724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114816699)) (node (node (lf 97316510998665) (lf 94566053412892) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307680295) (lf 918834387595395126) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 8707718980185845383210) (lf 729111) (lf 729111)) (lf 3490079)) (node (node (lf 4362330141) (lf 7527028273677414498334) (lf 4362330141) (lf 4362330141)) (node (lf 68723570810909) (lf 14228062292) (lf 68723570810909) (lf 68723570810909)) (lf 1990887) (lf 3359091))) (node (node (node (lf 4630814725) (lf 1144021520621748288) (lf 4630814725) (lf 4630814725)) (node (lf 59927477755949) (lf 9371783751342576058408) (lf 59927477755949) (lf 59927477755949)) (node (lf 46734412161093) (lf 6936777489418304241676) (lf 46734412161093) (lf 46734412161093)) (lf 16443662515)) (node (node (lf 918813498284261508) (lf 9371765723749927010320) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751766697) (lf 139649654702126) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465414) (lf 8560081973902582349860) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141304224653501)) (node (node (lf 46732801187861) (lf 918833285130780700) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581239) (lf 9371810782835944980538) (lf 1581239) (lf 1581239)) (node (lf 8120901705) (lf 8707718983484380266544) (lf 8120901705) (lf 8120901705)) (lf 3424567)) (node (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 1135012671898681516) (lf 1098981670956818492) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15638241445) (lf 3359103))) (node (node (node (lf 10134610055) (lf 711647907975233552) (lf 10134610055) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 9297969755648862617644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893165191) (lf 9002677718788222386190) (lf 13893165191) (lf 13893165191)) (lf 1135041812513980628)) (node (node (lf 96217938927759) (lf 954842293893496848) (lf 96217938927759) (lf 96217938927759)) (node (lf 6863008549520194945170) (lf 109963242962996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523155985) (lf 9445777891021384646692) (lf 44535523155985) (lf 44535523155985)) (lf 141304358953199)) (node (node (lf 10671546515) (lf 12482723868) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550600218) (lf 109964048269376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1663131) (lf 9002857882564526833714) (lf 1663131) (lf 1663131)) (lf 3424585)) (node (node (lf 8486285992611741450374) (lf 100066161770526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216705583) (lf 8560027915313891016712) (lf 69823216705583) (lf 69823216705583)) (lf 9076870068535266164902) (lf 102265520603164))) (node (node (node (lf 13490069641) (lf 6715326490739862650896) (lf 13490069641) (lf 13490069641)) (node (lf 97318524510375) (lf 6862999539014284247086) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044945627757707400) (lf 9445831922122285285390) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13872528070710259515496)) (node (node (lf 26939175854093) (lf 86869471903772) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363716799950764785700) (lf 1144013269855305780) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1990867) (lf 9002866883166711824422) (lf 1990867) (lf 1990867)) (lf 17249067201)) (node (node (lf 1946329101) (lf 1135019264605519900) (lf 1946329101) (lf 1946329101)) (node (lf 35738222026805) (lf 112163608428616) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 9445831947411052724284) (lf 778319) (lf 778319)) (lf 3539285)) (node (node (lf 128104984289445) (lf 7822338308443889827870) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911309471) (lf 6493893502061884063756) (lf 105015911309471) (lf 105015911309471)) (lf 15906726059) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 1135014320964337722) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 810740299956912168) (lf 26941055131661) (lf 26941055131661)) (node (lf 17248559295) (lf 6494019602851450667020) (lf 17248559295) (lf 17248559295)) (lf 140203773485231)) (node (node (lf 42333143965709) (lf 9297942718657935556624) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416622121) (lf 105564793733166) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886871693) (lf 8560036937906308562980) (lf 130305886871693) (lf 130305886871693)) (lf 68727329366077)) (node (node (lf 792713258540826760) (lf 837765192095219740) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11437512780695877238806) (lf 116560447045686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 581655) (lf 9003074050948594499626) (lf 581655) (lf 581655)) (lf 3244331)) (node (node (lf 319523) (lf 9297915704756752678942) (lf 319523) (lf 319523)) (node (lf 139101174472891) (lf 16912449656) (lf 139101174472891) (lf 139101174472891)) (lf 1925315) (lf 3449251))) (node (node (node (lf 13221568645) (lf 1135019267223158860) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 113260972589096) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111478853765) (lf 8560136003903971360780) (lf 117111478853765) (lf 117111478853765)) (lf 2007157)) (node (node (lf 918828891648401540) (lf 9297996761853464100880) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 9297978767246163886132) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644899552838074382) (lf 9445534696641506197540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9445872513900345000124)) (node (node (lf 14295408773) (lf 1135006070465789980) (lf 14295408773) (lf 14295408773)) (node (lf 1482921) (lf 918836586618650682) (lf 1482921) (lf 1482921)) (node (lf 679963) (lf 9445615768031868780592) (lf 679963) (lf 679963)) (lf 3440955)) (node (node (lf 8412526040113757855906) (lf 6715425577628246376478) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356244511) (lf 5239505895649074839560) (lf 35738356244511) (lf 35738356244511)) (lf 16443547845) (lf 3473791))) (node (node (node (lf 13356032135) (lf 810727101253779472) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 837764096744439852) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 9002758783581515202574) (lf 57729259970569) (lf 57729259970569)) (lf 9298262528114529304756)) (node (node (lf 113810124955787) (lf 1134986279257047056) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273685835922) (lf 918833288083767348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027448521) (lf 7010555472807673069606) (lf 14027448521) (lf 14027448521)) (lf 1153061709118619886)) (node (node (lf 1237129) (lf 900825483422728220) (lf 1237129) (lf 1237129)) (node (lf 103916399648923) (lf 9371864829330008408128) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820749) (lf 7231979464182001549372) (lf 6241820749) (lf 6241820749)) (lf 3440973)) (node (node (lf 26940786663461) (lf 7084387480700872769566) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672799) (lf 9002758780282980319240) (lf 69823216672799) (lf 69823216672799)) (lf 66527500509225) (lf 116561319460892))) (node (node (node (lf 1138699) (lf 711647914015047696) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 810743598491795502) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302231115) (lf 6936723450620822208532) (lf 5302231115) (lf 5302231115)) (lf 13872528070710125199448)) (node (node (lf 44533509398543) (lf 810740295393411100) (lf 44533509398543) (lf 44533509398543)) (node (lf 12148170901) (lf 102266795671606) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400632900) (lf 6936768498711723900970) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3285391)) (node (node (lf 1302559) (lf 14227767324) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 138551887888456) (lf 33539064504365) (lf 33539064504365)) (node (lf 17181671632) (lf 9445777905315035807806) (lf 17181671632) (lf 17181671632)) (lf 3473751)) (node (node (lf 8560081976655523119240) (lf 113260301500446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551866527) (lf 6124985642184786214924) (lf 140200551866527) (lf 140200551866527)) (lf 16846250155) (lf 1134999476013858856)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 7822239234749645635624) (lf 59926403964965) (lf 59926403964965)) (node (lf 141300197728433) (lf 8707628891700623392780) (lf 141300197728433) (lf 141300197728433)) (lf 1144045712696983758)) (node (node (lf 95117487743115) (lf 98965710602256) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416605713) (lf 9371846805035894243374) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793800333) (lf 6936741473815424745508) (lf 121509793800333) (lf 121509793800333)) (lf 114852675792889672121417788)) (node (node (lf 3422724115) (lf 954858784151683100) (lf 3422724115) (lf 3422724115)) (node (lf 12819292327) (lf 138550679928886) (lf 12819292327) (lf 12819292327)) (node (lf 2023635) (lf 7010609521500759752752) (lf 2023635) (lf 2023635)) (lf 3211569)) (node (node (lf 1368227) (lf 6862963501421172195358) (lf 1368227) (lf 1368227)) (node (lf 106115557138605) (lf 1153037514090479652) (lf 106115557138605) (lf 106115557138605)) (lf 1597603) (lf 3187075))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 139649252048936) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 9445579719443640451084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727597867061)) (node (node (lf 43433863553039) (lf 864770301345923088) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 837768494790950964) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 8781496945983028166692) (lf 113813078204559) (lf 113813078204559)) (lf 115457138711704186634747998)) (node (node (lf 1237015) (lf 12214255644) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 954865383637680186) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825608356753915930) (lf 9445777897618454413360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375425)) (node (node (lf 1368103) (lf 7527082316872943042590) (lf 1368103) (lf 1368103)) (node (lf 69823350956087) (lf 7010393326728413020168) (lf 69823350956087) (lf 69823350956087)) (lf 7449927719) (lf 10939924496))) (node (node (node (lf 9731907719) (lf 918813493921284112) (lf 9731907719) (lf 9731907719)) (node (lf 61026184060943) (lf 112161729380396) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485861384) (lf 6936768483318561112078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121147447)) (node (node (lf 6420178585566483398790) (lf 783713199668314140) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325524299827) (lf 116560312827956) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912724066449) (lf 9002803832771928522790) (lf 114912724066449) (lf 114912724066449)) (lf 1148555360443678910)) (node (node (lf 2080612379) (lf 105561169854492) (lf 2080612379) (lf 2080612379)) (node (lf 138001260109995) (lf 9298113881832055013440) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 8707746011679214305340) (lf 6241755165) (lf 6241755165)) (lf 3408207)) (node (node (lf 57727649128487) (lf 9297996769550045495326) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117051) (lf 7010609499510527197192) (lf 140200686117051) (lf 140200686117051)) (lf 128108407095464) (lf 138549404860444))) (node (node (node (lf 9597722763) (lf 6715371526736136437776) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 7084369475098456277038) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162635) (lf 8707655917696434176020) (lf 59928820162635) (lf 59928820162635)) (lf 8389615675)) (node (node (lf 44533509398541) (lf 92367030124572) (lf 44533509398541) (lf 44533509398541)) (node (lf 12685058213) (lf 105565330604086) (lf 12685058213) (lf 12685058213)) (node (lf 134704470204565) (lf 6936777505910978658346) (lf 134704470204565) (lf 134704470204565)) (lf 3162383)) (node (node (lf 86441664369572064459407374) (lf 16912449564) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860077) (lf 13691191372) (lf 68723570860077) (lf 68723570860077)) (node (lf 2097360) (lf 9445795942803289505896) (lf 2097360) (lf 2097360)) (lf 3490139)) (node (node (lf 102816082665643) (lf 10604183582) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551768223) (lf 9002677717688710758412) (lf 140200551768223) (lf 140200551768223)) (lf 68726792429645) (lf 1144009973803499566)))) (node (node (node (node (lf 1335443) (lf 105564055994432) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 7822257249148155150376) (lf 33538393350181) (lf 33538393350181)) (node (lf 1614019) (lf 8560081960708442816524) (lf 1614019) (lf 1614019)) (lf 1144045712428351662)) (node (node (lf 112709673787525) (lf 6863008529720864587792) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524526737) (lf 116559910174766) (lf 97318524526737) (lf 97318524526737)) (node (lf 8117504253868195217548) (lf 9445498667844487168036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141304224768189)) (node (node (lf 7748434236364146507923) (lf 1144009971319816220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 9372080996614564446262) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 8707709976285125509168) (lf 2023575) (lf 2023575)) (lf 3506485)) (node (node (lf 29140078370853) (lf 6641611579735509680158) (lf 29140078370853) (lf 29140078370853)) (node (lf 864795044787683500) (lf 846774592051052594) (lf 864795044787683500) (lf 864795044787683500)) (lf 6778560549) (lf 3416479))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884139) (lf 6862999537914772619308) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893181639) (lf 9445777877827245113356) (lf 13893181639) (lf 13893181639)) (lf 139104664576213)) (node (node (lf 96216999387275) (lf 112159850332176) (lf 96216999387275) (lf 96216999387275)) (node (lf 63225878470707) (lf 105565196386356) (lf 63225878470707) (lf 63225878470707)) (node (lf 936862535504150670) (lf 8707718976887310499876) (lf 936862535504150670) (lf 936862535504150670)) (lf 115457101795695841518534718)) (node (node (lf 1237139) (lf 864793387331960860) (lf 1237139) (lf 1237139)) (node (lf 34638576115755) (lf 139650460008506) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 9445831940813982957616) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 96218610196615) (lf 9297969747952281223198) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638576148527) (lf 6936615357632695353352) (lf 34638576148527) (lf 34638576148527)) (lf 16040911047) (lf 1134996725959720976))) (node (node (node (lf 9731907717) (lf 1143993478645252112) (lf 9731907717) (lf 9731907717)) (node (lf 61026049810447) (lf 11543707692) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 7674692289463813898254) (lf 114912455598217) (lf 114912455598217)) (lf 17114783927)) (node (node (lf 7600842271574581174406) (lf 864777994168942620) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538661720085) (lf 12080578612) (lf 33538661720085) (lf 33538661720085)) (node (lf 696403) (lf 7231970444888118886438) (lf 696403) (lf 696403)) (lf 70927023808577)) (node (node (lf 10671579275) (lf 1135017065582231580) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 139650862661696) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2072797) (lf 9445777904215524180028) (lf 2072797) (lf 2072797)) (lf 3391829)) (node (node (lf 57727112224777) (lf 864777997927317534) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691307167) (lf 9002866866674037407752) (lf 106115691307167) (lf 106115691307167)) (lf 7181262891) (lf 918841536971112478))) (node (node (node (lf 11476787339) (lf 9371702673355143708688) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 9371765740242601426990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 7010609506107596963860) (lf 59928551661581) (lf 59928551661581)) (lf 16980599027)) (node (node (lf 97316511015053) (lf 819749693805658140) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443154597) (lf 109963377180726) (lf 16443154597) (lf 16443154597)) (node (lf 1098995421161226388) (lf 8707709972986590625834) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490077)) (node (node (lf 104464276209806) (lf 6420223629252828135454) (lf 104464276209806) (lf 104464276209806)) (node (lf 68723839311917) (lf 116562057658446) (lf 68723839311917) (lf 68723839311917)) (lf 1990885) (lf 3260771)) (node (node (lf 6862972516324592599178) (lf 1144001175227400222) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362592317) (lf 6936714439023520940044) (lf 4362592317) (lf 4362592317)) (lf 1135037413930598572) (lf 12215148598))))) (node (node (node (node (node (lf 1138821) (lf 12483584058) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 9371729708147047514152) (lf 1417261) (lf 1417261)) (node (lf 11806492703664705601584) (lf 6936723446222775697420) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1957999)) (node (node (lf 1155085) (lf 6715398548333900709904) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9297996778346138517550) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 6494001601647080685604) (lf 130306155323595) (lf 130306155323595)) (lf 2072701)) (node (node (lf 114908697043081) (lf 1144008871808172060) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437260579116744491030) (lf 9298077847537477845046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974931) (lf 9002866885365735079978) (lf 974931) (lf 974931)) (lf 3326245)) (node (node (lf 4362330129) (lf 7822176178857304195102) (lf 4362330129) (lf 4362330129)) (node (lf 68723570745373) (lf 138552693194836) (lf 68723570745373) (lf 68723570745373)) (lf 1892547) (lf 3375481))) (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 105564391079976) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412128261) (lf 7010609501709550452748) (lf 46734412128261) (lf 46734412128261)) (lf 16577880243)) (node (node (lf 7527046280383705464964) (lf 7527109330774125920272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390276241) (lf 6863008549512073887796) (lf 97318390276241) (lf 97318390276241)) (node (lf 100948774286038799349235726) (lf 8707655926492527198244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141304224522429)) (node (node (lf 12147925139) (lf 927840484519739420) (lf 12147925139) (lf 12147925139)) (node (lf 1499305) (lf 109963645616186) (lf 1499305) (lf 1499305)) (node (lf 1007709) (lf 8781505959779352690736) (lf 1007709) (lf 1007709)) (lf 3506487)) (node (node (lf 125906229502117) (lf 783713204634501150) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 1153037515701092412) (lf 1564735) (lf 1564735)) (lf 16443613413) (lf 3383707))) (node (node (node (lf 11208351879) (lf 756683904920027152) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 6863008545114027376684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503777927) (lf 6272631653468280750094) (lf 15503777927) (lf 15503777927)) (lf 1135041812513980596)) (node (node (lf 113810124972175) (lf 9664659472) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061901273753084066) (lf 9298059832039456702516) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523123217) (lf 9445795905419894161444) (lf 44535523123217) (lf 44535523123217)) (lf 141304358953151)) (node (node (lf 10671546503) (lf 102262634922012) (lf 10671546503) (lf 10671546503)) (node (lf 94905178115550791936065562) (lf 900825486644019264) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2056347) (lf 9445579740334361378866) (lf 2056347) (lf 2056347)) (lf 3457353)) (node (node (lf 8486322021408760414342) (lf 819742001653530654) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705567) (lf 9445471630853560107016) (lf 69823216705567) (lf 69823216705567)) (lf 1908841) (lf 105564055535644))) (node (node (node (lf 110512261177481) (lf 6862900443329807499280) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015240155307) (lf 7084360467899201519662) (lf 105015240155307) (lf 105015240155307)) (node (lf 1044949476249747592) (lf 6567779561946705330196) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13872528070710259515480)) (node (node (lf 44531361898509) (lf 1134993975837704220) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950764785684) (lf 9372080995515052818484) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728659) (lf 8560226090190170095654) (lf 1728659) (lf 1728659)) (lf 17249050817)) (node (node (lf 4093878293) (lf 1144026463994478620) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026797) (lf 113263120072776) (lf 35738222026797) (lf 35738222026797)) (node (lf 1040479) (lf 9002893917958615629886) (lf 1040479) (lf 1040479)) (lf 3359063)) (node (node (lf 11342749833) (lf 112160789856286) (lf 11342749833) (lf 11342749833)) (node (lf 140200551866551) (lf 6936615359831718608908) (lf 140200551866551) (lf 140200551866551)) (lf 16846282987) (lf 1144001175226703902)))) (node (node (node (node (lf 1138823) (lf 1144016570873266234) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 9297969753449839362088) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197744817) (lf 6567806579146423091212) (lf 141300197744817) (lf 141300197744817)) (lf 140203773452495)) (node (node (lf 42334217707533) (lf 6715425569931664982032) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189333009) (lf 864786794020339758) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306155323589) (lf 9445480653445977653284) (lf 130306155323589) (lf 130306155323589)) (lf 114852675792889672658419804)) (node (node (lf 936828446616682632) (lf 900815587817930780) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512784544503480342) (lf 954863184614424630) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974871) (lf 9445795908718429044778) (lf 974871) (lf 974871)) (lf 3326251)) (node (node (lf 352291) (lf 9371702681051725103134) (lf 352291) (lf 352291)) (node (lf 103916399665325) (lf 17046683768) (lf 103916399665325) (lf 103916399665325)) (lf 1925283) (lf 3473785))) (node (node (node (lf 10000375941) (lf 1144026468625399884) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723149) (lf 116559507521576) (lf 59927477723149) (lf 59927477723149)) (node (lf 117111747289221) (lf 8707709956493916209164) (lf 117111747289221) (lf 117111747289221)) (lf 66528306159701)) (node (node (lf 1171471) (lf 9371783738148436525072) (lf 1171471) (lf 1171471)) (node (lf 864788446912544912) (lf 9371765743541136310324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858300559) (lf 7010609514903689986084) (lf 114912858300559) (lf 114912858300559)) (lf 9445872513899808129212)) (node (node (lf 14295670933) (lf 1144013269854748700) (lf 14295670933) (lf 14295670933)) (node (lf 1581225) (lf 9298077849736501100602) (lf 1581225) (lf 1581225)) (node (lf 1007691) (lf 8560226095687728234544) (lf 1007691) (lf 1007691)) (lf 3506491)) (node (node (lf 8412490009117514285188) (lf 6862999530218191224862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 6124949611188743929864) (lf 69823350956091) (lf 69823350956091)) (lf 16443547813) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 819734300642738192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060971) (lf 9371783753541599313964) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877828) (lf 9445480641351349747726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135041811574325428)) (node (node (lf 96217938911367) (lf 9372080975723843518480) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 9298077846437966217268) (lf 1482805) (lf 1482805)) (node (lf 114912858284177) (lf 7674638259462424887334) (lf 114912858284177) (lf 114912858284177)) (lf 1153061709118619838)) (node (node (lf 1220745) (lf 918839882200645660) (lf 1220745) (lf 1220745)) (node (lf 105015911211163) (lf 113262583201856) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369941) (lf 8560145037491505184828) (lf 8389369941) (lf 8389369941)) (lf 3457357)) (node (node (lf 22542605918217) (lf 7822257243650597011486) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216607263) (lf 6936768480020026228744) (lf 69823216607263) (lf 69823216607263)) (lf 128108541542600) (lf 1335324))) (node (node (node (lf 1006739467) (lf 9297870661063897497616) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 9297969756748374245422) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893214411) (lf 6936741465019331723284) (lf 13893214411) (lf 13893214411)) (lf 2056315)) (node (node (lf 1140957193) (lf 819747494782369820) (lf 1140957193) (lf 1140957193)) (node (lf 16443154611) (lf 837769594302578742) (lf 16443154611) (lf 16443154611)) (node (lf 102762089264516544363790356) (lf 7010555475006696325162) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293443)) (node (node (lf 2080563215) (lf 1135023662652096540) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504349) (lf 139651399532616) (lf 33539064504349) (lf 33539064504349)) (node (lf 1802448) (lf 9445831948510564352062) (lf 1802448) (lf 1802448)) (lf 3490135)) (node (node (lf 1400875) (lf 116558836432926) (lf 1400875) (lf 1400875)) (node (lf 105015642808479) (lf 6493920523659648335884) (lf 105015642808479) (lf 105015642808479)) (lf 15772246187) (lf 13087637548)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 819747499211669544) (lf 33538124898317) (lf 33538124898317)) (node (lf 17248559281) (lf 6936768482219049484300) (lf 17248559281) (lf 17248559281)) (lf 1144045712696983726)) (node (node (lf 112709673787531) (lf 810727105817378832) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416572945) (lf 112161863598126) (lf 35737416572945) (lf 35737416572945)) (node (lf 130305886822541) (lf 7010528450110397169700) (lf 130305886822541) (lf 130305886822541)) (lf 114852565098911132447113276)) (node (node (lf 12013707411) (lf 11677319196) (lf 12013707411) (lf 12013707411)) (node (lf 16577454263) (lf 139650191573046) (lf 16577454263) (lf 16577454263)) (node (lf 1728663) (lf 7231970450385677025328) (lf 1728663) (lf 1728663)) (lf 3277107)) (node (node (lf 1400995) (lf 94568603549726) (lf 1400995) (lf 1400995)) (node (lf 139101174472885) (lf 950356289538883622) (lf 139101174472885) (lf 139101174472885)) (lf 8929278100447367282850) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1335416) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 1134999473396580392) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 8707718963693170966540) (lf 1630279) (lf 1630279)) (lf 66528306045013)) (node (node (lf 43433863667727) (lf 9298023783451228373008) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439284441139) (lf 9297996781644673400884) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 9002857874867945439268) (lf 131405532717199) (lf 131405532717199)) (lf 115457138711704186634616894)) (node (node (lf 3691175955) (lf 100063611633692) (lf 3691175955) (lf 3691175955)) (node (lf 34638710399019) (lf 9298113878533520130106) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810643) (lf 9003074054247129382960) (lf 1810643) (lf 1810643)) (lf 3408193)) (node (node (lf 30239724216359) (lf 7822230222052832739358) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356146207) (lf 8559919828922833928200) (lf 35738356146207) (lf 35738356146207)) (lf 16040927463) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 9663905808) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841409253391) (lf 113261241024556) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 7010555459613533536270) (lf 128107132035271) (lf 128107132035271)) (lf 8523800631)) (node (node (lf 7600770206283894702214) (lf 810734797835190300) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 29140480991253) (lf 954862085102796852) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 9445525690541763067942) (lf 14027432081) (lf 14027432081)) (lf 2105473)) (node (node (lf 3959660571) (lf 1135012667535654940) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 9371900858127027437632) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369885) (lf 9002893916859104002108) (lf 8389369885) (lf 8389369885)) (lf 3440975)) (node (node (lf 57727112241161) (lf 9371783745845017919518) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372719) (lf 8560136001704948105224) (lf 106115691372719) (lf 106115691372719)) (lf 7315742763) (lf 138551552344092))) (node (node (node (lf 10403029131) (lf 6862945479326081286160) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 7527091332868290822190) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 8781442893991406600212) (lf 59928551710789) (lf 59928551710789)) (lf 8523833451)) (node (node (lf 3288473609) (lf 1134999473395925020) (lf 3288473609) (lf 3288473609)) (node (lf 12685058197) (lf 864791192066850870) (lf 12685058197) (lf 12685058197)) (node (lf 1098999269653364932) (lf 8707664936990316838954) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3375389)) (node (node (lf 105014032031887) (lf 17046683676) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860061) (lf 138552156323916) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 9445831971600308535400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 129204361732267) (lf 138549069316126) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371810785588751548590) (lf 6272631652368769122316) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 68726792233005) (lf 864790095440904244)))) (node (node (node (node (lf 7158066364012550996100) (lf 107215269593152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 102265856147496) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630403) (lf 8707655913298387664908) (lf 1630403) (lf 1630403)) (lf 9372022478413690945710)) (node (node (lf 112711552868493) (lf 100065222246416) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783081) (lf 9371900848231422787630) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707854109071898132620) (lf 6936768495413189017636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139105067245805)) (node (node (lf 1220629) (lf 819754091852234780) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254024700054) (lf 9002857881465015205936) (lf 135254024700054) (lf 135254024700054)) (lf 3522869)) (node (node (lf 88255274378863047984037892) (lf 6715398556030482104350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135012671898730676) (lf 846774592856358962) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 15906709733) (lf 3441021))) (node (node (node (lf 9597689991) (lf 17046986878) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 7822230229749414133804) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503794375) (lf 9003074034455920082956) (lf 15503794375) (lf 15503794375)) (lf 139104664461525)) (node (node (lf 87420906365063) (lf 113259361976336) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031319405306755432466) (lf 864790092555223092) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071970524325265550) (lf 9445588739837034741796) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141304358985975)) (node (node (lf 1302679) (lf 900822184887795740) (lf 1302679) (lf 1302679)) (node (lf 94902964506261946789871642) (lf 1135009369001230394) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056403) (lf 7010609522600271380530) (lf 2056403) (lf 2056403)) (lf 3342661)) (node (node (lf 100616656707719) (lf 9371756724247253647390) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638576148511) (lf 6125057697579801018376) (lf 34638576148511) (lf 34638576148511)) (lf 16040911015) (lf 89620801110044))) (node (node (node (lf 11342520453) (lf 6346391609265000529936) (lf 11342520453) (lf 11342520453)) (node (lf 34637770711055) (lf 138550008840236) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035209) (lf 8707709957593427836942) (lf 128107132035209) (lf 128107132035209)) (lf 16577781943)) (node (node (lf 7600842271574514024582) (lf 900806791724777500) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64325524299813) (lf 138550545711156) (lf 64325524299813) (lf 64325524299813)) (node (lf 942163) (lf 8560136018197622521894) (lf 942163) (lf 942163)) (lf 70926889590849)) (node (node (lf 12550660251) (lf 1144024264971190300) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 1135012667536113728) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 9003074060844199149628) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 57727649128457) (lf 9298023791147809767454) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200686117039) (lf 9445588724443871952904) (lf 140200686117039) (lf 140200686117039)) (lf 16040960235) (lf 10603487262))) (node (node (node (lf 13624270987) (lf 6641602564839673528336) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 7084387489496965791790) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 8560136008302017871892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16980598971)) (node (node (lf 114908697059469) (lf 918828887084204060) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154581) (lf 900819989085880374) (lf 16443154581) (lf 16443154581)) (node (lf 729171) (lf 8781496949281563050026) (lf 729171) (lf 729171)) (lf 3522845)) (node (node (lf 104464276177038) (lf 6641584558137745408030) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723839311901) (lf 13825409102) (lf 68723839311901) (lf 68723839311901)) (lf 1876163) (lf 3309923)) (node (node (lf 8633913991695816810658) (lf 9372080983420424912926) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 4362592305) (lf 8560027917512914272268) (lf 4362592305) (lf 4362592305)) (lf 1067481769849749676) (lf 13087719478))))))
set_option maxRecDepth 524288 in
private def p22941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70e0ca81c2838306540e044f989c213e227ec4e109f911c62108470886310742184433883a10ca224c41f089108160cb820483ff065c0ff4203832e080a100c19704010b2e0cc82ca859b066416642c983320b22162c19905890b1e0cc82c69afb06646be477b832e1dea264c13d02a1014e26480529d2310fc28f44cf887a133c2334e8f818a057c1f4817c9d1b38943334e8b87e637f2744c67b1cd13a1e21e851e9d0b108c2314ded8c7637b2741c7a10ea31de43a84ded89ba155c1c28dec9d031d8c3d047438872120422887430e9537b634981251bd939fe6f5844e9cfb38dc33440bb817602fc00f4e7b8ab6134c2b74e798caa199a738ce450d25397e37485709c3f156c265849a9c1f194c36c86710aae0e1431a8e4f0d251e6e3c486628ebb194c36c86710a4618cc33387890f3a1d743cd8e1e9b43368420348838326383a3d2c1b719951dde70a8a510eee0da450081890f4a397c441855d1b39397e33c83af0aba384c6ce86d71ce2397c6efcddf080d1e9652887771402384c36b87a514c139de1f7817e8f4b19e41d78e710f4a1e9c3c38a5d14a6194c73ac5251ce717343354e718ace1adc3298a5c8eef1ddc52547458f1a1d1237fc73d0dfd39be09f806502a139b633587870f4e159c3d286b69bc719e42b383c10cae1ada395cde30e5539ae33c83c11c2d115632a866a80a71734029842508a939a61f98dd29beb027400f44ef89ba13ba3bbcdf5030a2942377c5cd14a5114e21c84528007000c3bb86ee9c23190470844fb89c2158427d4e6782a2050c1984e6580ca044c0888075015600cc01784631cc7146c0a84df59bea265a3b1c7790ec5398602480d88ea71e9c3a94e5f852e22026faca5102be157409f8dd90ade05e41f48df51cbb06244404df587ca04fc080815106620bdc09f815f0cfe040405d815105fe0bb4358835f032e37d272dc4dd0a46049431c855109e110ae270842a9cb3173429280530872131c2294e5787da376272acbd1199a073c6504e1189c215847084e53836e0c3a728c4e11c21393e3338e459c8a1e6a726cdef0e6d392e71b86669c9304a400f4e478256007a722c79d0f11390e37e87790f41390633a86351c7f0dc43494e3d8a7614f41ad4e3b89ba18cc2784dd587ce375271cc4b301b537f629e8dfc9c6f364c3c44e3580ba015400f4e338c72199a718c6531bcd38be0ac8e2d861638ae1a187238e4638a63ce872a9c4f137421284ec9be319c46f847218f4e1c826d9c6671b661c82712cdf30f0d1d9e3d387670a211cee39e873a9c471eb43acc7830eb1388631a86669b0319546c04e1f8aae1374319869302ce13c270ec6cf1c3714740bd4e198dce384a70bc2b706b1360e1f68d829c2b1b84709c55d0ae1384609784fa9c1f16940d64e0d87a6360a6e5c4e11b95382e2ad84d70add32b616f8cac9c130c2c392c78d0e49377e6ef87a49c0f13842af84fa9c0b138427d4e018b3e17f227bc4e109ed184608b82c48c1b1834308859686070c0c1df8e009c0719d41b586929c030b3c16383711bff0adc69f43d987b237f60a4817a9bf7057405d81789bf3378c3ae4df7827a050400f4df58bca08026f9c7a70f4937761bf8ddc9be3159c32b83cd0d6d37be3ce879a9bdb1e7c6f484f08ebf1d7c349878d0f3d37ae3ae87438f3a1d0a6f4c78d0ebd0f961f281491b05379e2b386710db6377435b8de58f36378e3ce87a89bc314cc34947058ef21c1237cc79d0df1377e3d387349bbb1b6c6edc6710d25376609f8d829baf05740bd419f804a067a215c55f085613e22e1c5c30b82147a6eac6851ba719743674db7832a170c6db4dc9832a0cc418d851f0b8637226e8c02f015507de0fb85969b9f01e4051477b8bca01e411f82028d531aa42d38602815b01e43bd40a98152001c0564dcd8b5a191a6e5c55909f5372602681c49b8b01f46e24dc787f60cc2245c54900f6122c0554dc584d208026e1c59f0bfe12662c185d0891b02ac24684990a91370620582b09b7f110400f4dbd8b0a15f42e84dbb822e04ca6dcc59f0ba136de02681c69b6b058c0b0801e9b671e9c3c34435883a125c21a4db1958a282c2e68adc9b5f107421a4dad809a147a6d5c04703891e5e0e081c3001e160c10247818b5e064c17e81ac8e2f064c01c85b103611bc62db85d08bc715dc37887808973107c02484b90b7a11222f0c5fb0bc2178c2a4470b8f2e1c2a376c6ed0e2d36a620e80390b6210ca6d3c5e50bfd1dee13381fc8e07064c01c85b1035d1bae375877b0aed18162ac856e8c0318042bd86048e031e9c38046ab8b521aaa06ec5110e061e343b540db81b6003c06e4da58db21b7c5ae48c5912e231431d88cc9b4701f42f282049b431e2c3c687388bab17544f14d9f8f1e1d1e3c187469b3b13642b745d5931217344fa45d38baa15e42e94d9b89c2147a5e2c1d5039a2f126ccc4cb08de12f213bc2770c3317ac30c4d978bda08026cac15d003d179e2f485e70a91364e3ce875c9b231d7c3c686fa890311b42404d8f8cfe07d41c9835c9b1b10f426684bc9b171a143684d898ab215744f94d8789a6156c2b6461d8cfe1ac230dc61d0b06186a1acc15706de0d0a1abc3590a8e0d5a6c2c5a10b9d360e0af817a9b030adc1854d7f82a2018c198407b80ee01ec2a44d7d822e0b226bdc02f0149) (q (ReplayFast.packedGroup 6 0x8b464a4f85806206aa355c3bf077a267231fc5610c7e1aac27b4f839cb6049438fc7650e3e0ba27c0c26b0bd607fa643c1d7190d078e0f181aa9ea726ec7a989c69eff005c0994f7d824a39f27bdc4f702653de631c8e7c9eef16ac0d64f75805e04ca7b9c555012205aa7b8c5590ae11e9e32987a69edf01d40524f6d80f202927b5c195032607b27b4c035007213e27b3c1c90cb616fc36a4f658b4e191a314c2c70c52189c3674f638a7614f41ae4f6183ea090a712c6d90ce21ad63338e250d693d7e00280a49ebb170c0e44eb5805e00cc27c4e9f8c1210e42368e9f0d7902ee0a280ba9b2b0d7475a8356817702ec0a3c14502fe05f40a38d94817b02f4060801e9eb719d43494f5980ea03627abc51b08c9030e22280c309793d5600482c8828b056c0a2817a9ea70adc4e94f51841234427a0c15906e219d47a04f4f877e04e46c081590e4e1c140ba4f4d87a605f27a5c6671c8a1a6238ec6391cb604941b782b70e3939ae735872b1bc53d2601380a49e8f11b42544f4583ea0d5a7a1c62905913a5e0a38e969e5b156c7964aab963218ec5554f41856e0efc7158d809e771b9479d4f3f8db225d279ec6550ca624ea79dce1b0ae13b4e769866a9b47092c6d182409e7319543298b169e6f13642334f359e6e232a70dc53d0a760f8470d8f349e6f1b644644f3587c21b3a799c6070d993cc61ee817e9e5f13642ba4e7d8a4639f42784f2d89ae15ca6c0c1391b013cae39384390ed13ca615b83bf06e234fa242c54d084a12126c0c3bf1b013c9e29a87a09e4b19547794f2389e21c7638e82e69e4317dc34a4b1d8caa194c58e4e098c6a382278dcf1b1e463c84676822918193c8e104821f043a3042790c2110426305a78dcf1b193e2fe410b8c909e373c6c5fb822319293c7e1048221043a33f278ec211042a347278dc20d04162ff278cc0351e2f16bc0d94f159e2a0f3c1e289c09e2b267c1e38a729e273c3c1e083cd13413c467888aef16360f1453d4f119e1e2a141df89a69e1f0f241de83cb13ad352e5358ab303e229026a3c6bb1c4a19aa2ddc54d09e1115e22b851e8b7316ec2dc851e995b352c7878cad1a8d3c3e16a82d91971352e6648d4b1ac93c36329865511493c2e69e80eb18c93c262918f078c72153475b4f05884a13ba781ce811bb53c0631c88989dff18d4746c6711d1a1ada77ec00704013bee6f4879f0d2d3be62fb8d5e9db3109476c4d4b85a2352a77bc3d103ea0d7277ac4130ae13bce29186330a9e3ada38ec7630e393bc655586331559250e1c28371128538267278e408e4719546f183c1056e38243d54715856e0f0432b8e6b0e460c2a385c70b0e293bbe33883c70f2e379435b4eed8dfa1cba775c6330ccd3ba63388dec9dcf19e41e286b69dcb01e41004ee388421522770c63b0e0d38fe28e81808e67194c33345978bbe165a383c6751c7d183e39987068c17183c30585969dbf16a421946698caa19a276ec1251cfd3b6e0ae80cd02f11d3e224851e890b13b43a784849db31534240874f09d938de2768e370cc53b5e33a873e9dab18ec092838519053b4e3b487909da304e46f886570ed61eaa6c2c5a11b0a3b3e2c286468e630d0c39887a29d9b01d40514ecb8d0a1b52764c43d09753b1e236873e9d8b14740a84ec388721e12065c0cb019e007a760c5cd08a93afe32b8ddc8b6316c46d74ebd884618b427b4e898dc23a2275dc3f302f53ae63ac87ad0d753ade72584f09d6b18a46be4eb3894a388c35a4eb18cba0fcc36a4eaf87da3ab634286ce9d57143c3334ea98f5237bc3cb4ea78ce2194c35a4e8589ba119c234843708460c4c6c984ec9bd737ac27645e79d0a13b225bc5e7096e11c2752c439094d3a8e01684309d4300cc0554e9f9c4612923a7c74f0ec13a763908d809d3712ac71186b89cff15342128e7f09dd3a6629a87ae9d2f051400f4e958ca6377633886b6978b05e40af83f68ee316b4219464f9c6e13b2237c46f09751926327857d0c91000e00187708f4f19e435b479d8b4610ca3cbc5570cea0ddc3494795807216c40d9478d9b5207b23c5c67b0d991e1623684a48f0700dc219477f805200b427c477d8086147a3bcc7530e910c0e199830280a71484029419f8b3a067a3bac5571bb91dce0cb8796815b08d4056473d83a62f1215fc191057d06ee0c681ba83e7063c0f94429883610a2253c565094d13c626e84f089db137427644f389ba13ca35bc5670d6d05d62b481748d73159c35c46b58ace1ad235ec5670d7912b62b284ac8957159425544a58aca1292254c56509511cc639e87308e3f1cf438f45358ef214d23b4c7790ed11bf63bc86fc8e9f1e0c3a7476b8f1a1daa3b7c78d0f151c6e3c6871a8edb1e743b6474b8f3a1d2a38cc79d0e3118863d386208e7f1e9c3b747298f4e1ca2399c7330e7d1bd63ca86f48c431e1431045778efa15da3b8c77f0aed14d63ba85348edf1dc429a476d8ee614d2288c76d0a211dae3b585108ed31dbc28843138ed21442177c2ef0c4a046418982c89d2704fc0bd46bb8ace1aea308c1990c2137160cb8dc49b5706546d54da3832e368a13bc5bf04ed365e0cb8d968367064c0d941b1832606c2315c4e50c550476273811c835b064c0d641af832606ba0d5c1930355071e0ca81c6839306540e441fd832e07f20e2c1950389) (ReplayFast.packedGroup 6 0x64c0cb82408dc71b8c7f6479d8dca15c222dc45b0f390bb608b82ed059140262918e3aa00f167c8018db8895f12bc2a445ab8b5606c2802c5e50bf5400e2c185fa8ebf19d43af4f9f89a211c27b2cff91ec922767cf83c7079a22726e9c6e507b70f6c6e950018dde35da7ffc6550ca6286a7fec57b0b1619127fdc65d0da53fe62be858b0bf536ce2b48db29fef182405a8f469feb17940ff4e998cf23a646f14ff383f20d727f8c5f70706149a7f7c5af03613bfe3298efe9fdb19ec3574feb83ea0a0a13fc1f504fd3fa63d085070a693f9e2e6854d084a193a7f2c5070ccd3f8e1ea8d8a9e4319d479047a7878e1e9a790c3751e413f861ea8eac9fbf17dc04784829fbb1ff43ff801e9fb73d0456a4fd9958a3d0459344779bde364c2a985230c6613b423b87ca9faf16bc3234f3386ae0c4413f468f8c6618d456a447788ee1a3a726c1f1068935263bf81509a8339143324cf786f618d43494c5f880e39342934c538ca23cca625c5f716752bee6538f1319e12aee32a865315f50ce619c86350c662aea19ccac10c722d5219bcc5f189608446294335866a34146a483391aa10cd619b8cfd066a33da19bc33d066e35027eac41f09c6147a7b5c5810b12173c7b54fd392b617344794d6d812a026c00f44c982521322327c5230c9d1c7e160811c8a2f145c0a845bb8e3e16ea610cc2109d62fba08ec13d023932fe0a0804e97bf2f7c6b681dd197d31ce3298e4a87fb31cc1ff83fd1a47345c68f84eb18e131ce7d684031a5231cc2758d229f5b31f46a684eb1aa532360328c8d1f593f4623384630b4636ba783c15100d20cc2719c5231c6537ae75d867906ca0adc3e6c7a91c520d0a3e5c4dd0a9a1db2376c7cb0f9a007a317c5250aa6109431985779bd6113a0b7c6530ea605bc7de42bf8c6e18bc15f86ed0aed179e29186391e0e199c08f878902a2364c28d85e68ccb1994281866c9f9f194c2a9863506f6379a7e6c6bb1daf388c7a3464f8c9e19b26d9c1591dad360632a8db31b013f2e0a0805b02a1392e292854d084a18e47254fc98c66148c32983bb1d1905be0b784a69f8f197432c82c89f8b13342b74fc38bee265a7e0c553084a3ed273bc1491ced3efe70283410c5a108c3368d9f9b3e113a14ac29506ce101a7dec5671be61d9c7ddc52b1f6d3ee6268856e9e3b15347824f158b1206540cb858f0c2a09fa02bc2a10182015c0864e258ca6389273fc5211cfd1a462f286909e27082478e4ef79e2a1acc789462187163bda26fc4df0c413aee36e8fb8978301e45e041e38056078a0cfc1491d75062e0c5819e815b065c0564e0d827e383278cc3011e313ee633c83af1f6f194c35b4fb58c66392e72584ec896f152403f84b69c9f194c7278dda9da3057c33f85630a91387e0af81789acf1b9c7b84c8d8b0e15fc2e8475f8c761d7c27847ef905217dc3f74bd38f5237bc6ed47eb883a108470f43d797a6323470c841d0b2215fc2b487eb0dae1b94033849b097620c441c8829104e20f442084c308da10e432985530a4a19c475986090fe23ebc322883509ba18cc2128ed109da1ffc3ad83d70ece05c46b34faf8ab23eba6b8c55909ed12ee210858d083e161c26884bb0979126e20e84210ab6135c24d4067883a107c2c3857f09b2118423180670ba11fae7b88f2d1e5e15fc2c385cf0b22191420e88391052209c41e8835084a18cc6b885cd065e1faa7d9c08f09093ec62ad85709f5f10742c8857f1f5e13e2646ce190b1a15fc64685fa9f5f13dc0978646991b382c5e9c7b703061f4225dc0c90c2e12ea5e5c617097d1cf65df8bd30e7a32340ec8bca9f5b107420f84649f57066c7c3822b1f190d3e1a785489f531bfc0b54fa787ae10627d2c09117f93d467a88ca89f47138c20f86998cba1a627d0c06508c52f4e5df8bd3194a073c66846998286147a348c2370bfd0bc61c781f504860bc41ab43418ab213e219fc3410a660cfa293c6910a4e1a6221ac0330b5210d27cfc8af077e22927cec3c313353e6e0cc819706bd3e660cb82030b1a007a7cbc00b01553e5603c81fc9f27160c2ff4f918b7e071a45cc18311713c9e2df81c29b8b011c0e04995808207024c7c995131e0f2450d4995879e0f2c4c045db8bb6177479386968a1f00fc06b4309878a0f3c4ca43078612143c183470b80fa09d410042998bca08dc6e2424f8bb2093c14c870b03e51ae630486b89edf189416440fb804e03ec7b7431d82320c741644f678bbe17ea74ac6d91d29121629084849927011c7b34c8780ba04b40a84bc9982e327c1168d1c978308e401880aa8d6b194c35a4bbf9782076c0ea81df177d2f065e081dd03a22f225e0cc871781303e6078cb1185a087c68d4c0f981e307410e8bfe981f08a41118ca48ddf28043778a5c97f72fec6498cf50452303a649c211042630925fdcc931952085c5fd4f8f82e617527c3cf8f1f0e304410a8bfc9f0f086c7c34f8f985e32cc1098cfc9f1b3e3410b822919353e3660a821118013e2e07e81090979342e685821119893e260e881d5193d309e00d800d0155304e6138c131a0a085c61b4c13843208bc6094c279aa233e410d8c26994333bc65082111a2934966928f89197a08946574f89843a08846a84d25994234941158d14914f3e24048808b114d3e0e31c8f829f13214404789409f0f))) (q (ReplayFast.packedGroup 6 0x181426884d909820cb40978b450ab22d3c51384390b9a3efa12bc1550c0a1364260832302860c9c32e8d9b190e10dc805811f168a154c2ac8abd144e0e142e68d310cda1e243c786fb0a4e1d1c12b816a8cc718b431a8dcb025e2af2231ce850b8e198c71b878708461d9c21b84628e030a0c02381c68cef132400f45b782720f24729443b8b52169c27b44038c6a39e21bec5cd144d0bbe74a8df91ac509be06f8d7284a31ba479741158a9a148c26e81390caa15a42e68fe71d82406476987870f1210ec3908df31b260c2c7db8f050cee045206fc185030e215c804818504a21c041378e0b04a20fec0b6832d05de3cbc6ce84d900ca3f2c29c85591d8a398c79b84631fa2168c0038033021e1ba42e885b71d923b2c1f580de85df06148048e0b1bc206148048251065a100c1378e0b07f615648188e05201618b46438fd30cca04d417787870e4224d432a83b3061e34a41be8ec3036e23ca137d009030a09441378701823e04bc49a86551de625b2137c1852012382c380825107f605b4196840320923f047978d9d09b201947e585390a763b147318f3708c63f442d180070066044c08786e90ba216dc76486d504de037a7e0cfd31f8234a4319896ca09318142ac8e0509b218b47e98d291f830dac4a24701875a0ecc49844039c16061414383ff08061c046f084d900ca39940898e6301363f426f0c9350caa25844ad896d0a4a3f02380ce0b0c0a15641a08e0509b216b431687711fa63af46b58c870cca043409a87870f1202bc3808def02ea14a46f04e038a9e18cc73c8e451c053b062928ec0a06f148c3198e78a0130c8c1284fe583ea090238fc1610e3d3f2626b86049f3f18cc70145c98b92000a539c57f003d0ede1db8a729e8b14d43974eeb899a2c2a761c903122e0fac6e64eab8a463baa6e6c38f1e890afe21282bf1b8d10b675a80a4807710b43bf8eb51ed200ea6e3c4c31d8535a62ad8e5e9ac7153c8044d318b9a1992694cda10cc9317e3248c5e9a0f153c701425184a2382c0c2818710ad317e1cf8d6497bb2d942e68a2a84a3061412889609753027c0894913899615ba327c4d90c09179e26b8f9e85cf1c6c17342518c9e061c0c288570bce0614128860512ea13440c285690aa618d44b4846d128a056472086751fc9199e27c8dcd1c09179e2f3864f830a24a2293c74b1bde193c81b85268c9f154c34a852f08fd179e12883fb206235cc1288187030a18142f38d290c6a154c2b4893510ae256c32a813909a2149433389690f121e4421c8def0ed214ac67b45e78c0a0f9c32e8ecb0c0e34a430284c10ab2215c4ad84d1064e14944b48fd308da10e43368757094911de2828eaa88eb12e428f425788fa113a128c5e7030a24a412b818512ea148c128864f126a19547a08fc1127d09460c3818507f60944198806908e9094612b81850c9225d431983fb073e0dec6b286e90cba18cc1bd8d651746153426e856902863a1c4a28159075a11dc72086751aa61cdc3cc873f07e21b2418a840708da358c67082511225095e2f38257030a2ea449481850c9e24d432a8e4b12b5193e32783271fa5193e319854d0c9e10944ad4ba992ba24b431c8e4b1fce195447b83271271095e12b85e7830a25b212bc6491ae606144948185030e095c23a80691b8d11d62a68857126a136432a85e684af3f240c2818707f6095c3748f2f10b9095e0c3818506f618cc12b83b702e60ffc48b865d07ce3b2c1fd8ba908ea0e925d4cd1f04e6318223ac47510ae136414e8d3088eb07d432e83e70d0a3e8c0a184c10ade14dc29e851f06c211040cc82c310ae019414e8d6d0225095e32e83e71d96181c193814306f618cc1fd8d5317520e9428f8e87086e10fc6b488f317ba09341468dc90c32101c62f8ce51a0e1cd423a82570ea612b44b44d699ad234a626c885697bb0c9c260856f0a7a23cc48b83e70d0a07d4694836117ba0c446724bdd83a6215c0328bdc9a5334a414e88569ae706144ba47618b9a35ca15fc7612091045608a82bea09b1094824504b968a3f9c513503f88da40fa824c5230a9a13b2748c65f1d21411e32e83e71d95411632a8f4a9fcb1e643cf873f0ede13fc7f24e378a4638da821c73d140140e66d49039086541062f784709d571dbc755503f898a129a81ec6551f81408e811868f15bd40ee551863514d510f621e84cd08c536fe20f8dbea07316a41214adb8c6a2b6a358cd711dbe1ac275eceb5201519b63b787450cda3af422740c389a2030a81bc4230c5a35c281ac4d10c0940ce08480ff050540c63748f70a05f19c433a8b248b9f167c2e7502d88da1f2a790c5531e4140ae3198692a053196c36a47618eb21d82813c5810b26191a767c0311fdd1cc62bc8ece8e0f1cc438350258afe164432350238d1e18e45c350218b86071a80fc51f1ff21984801c57920053f562c385910cc23f5256dc63315b52f2e2c3841f0b1a10845e5501d81623d3a75bc5231d6d11de2b481590cea11da80dc2370c011d7e01f80d48b63148c3af4039807216c280cc6530cf20f1c73644998af612621a4c2fb032300d40d8418f831e06441a4501780ea035280ac117059517fe2c0858f0bfd404e78c90119b5235c2807c6230c8e15e4330500d8382070c02585c2a017372c3b883409ad711743bf843298c735ac0b98c629fdb) (q (ReplayFast.packedGroup 6 0xa5c54643038022005c06c4175800e261a089cf2f02ea0e2c1978c8d0656174432782a9081a044a137c005002204cc7e5411380ca13646ce81131c7a026c6dd898a82eb0cbc64685d10c9e0194154826f209e026c4c5811f06063cbc1978c8d064a0cac20680bb0dae019470c84d90dca04447e880af086e2aa456e903d15aa148c7798ab7137a14b45738569077e05d2181c5d1065e3234827898b023e0aa4032826f0c9e026c4c2832b064a046479786d7081a104c4a180bb1c3213646ce864902223f4429d854b015e1464315830312662c045828b0715d60dbc2d8430386062cb45978f2516510c0e4f28b7b060627a24f2cf4f0caa279477989ea931701947e58151027a35b24a1c32b064a0cbc646840d082602ec36b80650232386426c8d9d0dca19240888fd1015e146c220898b166a285431a89431b5d28566c48b371e9e2c424c5c98b171a18ec6d7838506e2251a4c5cf090c72194c32a8b1d1e7a36bc1bb8af2930b0194195832502320cbc70c84d91b3a15d432481111fa214ec29e86d70dca103405785191cc63a4c315811f1456282c209898514423d5c50e4985931626147ab8f4f1429262e4c58a17060628da7abcfff1e111d967d4876482330b14308811902a139f6803824a9b5f2e8c5ec8d1f03be074c6ad8ce10b72071a5c5c6551cf9261e03e85aa930b3ffc4c389851e1225fa59acb0f17162b5c4f88f29166917463278065055209bc2c08589001600741978daf0656174409981508ba301942e88f56a09f019415484d90225412e38b81b10b4a1192824c935070a2aa2102c07d040940f63298655155d40663cb90098f3e1dbc7554a73832629cc0d84feb805616940d84fe580fa07f26a4ca0b0b9a2b125e4c12d1a91027604e811283230c040c84bc597922f1271fc4b71c7d17b62f682029cff1b947b842fd85fa3fba5e4ce7f1792087410f8c2e979339fc60f8229179139fe115822d0442305a5e2cbc51cfe2fe41178bc89cff089473f4bc5994e30041118cb2955b170c3a747af8bda07fa3b5c13f178a3eea382c3fb0dba04522dbc6550b6d12f60638fb90a7214f425e851b02f114b609c8325155905d606e86b70f561ebc3b587050a5a05d206ec5330a5603740ba4fc18d76388c2564fbb827e05fa78ec6850d993c160048005059216140e34ee3824a0e045f84edd8a06379a2f7c5ef04013b4e0978dca9d97004c00c80d48f1b05843c645db8a423c722ebc5d70bb53a7e2618e9e9d87148476e474389861d0a742c63b166916ae12385ab048139fe1138bfc9ce707d414e82469c77108420e84a089cb139c27282c895d30f0c574481589c63b8a3c6c2c3023910be21784f8822b382c08a466b8c72396c6c987890cc905be15080bd0219045e3c687a8822b06d45a4866b02de06d408b8e3b1c2a2aec08a8e4b16a1045608b81b51c763854335816f16a22d7457a8819102a2af41e68115065a289a71dc66b02de06d41938e7316a238ec5134e7386462af237bc5cd08721ac608f8e7e8cd706d408b855d1da505be0da8b491e0a39cc08b81b51d96385430284c109a219ac358816f0f0d1ac670a8abb16ba0554292844b15ea2d3c09c8e79079a10e4391862d1f7a2c7c6b88dcb0dee19fc01b811f1f761ac20b7cb5d15ea2d3c1e6846d02dd39ce0da8b49022e15840a18c871e0a112c3b8811f064e06d47658e850c0a1304268866b02aa39cc3c387890ea61be47df8a511d862d727b0c29d1ec11ac62b086b09d8714945138b4f0b9a406421c846d1b8e129c58f86070c1202bc546829d1d8539ce0da83271e0a14947e086531ce6289a7e0ce85036a2d72221c4430a3d3efe1c08f729f770d8c1c98f7314a13c1608b81b50ac23b4e6ce8b449d97384455e4ec98b721742743c29d14a138de09e812702a135ce0438d728f1b38a41a247278b5236ba335c953036b06147438e37022e38540318525089615a44bb855d1c16194c1dd83270ade24d4268813912d210e47de87270e6a1e1c187830b1cf219ac0da862d0b8e0cb44948e3305aa25b42038d71050e1e321dbc3b3076d1c9e32987270e4a1da43d58fba9d0f0614743477189f21dc47024e8791e606147434ec387c63faa743ce851c6e045c2ae856f098213442e6852512ee194c1dd8e6d0cd614bc3c3896902df149421c816e9cdb194c7364e859c2a045a729c035035538ee31c8fe69c6f045c2ae8d9d030a256a38fc1270e3d378614e81f504f900ee096803a9b030a747f241958332065418f4d73821a044c05784c1094d34c629186391b012ea63208dca8247048c00146638332065c1ab426f89aa2ea208bc26f16b6382c08b44638ede39e212bcc87003d045e1378b4904de045c331852308c6095c81e8af488c718cc2a98af500ca136429184dd0ad204e432a846284af09bc5a2411784de0c9c08b844b0cc618cc825411784ae09bc33181170dd23cbc5a241178a4618cc0a185530cba2d146ce84d900ca14dc29d853d06460544743811f1c76364c6f487890f3e19942e38469006e04cc08b89530f2e2c7c32e83e71d960c7c13b83608cc7095c1378b508a4f10e4261845084af09bc5a4860509b209bc12b85251689095e13790310c0a136426886630aa6254c12b8527168a15a45a78abd15ea10e41c28e79027219543c387890ece37bc29586928a4f) (ReplayFast.packedGroup 6 0x60c4cb463194ba2bb412b86550dae3dc452c860f120618c4377832b1606291457ec12515f92c0e2a886331efa2902576c32515d92bf62a88f7895db2bb431887778eee240a576caed15eb0c945284aed94be1b7c52e4a79875237fa3fec2b71c5d18c6197860f94ba1b5c52886df1c26297a2cec6090bb5137e36b857088b7124422d448b8066122a214c8bd0122215a15cc6550c620ae426f418b8b3a10a4307818a8bb71ff42ed49c5833e151c7584935818a39da263c43908da35cc24044ab8872131c255489f8c123a6a297c46d1fbd12b629784ac8fff18cc3298e8c87d30fa46ec47fd8eb61d4c6e347859c461e123bfc0c501763ad43bf810c896f360c1f686850a3a12dc0be445188461142382c6e70ae50afe2b0854884af095c57a83fb057e1c148188b0c8e0b0afc58b8257162a19c457a86db126a155c6838aa906f237b431d8503030a379c4e283a7075e3764576425795ea24d444f8d0715522bd415f8b170ffa1ffc58986dd1e7215747058a791b3a2c0c2b787050cf22bf44e28aed1c9604fc6fd862b15d62c3426480bf04ad29e66838aa915ea2c4c15f8f39162e1b741fd87fd0ffe15747058d9d160615bc3828afd098213444e285251c962c2c09f8dfb0c562c3423684390662321c2648eb301763f743038609074e02fc53c8e6d165e0a840b785c705022f040f64d0795ea0afc58b8567126a39347238aed02ae19e47348e0b09a22c0c585846d1a0e38445868b130f961ea475d4d079cd20afc58b8e4715da19e449a81571c9a130457a83fb1a0e1ba46d74d0795ea341c49a4e478e3e39343fe87ff1cd23a0c4e2813f15d637ec31580bf1c8e0542741caf5030a24d2734caf5113e24d2726caf507f60afc2ba856f0aba1ba2683c18513892bd65898d0715fa14947268af49a0f0afc58b8af51c322c5458986d90ce224d42ab8d070ace39ec581832b1552412431a8e0f1bb613fc2918799161a1cfc302846d1dd5393649a8e19162a0afc58b832b1c1e2aa2721ce4302d538c629286331db1372609f8f309a0f24d40aa8157138a383457642bf857e341c79d8af48c5704fc6fd862b1c69341e49a8d07113f062444f4d07926a0afc09f8d8315da055c70a8b150cea341c2ba84c11b5d341e7058b03057e12f4585846d0aca04fc49a8d8315da055c70a8b150cea155c36b8b131a0e2c343278c8715fa402c292812f155238247f48e409a0f19d426e86330a6a1e846834daf9c162c0c25e8b0b08da159409f85711ee23cbc29e8b0d15fa05e43e58439015e1d5425342bf926a271415f818515e90afe49a89c51c321b9458a8f710ae215d4586855b16060cac55481250c7636bc5768fe31626181c0c1889f1e5e134457e82bf161536be26e89350aae1b946e4889f1e5e134457e8b0b1b5e176a6e4c183126936ee30986d08bd317a42384daf88da36cc3ad46bd878a182433c86bc91e312cc30d45af8b4a3b220c8c5af032123ae47888f911d60f3c1e588d107ca23ba6c7c15f0d0a0fb41ae4d478dba194c35d46d58772182436e86531a8d167e0e18f272051146e2cf85fa83030fd406986d50a86151c25f851b030136262a786331c61340e34380de996f13942a44cab9e3609045284c8d8c723ada03bc07701492fbe7428b3e936f27cc5f749b3936610944db41eb83d6054263dc13f02f114a65508291118d11de33a863506f60adc32a84770a5233dc70487990a0a3a7223bc655068638b423b872c98f3297c52e80df132d31c64dc89d1056e2712636c8c710d6037c4644b738c762dca635c9f313752fbe5f789bc98cf01fc06c49f393e627ec31d89f093e718d431c89f29383154c7ef43b7876e319c4e083ab133d319e1d483b113412ff607480e317612fbe31989b68efb05043be4bed97ba2dd21dbc3ad076d2fae31d8a369653086c64848c5918a2ca44614be586722d7c5a9863b157d2eee22c804308912cd65dd80ef17c92cbe0de833094ff408c5c68add0c762e1253aca7f13460efc53a4b2d88b201aa594c6331e012c463298e32895f182452b417782ee12ba582cb051e3e3c4c6764b05993e32cc1078c94910718cc3cb8e811ac507960f288829603007c6da8ff28633403418c8dc895d704fc70f4a1d8bee2962489c55b1225285e1c385f7185d1a5e74186968e570f144f5872b1dcd285629d85708f9b0adc3e68de293d719d41ba8e4c93d319d41bb8157068527960af89e48a1739a42a3819e895b142c25640dd8ad210e405b80dd1d3d27961f48d8e896f12dc36a44b1829219741f9819f1d163eec6eb85410ade147c2588e608e0f19d415b83710e0d262e6b08cb9042a340a4c3c5590e1f1dfc80547098132028400f445788ae174a171c31905c336dc0e3804b0a3d0b7e051807702f10b760c3885b10b2037e36f80de85b7003c003806a85a70b4c16a816502ce301c0e68c1685a70b4c5f5816918d10b4e169816918e2073463642d397de07345f642d185a60b7417182df05a231ea16ac16502ce2ff2169c2d505a632dc16d8ca885a70b4c1708caa85ab319c63482d518d50b8e16e8c7905b2320a16ec2e305ba0b5c6a241bb9f0e3e34117821917ed0006384870f037600040f94985864a285a4a1ceed02d518ae080815b02f112f626884bc8ba3050405f81788b63006c00680a685e70bcc6be452d9112)))) (q (q (ReplayFast.packedGroup 6 0xe9c711c5471d250ece34283b3075a06144984e219b3a3ee455649219242353c0c2867b13ed353e2a3853b027e15c466dc6c302f50816130825918b6081467a4a4f8e521cd20f4ccdb1a2a07340ea81d3195e353c0f48bd4924319ec4ba403d86fe0dac4904021804205cc0b2803c86130c247ce8a4e84f309e47f24a078cea055c7a2834492fb281c1e6897c9c372d745ad86d916b136ae22e8ea29a3b1b746d5472792ae25ec36e8978805b00b43934a5b8c7618d452d4a3f948618cc51f4c018d0e12ba5fbc20b185d086e5fb821b181a086460b421b845e086c6764bf7983e33c410b8d1c843f2fdc10f8227041a326a5fbcbf71802082460a4bf7841e08845fb4e039b52064427b46178af215ec30b4d7799d635dc0eb8be2802b005400d80d49bff14847134dad971e36ae36d8b8c99cf169c12444b58a2612d42a44c218dbe3bca60dc92b112e060c4dd435195ba2af436f8ade869f0d441a74a759842306a418c63320990b8e28e82e288ef0edc53a41758dbe11da03ac07502e915de2a78ce684f709ec41840938aa6024a0c5c54d0aed0096012818a9a8f1b647534bcb9796019a25dc4bb00cd020e04190408bdf020c2f747eb8fd6019a385c2751b56160c385466d8a4a19b2697c3e31e6533de3298fbc99cf148c7da4ccf8dbe3882660c6df19ed328e2a78ee09917156475e4c879c4612aa025c1c9009636b25f0c13f190e02ea5b9c0271d992c5e6ba8cc703ba2f82478c03505f606aa1fcc3f707a60fe2418c6c911e110be2af842e8deb3ec426d46f38de61bd465181d519811bd60e881cd1a5d1bce6738ccf03b6322a297c197028a14bc7cc81fd002a033c0a3452f832e001c00d807d028d137e0d681ab0af6001c10140b98c6a2dca049c4c50a5d01be0308150807b038c037803d012602e437a86f287af040442d41818c26060206fc4df0229019e03380df07ae061440d47d787a20a8c20c449b8b1a15fc24d47c98a4613742b28439162d037e1eb87c91062019c41c80df0fad20c641888359c32206a418c067030a1f421ebc3d700cd209636c882480cf1f9409f806710621f9472b806780ce2022180c4f7060213e2418c3e51fa9209e2b08a568fbb18241dc86ba8eeb3abc28e8d82893b18cc36f865320121dd224dc49b1a8e107421084d70ab61272271c15f1e99019e033883887b311b4344406789c620c43ee86d71c323dc42b885750ab60f6426087d1107a20d441487e508da060c3448067104d1f7627188310aca1f440ab8e19107a3ebc33a8557106a37ac26e87970f320c946f9873f04ae11b46f188411e761b942b8855b07ae1f726a3c09f0bf90f861f08e9287b314f470d83d91a8d20be36c882e9bd720d4319883c80cf019c3db4d73a0123e7a271c4e300ce35cc3e84de78312230a6b9cd73103536ce15383a089c7206c6d984e3083e209c41c85251c2a1a647d7883d04ae20d436f8e029b67206c41888270fa236cc0c287e49b67210441c8ebb0f5a1d6432983af0cf210e409f8fd51b6620a423684c31d3e129c3f880af1ced36ce3e88e0b1ae706243db4d47827e3f5263dc0c518f53166319901894b30d0478c8d708f371a4c6f7879a83773eac0dd46898aa6137421285211b661d243ad847f0d1213b252bc67f102b057c40a4a5586820bfc6b841e983d23faa525c53f0a3d0e362b084f684c70e341c5860084a7094c1318c5884db09b46d5456d8aba15b2263c4910149120e2b2846d0e7e120a1e9c3dd07c22a941ee83d31c322a8a1e9c3dd07a6131c1d38aa10a22245a263c4c707ba2a721e9c3d307ba2a0a48acbcf121f03ac5de48d380ea3d7c7ac474b921e244421289148e831b6477f45118db23a543198ea88627159418944c7881a3dc2189c4c3087213742a6842506261d9c288874b0e821d6426347ff8db21ffa42fc5251c1d12be52f885f11a635cc48184bd095e297470c8a511c2a382c5308567076a292c52b8a5502ae3aec33c846d1bd61ea43e58a411c222962257c1b5097a3a3c70a8a3b1c3229441d88e0b14ba29842578d4714ae29546e4c7ad0eb2371a6d7c4391f8135ce52f89031c3235ca469cdaf04ad217e52f885f132e29743078e190229217e52f8e1914a2217c0c3818911a531e60928c789b5f297c70c83270eed35ce72e8a5098f315443298c8c962b0fd4529c0c51f7524161da8dea84a336742ae8250836b294c63c8b1514a206d40c48902836b2c54528860f1ae6061442481b5120935ce58a89971ae615746ce88809ae7220472b8250962b38344cb8d07162931e6529860f18f238646838a4b1102297c48181570cea0ddc0c189971e760c94530825707821f341958a4089071d242414d079cf6136479784171cc931e65298c7914a239744814c79920629446ce855d0c9e183c63c8a4b14b2297c52e8e6f023e220a5e0c55b1ca1149e29186332089131e2938051098d217e42f8848965f0fcc7fd4b178ece1d6c8264b159102060c4814b1389a215d2586ce7f14a12c2e7b48f16955b36b455645778a42109426184390aed217e0c2885e960704e458142f38c4a0bca218c03708612c0e15b815906e238b2183ce2b060d2bf609f8dc917923f540654aed8e5a1c941834a458caa2bf2307c6d71c26183a318c1831185183e52e860f12061b5c3188f2f14be220436c8a611e76) (q (ReplayFast.packedGroup 6 0x51a16fc02716e60b7a10fc21f0cdd23860fe8fe5010205e208bc67903e20f1408b8ee691b70f041e689ae916f15843ca8b0b0719078601581e1035522d658584f68cdf19bc45a822d165122d65fc8215181912362468a650782298a246c3c507962a9a08dc00902361232003c0071efd1fc601581aa84b719d412d472f9ee204ca396c67117a63eda1aec3571e860d72361c57d03610ede1db8a328d8321cc35fc8ed030625fa355c0251ba5173e7b18e3d0c320b246be84cd002200240358ec48a8f102c20b85470ae73a4c29e85708a8f151c15289888a8f0aa41528879030623ca24fc98f12fa280a1f0c6e90ae50ede36c8a3084b7049412d43678a7a14ec18a849e85570c9c19782ab0dae0cb47b88a83122e095c5508a6b0e3a2a72155caa1064e0aac19683f91c2a0e9c7058aa306ce154c54189172076095c53581570e0d0d9e5408a77151605d453442ab85560d9c7098e190dae2a8408a89a486cf0cb41558327065e0d9c48b818515190d9e1db89a11346267c4d489a702ea2672155c2ab064e018c3f8813f1d263eec1978151065a14f42a085471b3a15c42b780ff1ed602ec01a83670dd20e7c64981ed0b72173c5e2824b14750d9e749853d0ae21b5c19683271c1638541b38a81153229dc4888e6b14d10d9e70a87f105563a4c29e8d9d00c63dac5f085710dae0cb41938aa106ce194c54e8a931c9629aa1b3ca8914fa2474538871d153d0aae1558e931f7614f41f042ab854e28ec15583271c160edc54183670aba2a8406f89a486cf0aac15386010d560d9c6a88a970bee2a8a1b3c36706ea2a42355c2ab1b651a0e09f81508d030f4c749429385262812337c21f194e33c41098c1e8ccb3da40d545ef8a9e19c436d86530c6639c4755447788ee0de41b2894688ef24ac1b48ab483ff08042f781ff02c615221dbc3b708ee19941de83c91399199657489c28c8f403482145e380f6374228ac5151c7d169e14684068a7f35c43c18dca80fb01f406c449f86220d8223dc4b309b507ce2ec825903e510062bc8f9287c3040c2b743c38ac6127a1d6c55d1f8909d613a810c860f1aac18389ac86b30ef470b42e7856e0b9a183c3bf0786298a173c3bd036e0c1a012c53b0f3a0092163cd410f2d096e1bb8157056e0efc1a182e70e5902161928256809b053c0e78bd6804b19ec342839f058e02141ac837702ae155c01286810a8e19bc29f853b07c21004333811f202a3dc436b86c10d7e1b0c749825b075a18d472089cf0f32021c23d8729068a0d1c15b88b3030603c402689c288f707bc23d833d1aa6191c7eb85a7195e09247d58a5088f735143238fd717f6339c52843ad93ba060c45a425b9ee21b5c2b78667202a047c1bb81571c16367426885a10bc60eb45cf8d3f173a350c654847b068e07bc12d84770cca40cc612466583de021c1098e87195511ee2ab872f0e521bf429a879902d61a5423d8b48875b0eb415b81151385178e7eb90108b43050c556831e88030f8433d8685073e0b1c042835906ee00945f28649174a2e841bb81570aae151c337853b0ae21b5c3618f5b1d261e643d0873f0ec610045a989dd024a13cc0c189cf08f222d47058b4a8803396c4ec818301be230a1f0c2c7004a151c29d8abf0ae21b0c74989b10306037c44943ad957e0adc57b43598d0a00941d68b1e858f0eb401289528003178c00042059ade104c6a940858a7615c4042867b004a1b944ab40858a8e16841f085a1027e151c66d8205004a19ec3428b2306de0e7c2d084010d021a0c3378b2f058e2be415b8d430cca0e9c1fa8359010a2a42332ce230b4319ec01285a1075a14ec5af80df0b5b060c45b45a18cf614ec3ce89de889b168c2d084f6880314ec3608570875b1b9450a4105801201aa012c025020a081633d8ade820b009408280250a8e14ec2b8892b0d86340c74988d6820b151c29d81850ae21b0c74989b88097170c02540259a9e0092042c20515d90096042892106f619ec34283fb073e19bc1d6855708021b7c31a8cc10f421e7c3d187630ede1cec72d8665080e0a1c340867b0a7615c43618d530c92191c7eb81050b5a10ec6578d25029e35340ed8025089a2f52200c3ad076706144fa43ad9242238c681897284db38d40a841058d0219ec29d8666810b24843428085020a340c0c28946820b0ecc0428547033e1a144e840858a8e0ecc0cf892106f619ec34283fb073e1a0429d83ad010a0ad480a86670c9227cc64183ff0802347c193831119c209b40828e6684db238447288d119461e7c38d876f05ca07443324105831204940b288c3020a30ca042c3ad0a8e0ecc0cf81430cba0e9c490837b07f614fc29d831f07fe1004026863511ca0624710886c809b0e9c0a1865d064e0c7c33d8685073e14fc0268d451a3e0cf46808265063101361d381430cba0c9c18f8547033e065433d8685073e1a042a1853f0a76192481287310c8e3f5c2d685a10b4e13a43338bc902521a6418c811f029e013400f88db04ca09b4042808711c6273e2ab81571c861e5a46dcd111a362f3c64f8d17067a11340ee8ced004a01e45e243b3874e24841bd867b0d0a0fec1cf8681058e0ecc53c82568767236c1d986810cf614ec33383a70d0a151c0a5817b13a1236e1d989210d0a389c46d89cf0d0a19bc29d85710dae274c2918dec9c4f) (ReplayFast.packedGroup 6 0x351a284c5b704a32d4450e8a9d13de14246f38b8516a22e2436e8653153a382c25e8b7116fa2bec3ee87ad0eb2371c1288b688a1304fc5c28b511b06385459987610fae2e1c0ab85571bce04fc6c18b331c2a2e1c33a83ab1c1612f45b88b7d0aca11b453b82570caa05d456a832d145e06dc14684070e6a1c8439f8509061d29de1f98dfd033e27147dd8d9d0a8212e434c49ef96a206144f74a1d970a16dc5a88a7713de0fa45998a1d17121b7475d87ab0ede379c09f8935018a018c12b8179145e14f47608d9d16d128762db8b5114ee28744f74a778b6e06145a844ab816a12aa50ecb151bcd27c6461893513e11f5e1b487d680c7018c150813f018a1a0c0bc810d065a056c7ba404f817e013a3ebc37f166d1e9e2598e608ec32d445c286df170d16de2db896c8b9f06dc67245b79c32173c1958761118616dc7068a768ec315145c38b8517122b5442f8b688c633db412145cf864a0cac37285b70f3a0cbc34283d50d9e3f8c32c865b0aea1d8431885cf083209ac7b146318c622dc4461808d0c9216dc706838b04c602a43d347618aea16dc2a284d10ec21f5c30c8f628ec30cbc2e985b70c622dc41c58263170e28745b48b850c9229fc3b08a2e8f4f2c140c18c3f136e27c22dbce19166616dc5c38f3b15260c9412b8f3b152e2e222dbce190b6e27bc5998b870d662e1454f86531dde0cac53f46219bca1e9a2dbcad70c422e244f78a9d0ad215143ce86e5065e2da45c285370aea0c9451785d30a4a403426882570b9a06dc2db8b7d027219545cc8f2a8c4338645c3862116652b5e53b88c28ffb0f7c6dd46218cea0ddc4f78b890dca1884323825706563f6a310c5710a760f7c6e986cf13e22c3c328832b02720efc3fe8ad68a8b044c68345438a8615143104afb97122bec5be4b29899a15d2585c6131fc52c1650e8b8681bb0f3c06e4afb8c122a7257cc02b04812bde1e28e9e86430c841ed4aed8a8615141ad43db804a0f6a318c63115d31b5c7d84a9f95262e1a35ec6bd0c1202d464343c388d60f0a549cb850db22e22318ca930c6238344f746319c1618c44b64a9396662a4c4b68b89064a095c54bce6b06562b52549c55b0f391aae1e98fba8c8f0c8435541fd8c8e07f478d4a4f87520d9415b8407149e0d0a53cc145019605fa53bc18313dd29862c7801e94530f7420c429385120a4a3abc4bf00cd025e04b8df4878f0f1c0ac86790ead227e1fd86e88a2b1a1428a475786e21f3228ac15f07da3abc28a8d8a899f019426747318a7a397a382c55d0e09138e18d84e28a6b14d451944a7894e1ad4658822f17fd1ad6115822d185914d62fb8bec894f30ec66182291ab1114e1258241087640121a7c083069d0c6e6d4830085c72ab42e18660838f0cbc7b88e7f0976193c6b38fc906562a0453c81c7064a2b847b886d714162b7c56e89b9158a095c2e686710a4a0f3473641c7894e39fc2ac81c7171e3f243278d67059e11345348f71082e104c5bc855316de149416786d709c20cbc192862309c628d479c873d05c638248068a611ec22cf20e3c64f1ace3f242ac82cf094e2a045348e7f0976181426884c11ee21b5c33881c716fe2dac5ba843914f227d43ab8aa1065e138c5188413064a0b8c12b8a5d0cae0f345818f611671071e19784a70c9e3f240e38b650a4a383c4b041c78c9e181426884a7038e2d9c2928e0f12d1071e25385530c9e3dc47e48e7f0976359c1678a8108da071c4ad86350ce2159c36b83851c1e376c27f87a10a6a29e40aa89e285c70e0c2fb819d082632ca0e3c89f094e154c3278f710c0a3f242ac84d11cfe359c16784e30ca618d4338844d09821b5c2708525087239d42e686b50f1e1e6c30487470706114c2278051084635c439881c705460aa451d41c78e7a0b8c556831b038d227e32784a71452149470788f2889b15646c2844d0a7d1d5e1e780b7113d129e6b384a717191996041854889c73da47018fef1c09129e2ac864f1ace3f2473f8f710dae181426084d114ee2cec1678b9116da2ddc5c08653087211b427189f71526181c3048aa305460f443ab84a7015e0a0c0fa84af065e174c51986650b9a06740b98cba8eaf359c73f8b911ee21b5c3278b6d0ca61d5a549c6531b8e1d5e3ab876f1cea2a2e1978a3289c73f246b38b770c0a13445c0846d0c9e2db421c8e7f17223dc436b83e51d1e138c12b8aa3015e18241e58fc094ef359c19989751ace39fc7b886d714ee2cea540c581204e14fa53cc40d17c129de5c88e6b010929a67b2843b0a7d12d602485130a9212d46334923832e06641e88356807b00f44914a5b85920b4251fca5b147d298e0cc819305a100f601e892d06d22ada491cab115820ddc4914a0397b632e40ee8d5c93e734f466481d917c526861978a308c47053c38741c78c4619820d7c329035d00160e38005001e02aa1afc67f06bd2676582899d1342082c1128c9a9343329c10c8c90933b2c1478f822b15f5263e03c877b0bda1aba356c54d1bfd19f62b0867d0c7a1ab200cc0191f2d25f62b2902c8437086c0ea81d3176d086e5d781df1811083e5d88c0503ae3072106c21b041e25f41068bf692fb083c67e82231829083e1128227041e304215fc4e1057d251e005801d026524860928e5b1b223efa488c011000a04ca3b2c1250aa21d9472d466f8196))) (q (ReplayFast.packedGroup 6 0x31b209bc55902ba0fec09b817d02ca037c4fb416583121cda09bc257096e05f4011408998fe0594616402382ba195481a864f0312155c1bf84771a063dc436b8605098215644f389ed13c6159421c852500460cb4728812f0baa18b44c381511cf21e6c09a87910a561da2011c15d1a06278c29287df0fc619541bf855707f60d3c4dc87890f1e1e4431a86f90e3237bc3a38f4b0d2617d42f985330a5619cc3b48135026e04ec6bf811f05d205ac011847d0112172422744b782ba06240be84b59a0621aa23bcd031c1621aa0becf7107f605f21d9c2f91ca1004e09783411ee218142ac84e1027e1a0c5e4845d065a01ac009877d007e1b1c0a3434f9372278c2928402862f01ec2164285915e0a4454441a59b9a0e3c0fa82c1034a0a0a140c281069e0a1217dc79514b1057617d850908ee057430281850ab227d409f8e51025e05443218d6b068105f672b86e882bb3dc436b815d08ee12dc0be8e150766111470a86050ab2138433f8a5702be15246ec83e9027e2bac5e4807f02ee11c42c1858b0cc2147c25a8bbb0992031a0becadd08ee0fec7b886e9149e0c5c1cf83b302ba12dc59c8559027e2f247d7817d056e193c56b8b151bf62a040948611003e02ec19880bf0d921b1c1558c5b1a862ab41308cd8862f0fec7b886e908ee06142ac84e1062e27d225bc15d04ad11de0c48fc9118d05f60ae8189030a21b409f87b911421eec7b886d707f623343748e57152e22ac294817c888b2e3c59c8e6b15b910be3048dc90fb90c5e0af84b682bb0bec0ae8317031206144f84319826210ba18bc55902ba0ecc0a483ef126a062473b814517921ee43dd80ca85fb2f2453c419f82521e320aec2fb0a1215642b8856f030a0bf41fd89f502921ba432e819f138a0fcc6cd815d02fe1e9c1f981491b3a271425c817e85fb0bec28484e10aba0fec0a18e11062e0d046e5856f0ae205445e4845d0d460c9c18c82fd0c4628c4705849105620b4a1ecc3271b3a1c3c7334317876638442ae8e131d121b5c2b78189062e135c4634317971e15bc1f28129025a2ce41f28a85031211dc1ec81570cf20c5c20387351be61adc2838b7f16ea155455543178286134476d87bb0f72007c06884451f760c5c6cd43d9864e0f625b4c14316670fbc53c44ab8c1212aa221c65f088529862368a6084db04fc6fd826c95f7107c210875695af04fc6bf4a4f86f20dfc571477f9cd62cea0bec1570cea293a062c0c507ea0a840be853d0efd2ab62ac84e11b3a40d45564aa1864e2622380c1f50e0129862618ea4934f04b421748378c5a14fa3cbc129025a032a2f0c4e108761782063c13f1bf6057c33f80c70ba2152453084708b3b2a9c53281b7141113c655c879715cd13a6247824a85f713a436b82fb1c2636b2274c189118e06144fa8e0b15f613c42748a85097a2ce45508b750db62dfa274c837059e062427483fb07662b5c46344f18312231c41b8afb1666269c2788125030a27d425e8e0b171a15746ce8b7515422dfc2ce8b6a96670fa41d94837906e2b7236dc1570cf21b6a41bc189106e231c57d8b69150a2ccc2ae856f030a0bec4fa83fb065a28c41ec8323065a0fdc3b58145017e04040818dc514fa064c72a4b698312231c0c289f5166615742b784d11c1631ec49a815316ea2dfc57d85670aa213742368b391d32095a599c18513ea2da417d83fb0dd215c429e8b331d252da60c289f503120bec1fd86e90ae214f463d88c6906f06144fa871f0312057c41b461f8c3e06dc0488609181520de46388370ba229f24d3c3a71bb2269a59bcdf31bb92a161dc83af15092cce19183f6965f1c7c575815f017e3e6c53e4b0f817e29f2582c38f034929f609f8dfb097a019c53e4afb85f62e3a56bc93500c60cc217bc2f70d052aae2b28ec694fb38d400f812b0d05269e1dc83bb134d069606080bd1ada06946c046b98d722bcc1d58a7c8d730ec41d48a88895b0ee430487dd095a1ae253dc4b50a3d031e0638aea936b39ac12b49b3936626d239bc18510dd11be265846e8db71ae4337c97d0f5113c636d837f0aa218ec76e8ee8880b3c0c27842fb8312231c0c282fb14ee27d217dc18513ea0fec17d8a7b08ee385456e839f09d2192409f8d7f0c2219bc36b8b39080a15d42b8853d02f2040c6888d1f056e2aaa337ca7b162a19bc17d8e1515ba15442748b3902ae095c53f870717190bee19182fa87b32a841468a3085f7385453d82fb0312231a17dc7370dae382c58985710aea3cbc03385370a7a13040fe89f516722e345ba8b7f07b22daa0fec13f162a17440bc8dfb01fe040c08086831c6e04ac17b82fb065a007c2e98fed03f929ee72b83b28e6f061439b837f14f6395c4fd473784ae0624463818515ae382c1968a3113ea2e345508b751cae12f41d8828d16722dfc20381570cea25f439b4ad783120ecc58a88c694f70da41bf8b3e8e031c0413f466f8cde2bbc1d88a848cdf0eac1d48a7a87db0fd40c0814500ce19ba0c0c3f50302034c28e817e86c30fb40af836092ff25fc0c18872953f009c16d80a48e9f004409e874e953b090c76782468c1b184c033860c95270ea4549460b8c16036a54bc3f514f12a4e1d88a82807b0fec1bc803c945f15040bc4a1d8a7a05e24f7c37906fe26f23ebc3f50ae5034676d80d1003d1d8630484c51dae) (q (ReplayFast.packedGroup 6 0x19540b78eb703460a1408f89d7101e20440a2826c84ef22944e58aaf10061dac0a28b0e83db057436f80590c660624291805107f6093c37481ed1cf21e246c985710ab62de441888cb1e5e2dba127c05107ca091619189be83db22944e58aaf10062bac0dec71f161d05be6d08e7880e319540d14051830a01440ae80130dba194c01d850880a301442ae818902ba004c7098e150ade1b5c284816f09b200ec31c8e0b16de3ce45bc8fe7064e28d2028c01302ba01c402885090aa2396c6f4879f13ee06f44e8405182ba062403880590a46154472d8d931bd21e243cf805103da29dc12b86550e3a333c59d41ed919206f445441bf943a15c2028c15d0a461544092801300a20de479182b51f06066c1fd82cf073e19243748b910dbe32b20dec6df1c8101c60ae8013031201441bc80710a12148c2a881251cb63c8c6c982b50f1227e443589f70dbe3bcc201866b0ca2095c2e38143064e411c1f385d5063e3674267827706cd01c60ae8e5707ca01640928b911e72308202cc0130a1101461678a7e807715440928c8c80270614009803b0312057402c86dd00a238442ac8ab306d2055c33c8ebb075e1ea43d587ad0f621be471487590e760d140de89b9112a2b2c09f8d9d206a18145e48ac515a213048058dc70872298408f80710cda101c7b985cd049d06f6705889480b300ec0098e110ab215c402bc6e115c100ee0c280570ab2367401d818902ba06f436e837900a20fec454886b0f6a1edc0ab804b1d760ebc09f82570f620c9c39d8879080e0a34599852c80af06240ae81bd0ca61b741bc81ed00ae055c02586791d760ebc12b87a90f561ec437c8e290ede1cec1a2840703de01644f18e75154101662ac81431792402c09482870026384c302815d037a194c36e824509b622ec3da87b71db6149473a801f0e6621e402c862d037e0132122d00b023e0a1c0ae81bd0ca61b741bc80131c221a1c2ac8935064e138c14984af050215540b58087048a1a942d5428196ca39d451540578c0a07b40c4815d037a194c36e86b300a215644e8880911522cac5938807027e40d46fd85550a4a2f843158bc916621a0c264842f023e007c54185d1126a054c02b41ed831205740de86dd06f2014470588bb115214940ab804b0cf20ebc12b8e6d0b9a0c9c43c41bd830a004c2ac8189037a36740b741bd802615640de81350ae106f60f6818902ba0de402880130ab215c409f86d70dc218145e4816f108220fc5bc8b3d16de1304315900b206a2f846fd855502ae1494264811f17060e9c00f843900ae24d41938aa5146a17342d3866d0e71015e1bc8051002638440ae83fb04ae0cc41fb82a100ae06f4043804d02d618b423186fa83db062400985591c1605be46586e10ae104d637089f880a31134009867f1c221a1c2ac84e102ba0fec0c281890c0a384c70a89b910d6130426886d713f20de46ce8e0b13da194c4f189e7087207b44d280510d421a8c09a832707b2138c2e985d51ec2356465884af0bc61ad209ac13504ad0146009844d030a18142608e130dae38544fc818910d613444f68e0b13ce057432985591b3a278c21c81ed134a155429287e50fc219fc34384e109ee381429f8423006e04a42d4861d072612bc2f1809109021d0c3a680510cda05bc2ea4135876a149421c84e10c5a18f473c87870f261d4c67b873b14c2371c09a8407015e181c17182870501113e159821e889b156427080130cfe057c2a48aeb00fe37643028177104e04fc1f28e57179201242388e7b0bce11ac05783a70ae21b5c1f4815d1e72062446588bb111222fc224c6091b5d012627085830b1e162c330851f00922eec33b41ed8fba18243c2404d8ab213dc29f8da90b4607b2009c15d07f6004c7b886d7009a1ba4224811514ee27da224cf7107f61ba42ac801302862f247d7804d03121ef439b813782860d341f98a78809b0574681837f1ee2004c09b81890ab20fec1918143073e1124374865d18da3674705832707b22ab422685d51c06337c658804d131111262ac801302862f247d78f7107f61ba41a683f30cba065454b43618066131a0d1c54f034505961df8164809719e4025434f936e31aa1a6ca7709610ba624e815c807b153c01e42ab8a461ffa153c68506c109862db895084ab00cc22d41cf84e6040c71c41a38dbe35ca0bac54f0a4d059633a8b0280970f043e6403d8dbe3e7a011c4c31c61004e7b886d702ba0fec009803d022a27dc12b8013004600f60b28013826e3dc42ac84e107f63ebc09f8bc900263f243278dfb0ee21ba409781290c222c5401e839f150229a42268e35003e2f8419880bf074e1b1c36482ab0096147c21b81751676068c56f82b704ad068e66c8c5b04c2350a0bac257023e37ec30284d10c9e3f247b886d7098205740e78175034623846e89013037629020d1c64f1f923dc436b82a7021a07b404381a3106e273a0e7cb2b164e2cc4559852508da100c3c387930ea61cec75284a504aa101a009c18911923ebc1fd8f710dd2004c09b818904ae057445483a902ea22520bec3a902e904de0be81370646050c1f28f710dae18142ac84e102ba0fec7e4864f09a20c9c08a83d91c0611342ea86e913de1a1432e904707ce1a6455685a10b7a11245dd800f0bd215241a68cb117ae337c0e7898882fb04dc1f281658312) (ReplayFast.packedGroup 6 0x40c45f241ed864a004c0f689cd1346277c4f083c504ee27720f6c01303da0a4c5918b5f152219e41e28fb70f52364c72d903116a90a4e0f6829300262a3c59083c5053a40c45a9429d9dd2328c2818b370f310a4e13b83a7049f37f472f41ed80262c945b0818580262d8c02887a10ec6396c8188b56823f0c9400983e513b5021e0c2824f010e047c0f689c7010e047c0f689bb1cd6274a0f6cef703da27244de8e6b04ee275208fc9ff139626ac4df89d70aae3c3c0ab87070c6a27f2043c257088a0a0412b8293091a2b7c2ab8671037a3afc31686330f5216dc37c8e291bde3dc46e58d710d2a047c2f88ab302ae0d140b581ef010e0a7420a82a50e2e092214ec413048d0a4e7358b3b050b39ac31a81bd07962a0a140c257028b2b84222813f0caa00ec7ea85b71722034609f8559179219542ab863505022cf40ab867500a2382438387990a0213fc1d383bd0e7e3eec0a28a990fea11b40688a9a850318d42ab86551cf62cf40ab8e090e0e14941de8a9484ef18d40de424f8026093c4e189cd13c239ac4d8424f87ee1cc4749424580262af400989b5163d06160c28e0d13ea27e4122825707962692122c9f703db06f431a89b8830b004c0f6818513b907b60f681fd80262d620f6cdd9074e40c40098abb067206240de8b5500762b020dec5570e5906260098abb158600ec5ab41858026270c4d189df13c226c42ab863507962f4c75f415d8c92347a031cedf0495015e09f84e10abe29ea028c5571c81004e0c28012803315442aa8b708027015c031815d0dba00642ae8051002614244dc85230312367470589e313ce15bc21284c109a227b421c832304ae0cb44f189890baa367c760418980ae018c0c4886a826b047c341406383da382c00c84bd0aba367409a80130a1205740318b2716ce2d940ab86790cde3aea031c1ed1c161acc00c84bb097a15746ce8135002614242a8815d0a4613742b784c10dba01440de8a5300c631ec1d3815302b607f433c8ebb1cda1ea45ee85cd12fa28b20fec80716622cac50f86f704d906f60ae86530dba159c0de832d03fa055c33c8ebb075e39b43d48bdd0b9a1db42368a2c83fb2cc4595842f150507b609a8013003214240ae85230dba15740288189115222540ab86791d760ebc73687a903da22ec7e28e7b117e25f445e41ed8b9a0cb443c4135803215740ae86530dba01441f481351b3a12f47058175037b2b145688a6b085e2b2a09ac1891bb200642ae856f1c262bac13d83e907ca01440ae83fb04ae2254444832d056221e46e28135051a06dc45d8cd31f8a182445f41358896222412b83fb056221e46e285d3051a06dc2e68cd080b30a4450240578032157402c8571026a057470580191c2a2de4009850900a2015a0bac67f07222cba0b7cea308621a0a02bce15097615742b784d1098215c46ce8057107e2dbc5c1832d0c5610e451a86830b9a1ac202cc0191c2a06244654019830a05bc4fb818900b205bc00c83fb0d660a4c46440bf8a4618cc202401980b21acc02883fb02de06f400c89a90fe629bc191876b017e29f40ba8144803306f40b780590d660fec374857113ee14f429d80590772382c0ae86dd00a2004c09f84bd1d2617440bc801907ca0c8c56c8ab715a61b6c5674019815e12f470580590d660144009815d07f60fdc0f6832d165e1c7c6e2838f14fa297c2c4858f105a20cc40087ed0032187a0f6c3b91c16194c36e8ad915a62b3c29186090daa11b421785c71f822b1c21b80651e6d06f60b78189119105d638f83f682df016400982e90a1101660c2805907f605bc0de89f7162a0a4a0b7c05900a206f45c8816f14ee05d20b7c059037a2e444fb816f00b201441fd81ed03fa3674737853d0ba22b7c41d812714f907f60b7805902ba014459d836904ae2a8c56f8b6d15260cb4519828d1b423b020f6c4bd00ce1b5c1a885710aea3cbc29b853d03f906f60c48059119105be0c2805902de0fa44fb41a5853a06920b7c05100b205bc1f28175864626f20b7c059031201441fd816f1cae27da0b7c8cf13fe210c57381bd0ed501660c2837f02ba0164319818900a2004c0b781ed02ea0a041f883fb1cae3eec19189c50c920e7c1398d1f07fe354a0bac37f02ba1b7c319855100a209147058b1504ae19540ba85771d6e068c08f89d107d6108c2f889b913ce3f0c14e838f05e20ff2122c15d10d6395c14241ed82de057402c818900a207b4127824483db0fec0f682770526272c03889d685271cc463d427783da3a3c4fc41ed90e23c341f481a3115d05be0ae86df00b218cc0c485510a46014400981ed04ee05bc1a681430526382c150803d11061e8408f876306460544276806513650a8619189ae852701640c481ed04ee05bc1a680510646218a0b7c15d052605bc12b8655034627420b7c37f02ba154412b86df0c66148c1fd86551d6e068c08f8ad7065a2a4c0b78a83051a287a149c15d050b095c32a81a3115109de0f6805900a209dc72b8281864626e213bc37f02ba014472b825704ee26e41968989051a269213bc6df0c66148c0b783b1134907b60c4805900a207b413b8245850209140ae8e0b16f2016402882850f421d8c6b18831023e0c8c7378ac8850b057436f8633064613c2140c323113509de1bf815d0dbe18cc2a8852300a20fec35c83f704ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc4908b8c817f16dc09280190306231c05f88c8840b060c0e388c7119209dc1e68084819f382c1508e7b1c16060c463885f1175032e70c80cb019e081410389b91c1a0e8c56f8649040e180453f8ef91595081610f80cb0b6e04942a880bf13ea3834192844504ad033e06582051cf616dc2a88a7f15ba2b7c4dc86530a4606f43388e0d064a1e6c2468d49053e033a102c5b71cf6087c0f4c1250aa23ba405f852116d5032e1038559038e3dc417d80cb0152180410281e913710816103813f1c1a2f241d18bc50376103c29741e9840e032c3008faf043e081c0e380a91ee207a44f380910bee104c61741e98ab204fc5e481e88197269c1028faf15ba2b7c4dc87f90ca6383455981570e561a043558a6b02b6032a102c9a71cf63ebc102821f93ee383419282b4840b07a44f1885f13e907a609f8e0d064a095c7358445050a201c102411f9d0220c203fc29d00fd034600981831165031e5ad85f7169101fe000807f005102ae00980c680ff02ac284801300fd031e0458091116102ae103801309c2156417d903101a2382c25d90350c9e276c09f811f1bf62f24163861b01561dc409480c7073a238465a8c31042633fa068c01301a2276c10380a920620bec7b88559023e0abc0a28189978a3c6c21d8da6828b081c1ce86a51bb20d2c10f40d1a062004c06889da823f0fa40f440d189c2004c5ac865301a207a40a240d1922639ec6ec8ed107d22bac1d3846b015e047a014c0010052034417441858bee1212068cae11c3203442db8155024a0b8c0c1818512423dcc5c986ff0f463fc20c2c8cb1c162de2068c1c70306232a014cae101a20bc40c280d113f238647b883250312105c01441899c320a020c2c0d11c1a27e2068c01313c203440098b6103120614592418987ca004c5b080d1206206220b5c49105490006000816b1c320a72152c4e1062d0a76009824f83062d6408a88b282d700040b5824f00020a7419282a515be16dc63c8b8c861b19c432985230c661e6c1978d48854b16dc0c182a5060b1d7456e42a58aa20494774863b017e148415287991be637c4450854515fd0a76000829d038e0a860c188c8853b071c000829d0306220214ec325038e060c150829d113a225413b88a1078e22aa150c2a1079a231c13b8894854322844478887079e09da127cae1000205ac150824f05e30c942db8b8f1e7200ea150c18300010a761c585590c0a13841e8829b03ea0cbc1ab82a1053905ae0b58013157e04540c1889282d7004c17486e9060a19c42ab81550ad2004c7b88be50c9214241528bab024a3ba43cc87a10e7e02fc29086fd0ec62d1c0b584f31b0e0bc2184cf710a110c165af81150b590bc623c8b4a85d3004c5b0811511710b9658f8b4516922d3c546867915ed0b1e5a7860915190b163048ad08573228c73588ac856b1dfc12b42938ce219d45a0424f838e232a024c4511ae100060248000840b0f7453c40578c12131405a8fcc8093012402b8204848b004c4ed40579c321a1c257801313ca07a42848b591c32015c04341e99c32021c0098817103607a412240499c32004c02489da840b004c70c89da8093386402480d1040a14240098b59151a2c7c55e86531dce37e472d4205809203440a2c55d0ade130470c801316b22a341228b1f0ca63b9c3d587ad0ede1d640a28b45075a193c73d8b4f11663fdc5a441458ca639d41938a268093386400980d10092142403fcb5900af194c009803b157901266ec855d0ade2bac05783a707ca057c33f8815027e38642708bc9057e05dc235807f009211c42f384d300ae194408fca8d168a11245a740d19c32021e0098b5c8003021c0688997002629441f4832507ba000420b857281a3021c51d8a5f023e03444cc899113360c2413b40d1802629440da8a5f064a03442db8521028a3ba4521848d0a2228f20a2c01314a20c940a28a4881a329040098a51064a04fc7ea8a5f01a226d45268285148d034652480d10889047e0098a511c1a265a043c11f010d07b6215806a83d30fbc09f8dfd17922da20e8cdb506b9047e0e8811f064a004c0f489cd1362277c4ee80510f421d8c72d81ec83d30fbc127411f823e074614982b50536000600080cf03a226b44d789bd11b6378c3d48e2918e227a20e8c2571cd62742067c24d027e1a0435583dd0a7a15040ad80d3019e0b1478a8afd065e3bd42db8649204207445548205057218cc55b81e9141d0ae655a8a0d03d30f040f441d184ae16dc32b8e6b040a00ec5f74001849a00a44eb89ff13961f9c3f489bf13fa055c33a82b700a2155c32a86350f321e7c70482c70e421ca415c871b0a02141427f834705ca0c342eb859b03a216cc0004029849a04fc34086ab07ba3f546eb853d0a82056c06980cf058a3c5400f8afd065e3bd42db8649204200a45578ae515ce2b6c1024029824a0b8c6418205006a00a458d8a1b177e19aa171c63b0c722e4a102c2051a8a0c1467042b58526004c8188be50dd2317a152c5571bb50a4e0fa829305360f441c58f6306ae15bc272832f054235f41648011002e002409e85ab02a2041c0528e7b00d50a860fa85850b16189c38082e10c2a12cc13e429d9afa199a149c3e9002626c44e1801307d2278432b89dd007607b681889d8810f021c08f81ed064a004c5588ac11586299c1e28abf037a) (q (ReplayFast.packedGroup 6 0x310a055c03d1c2600f47b880aa818f00044a7895704c2153478183fc81570d2c1b183ff018e02ac1a3850916b640bc1324347927a255c1a382610cf20992063c3ff06c6031c1a58000818f255c1a3847681570ffc1c7842306960ecc070838f14a202ac01e80a9018d108e1d980e1007a02a4528894f12ae0d1c04781e9082717dc6218c411ffa1aa21ffc03d1ee20ffa207c01311be235c29282e287ff0ffc202c01312ed0ffe01e8e13002625b41b186dd01ea0e421ddc1571555031e30080c718810ece01e8fb087371b7c1c843938dbe0d1a1c8c40516b50bd64ef801311cd0b7e4fa89f70db227e2157c6330a9e3aac7228f5a837b1b640de429597021b645c1424f9ee216da0f7c6530d79079e2a783fe82d717dc4f341458776362201ec1ef00261f443e7841302d600f44ba86a7049e238c09f856f0c560a541c8839307d2240c16f82af028a079c3f84295882607bc009816b007a25d407686e112ee194c35186d7128a3aec3d5876f052a24a471982f512d90a5620981ef002600f44ba80ed0dc225dc4a28ebb0f621cec1d787cf0fa2093c471816b0d4e15bc31583f10dae0e6c14a8902849f103c0f7403d88261a1c01e86e9049e0ecc211403d8d0e07bc00984130dae25b422285230c661ba41278e57073e251401e879f0ede39e41918256849f11140f78013085507be209846316b61b845ae86d706c6254c0008391163e055c1cd8a510cf21a9c352881b102e05ac12789db027e0c8c2b782570c560f046f182df03dd11de07a826084cb09943cf876f06462aec755446388261a1c22286e908c61b5c1b18e57073e2c7c1d9867516a209943cf876f064640dc12b446388c6104c4ed84130dae093a227c393095d0bd60a78dca83df1ea4714834503de0bd4196844e876715641d9447190d2004c4224451830627e2226c18313f503ae0758bfd166903ae07b80eb01e22eb2077c0ef01e203dc5da40ef983203bc5e8416b882605ac4a986d702d61144209836300021b84226839f06c6000472b847101d91136209816b11660d8c0b5845108261b5c00086e1073e395c2264451882611140b586d708a20bdc238c11513b5118e209895288b7045446e4451882605ac4a988b305ee11360c189da8893060c4fb43198632136a222c41301d9027626b809c846f29441c78b1e82d705ac11b83fb00261b5c4b9843b822a238a0b5c16b0d0e0fec37482f70847395c1cf423782d61a1c1fd86e90026108c1cf8e57046e10ae68188e2884710540b54237802608dc42c4415802625cc68182f711c50e3631686331b9625b20c4c62d1b9629fa0b5c01303121b844bb81890d4e105417b869d0d461b5c1b1801312e624a4329816b1c1612f46ce896112d2256c217891718f60fa449a8153128a241412b416b8ade1a0c00983fb02d60fa46ec8aeb122e0a441d380af080e1cd439c87531be61dbc2568b1112d225b4270817682d70fec1f880130fa21f3c4a28ebb075e1eac3d8876f0e762c44203896d01ee03ac14880f10f2e0e340b58bac882b004c471840f8dae004c1fd8973022a061c1f8418980260fec36b86e912f2103c72b8188881f004c1fd839f05ee0622202c01312e90f361e68740823f047c6ed40b981722b32171c6710ca60b8c667418991ce04540c44403823e3c821ffc55316e10ff64a78831129909962a7902a846f061c47240f58a9e18cc2918e4e801f179411b8265001e1a442fe856301e900be004802f14b507fe009895a81db2d64009897281cf14244b640e581da039407340ed81da2f9a073cc5501ce346207ac5e503fe3fd2076cc1701da30aa072c0f501ca31720ffc67f03fd08b65f88c2909d630ca0ecc22d18690106020814d064a40820e2c1d9193e2f3c0ee8d1a801f15e42bd800f038903a648a833901d231521fbc91700262a321f8c857002622ca1f7c11d1c69038e0718be701d22eca1f5c32b03c90ed60d681ab0af63bf216ac2d518d10c4e513801311e502b61898fe3015a3f8c1da431f8b221084306831e878f0f1c6ac43e799f232bc10a8d5081c7038c0778bbc87b31b3478e87ae878f32c410a8cfa8773312410a8c50876b17b436843b19ee219221bfc8f706fe246a1d1c96312ce1b644b2437f836e24e21bcc97312ea0da636c8976851b23d447b86d911f1016602c828d0a5a0a3c459405990f201645134367951a1b7c55143518b4a1bc2007c00f04010d2e70d8d1d1b5a1b7c5c8434792ae255436c8958808b011406b433981ee243a110c2211ab107660ec8bc303be32c20ecc1db03b22f5a198c857051e245a18fc41f0ead0a4642b89170522254a18bc23304d60ab2189c26b0bd60c3611a8ee485e3023c4b042e9830e238a146c3fb051a14b2171ce4519810ad62908312854b075c6ae42a19b261ab214fc1b104850a7629e853b07ea38720dfc13f037d0a1647a82ab11ed0a061ef841884ef109449f421f92ce10944af4213842630d2102c63b1ac907a64aa863304c1062642d818712ad037648189610bee25d2065cd71091e181205fc2071c320e8a03fc207031100a60db8c04800300a4000807f1c3202fc06540cf84ae2ddc5b68b81154604e432b852101b902fe05f81e9040a16dc00c80cf0a8a2b7c1868adc840b071c06741e9817e382c067c183112902fe0aa80cf040a16dc05f854503d2) (ReplayFast.packedGroup 6 0x2ae01f80d10051024e01f801307662d22014c03f002600a44ed803d05ee031c2ba4029807e004c4ed803f010e0ecc01e82f70fae06fc28580f5005202341f8402981f6004c1968dc50562095c1fb8a2700b200a2036c087007a395c709839e80bf2dc431980b8807f021c70a805f00da00fc04383b3007a071c2db8f2f004a374c79d8b1312c2256c471825712e629fc4b4807d8caa04e43e4406d807a384c01f8087007a0e7c3ba806d11c5017e4b9805f007e021c012807d1e76374c05980930156216c428884d108a3d0442740b38d0e0e6425740ab807e021c012807d1ba63cec01e809304ae1954055894511c605947a780b10166246c3fe896a815700fc4944093807e01f402f83b3007a0e2c47d84af0c1e18d430080dd076235e203ec087007e01f470a839e80fb017c043803d012601f442d88531a061dd423840938d0e113a03ec03d010e1dd4174895280bf00fc02f80bf00be047c1d982070152215c01e80871fc6181c1d982071c32037413183d5007e00946e98f3b011e30dc471825700fa0f24585891680fb01f44ba89690166024a03ec4c512d1017e1f88953030e00f40438207007e0e741d983a50aba1454471403f807a384c01e805f1e5e3dc408f83b306c600fc1c483950b6e03744ba8b1312e618cc4ad8969128a109423684c30cea02aa01fc03f00db25d40768d0312a5017e1d9805f072a037401e8f710b6e047c0368b290aea13044ba890312e6256c42b86331f6501b608f803d1ee2017c2db854d09ba0ecc1ca80dd00da00fc2ba84c10dea112c0da8975128a215c4b481590cea023c241406d8712017e4a982dd007f00f4709803d023e021c01f88e31e5e3dc479d87750a16254c076897512da099402dc65504ad00fe47180871e76254c0438f3b01da00f47b880870eea142c08f89750fae016c79d829107420ecc1cd84151d4615d40df813f0ae21bd401f847b019a03ec29d86cd0ca2196c0e4806d0562017c0f5812704ca1bb2036c3b3007a308c6968d3b19ae1d2c23e82591a7208f4679405b810e3cec076803d1ee2021c3ba850b12ea15c414e8f3b052214dc2ba8b290742081c1d9839b082a117c6d584590ae606fc09f806900b60c0c28f81c1056201f406c86590d96335c6798d351a5a01b41668d3b031a16d42ec81f304b2166420d8d130e1a243448582bd0dd5099636f8577034609da0f4ce1912c9062e0c188bc818f04040df409381261de47a340ab8aa61a5c23f4087831638640f4818b018e02ac0e385b709ba0ecc00c803d1e5e021c1b18293000215d458984c1171a03c45b586ad0eb60614307838b04c90616048818485270cac0c5426585262dfc1dd8b3883d30ecc0438b748157021c05588c68317031c0fe808784c2021c1d9803d03d2099479781c70b6e0bd45898295172218cc5bc8b6f031617341978a3485eb07a40638265038e16dc26e83b3003200f479780870db215d458982f916da13045c0842508720bd456f8ec30b9a2a2a17ac389072a2cec30781570cf202442618aab0e921202132c0ab1e6a021a0f4c34b010f098404340f580262d22043c363018e079c07a8087018d03d606380f506c6079e195800081eb0d8c06380f503ce00f418441e78ce20004009826481eb031c0098b5a818f25cc0638e1912ee3cfc01e8f71018e0d8c4bb836912e9031e01e8e13007a0ecc05580f5018e07a417a8f710726079c22d8347022a23a21a3cf2f022a103a0f4c853096a384c42d40c781ea02ac1d9803d06c60d1c7978f711c260e7c1cb83e507263cf40638b79125e25c4725895e818f3cbc7b88e13072e0e4c1d181e9018d0e8e7b883d6872f24b44ae897b12ca1c9c639896e868f0ecc42a885d10a62134130839f10b63f3c1d38dd884c300f470940f581ea25ca0a2c46d09861a2207ac0ab076600f41b180f5028a0fec1cb8389072a25d41a38f2f038e079c130863307fa0e8c36c860f0bee252c4af86751df620c21fec3fb04c20da44b3894b120e100c4af436987f611da1a3c855108a217442488510db218847904145807a3dc41a3839301ea02ac1b1843b108a2174429814511850d1e07a80ab007a384c17ac85b05ea1c9c08a40f5807a3dc41d9834703ce0ff41fd838904c202ac1d9803d06c6102479783690c66104c07a894b12be3d6c740904c882703d44b3440986c621741ffc6d901e90ff61a380ab007a0d8c2ba8573037e0bdc1d3810110ba230c6c4885287af17bc4b643938d0e0e4a1a3c0ab007a384c2ba81bf07ae0bda08fc3b312c102ae01e8f71015503c63438a7e81570d1c05580f1023e0e3e0c189f4868f25cc078c0ab06c60ff407883ff00021b64228811f807a1022078c3fd06d202ac70c811f0c9200f42db83fd0c660ecc078411f87fa0da41b183b3015600f42b8854b0b6e0ff41c4841301c20e5405486331c320d1c1c7811f0369104e3198e1912ce0e8c4a08ddb0f320c946f98de312650ff61fe836307fe0004055803d1c32104c204c4090ae5104e0c182de87ff0cac05543fd815638644ba40f1882234f478580f701e22f8c07d8c42871f02ac07083b3072a25ec05489070c660d1e1d9803d011e104a17cc6d916ed02ae076803d07fe02ac709803d05f23dc45ab42f996c636945b18633007a25641d98b4d011a0d8c000818313c206fc17b80fb05f2))) (q (ReplayFast.packedGroup 6 0x218c4428261111d010e00880430c0a261c22e834080870cbc0a680110716073c324809905b62a7c3af8277020a029401581b114e615e42be80430cc20b243be8a4b0a820d6a052c24b05a23fe41644099865e05344ca8011039e0e2c20c825b0dae198c137806f1b6a005c7a4801f0b56139c08e835501321d7c29c856b1b1a029438b85af08c210dc06d80e501e619240b4816703060d3c5fa40f9870a060c11840f38c9216dc36b897301e60376492892f121224b406e892681e7148c79e84dd0c7238cc3c389770ace1d9c4ba8523055638940b8825311a9036e32488c510ae000414e816717e902961c5832f0b5607ec32485b70022092c16980a50a361bcc42b80f901e629d204ccfc50cc9005e00b814480230e2c20c86d7065e073c48980db01320284008814f01d2070c0b286be838723dc0c1898c82cb0e1447940ef846e23e2008c32f039e0e2c20c86d70132028424f855b0ade244c06d8e7b04b6198c00885171cc60544077900d197e04f438440a1908e21ec0b088728023156c19780110142381c80781ec81430e2c2db8649047603d2008c2db0ab60e2c05083610912124c0358341002216dc324829301eb23b45068a110eba283a04cc32f1cf6174c2ad8913039e02640a5814f01ea1cf40e181c11b6e17046cd891081eb05941a485790afa198407a4099865e156c2b7838b01320a5409684e906810a5604c832f1226036c1c584191cf6174c36b81cf052a145c075900d01b2215c14ec16900010a56324832f0ab615bc48980db1cf60e2c13b823b84762be42d5423b852a2bb416887170476128214ac35506a613942a48487049600ac03581b1002215f41644099839e0e2c12d86630142026414a8df702a10a56197855b0ade39ec04c83610682192424984890142244c06d838b00d6004413b829385260d5c12186c305910a4e11c82d106aa0d4c65b42778c92174c6d889b90312318a0e7c32f07161a14372879d1d5a106436885750a7238f47b1851d0cb63f1c13281cf02a2004400486191b1a01aa132c62705d9098e1e582aa84c30f242e7423794220e1451c4161870a0002096c161025907b64d384e1029e1df40f641a9818202f46b681a91b010646216845282c31c5c0c88fef09f200247b78e3c814b029410785a9046d04b638b84f709fa38f409686c31af901de0fa8f6306ae01dc17986251ede3f5c54e84f902c2090424b85e080ef3d8c27b8e050e2e00dc6ca824100ee090a12dc0151795091654c83c9161101de24b8076847b198c58042378482092c0fd85fa8193019c064823683ef173459341a78496091c0d381f6820b00440824231846227ea11bc57f063d08c64de80b91391049e21384ee8247081c05441218242048a027c0651cde04fc6fd832d0256049c1918185009d086e1be8b44841f18c4125404f803e36fc02741fd9136225c3ae889883f329b4538875d14dd07ce44788a3114204ec45241bd837a049455341eb836e33820e4c8ab115e0bbc45641bd95de2bc41778af2837300ac539418d878206f20c5c8c50c9235da0c2cdc5145e40320b2c1910e2e00d47bd41598572233a0a2c1f906b904ee31a81bc80c736a40314041865e010202fc13b00bd04e61fd839a805308d4014411f803228a208dce11116d045e00b811a81f70ddc50340f589ce1d3a06ec0b50ec1036610d820e8043097c01040cd82ae0dcc08b40c79bbe3aea05fc32d1fa502ce329842e815b125424540ab93b6024e00988e2810f31d469584eb1a6d01f60cc8197054e201202fc65503720c3a01fc1f10bee023c11887110e261ca43a889eb0a62270201ec62d0c662f042db402980f202b200cc0291c3200a401f80b3038e16dc01e8f2f010e3cec1d980ab004a374c00c805f1626009426e89f515ba29fc5b5825716fe15a409285210d5a04e421c85db0eb6314c3b3405f807a0ecc043803f005202cc0558019004a374c0e385b71e5e3cec589805f14fe095c4fb8b6d00fa2e0202fc0b3007a15d4260808700520cbc58983b3007e02ac00c80251ba6071c32485b71e5e3cec319825700be024c154838b018e195409c8fd9056a2b447a08b308127174c307900080bf18cc0c28093158a0554490401996ea00946e981c70b6e3cbc1978bdd00322b3c5228b068033006402f8acb04ae04945c540b98caa00ea059c0291c32021c0148f3b007e00f47b885b7064a02ac05f80b3071602e443688c5119a225c455825b114102e679d838e816702fc05980ab005200f47b880871e7600fc1d98601015202e452e40bf805200f47b880ab010e0c9401f85b71e7602fc1c580cd01a2225412b88a91e8221aa068c899115a1c7445140cd80520e2c0438f3b007e095c0c180c793721c744e840bf816602ac014803f007a3dc42db80871e760ecc30080a9065e02e430781b5095e28fc7f38a008173192404880b9118a30fc2fb88c8817302443248a7f187e17dc22440b3805200fc0438f3b0766062c4f340ab865600a2049c9e313ee18cc0c2406d83061eca014c261007e021c01483b3007a0e7c03687751baa004c2b88b131e5e15645f2850913b62d645a48b4504ae01f45a7406d807e00a403680d1048900a601481fd007d00a601e803f0612021c70a8029007e004c01e809301562c4c79781150aea13041c88633168a2d3c0c28145046d) (q (ReplayFast.packedGroup 6 0x1d63728f3b004200447d88f710b6e01d4058c0b70162113405e8183137902f60ab836f0e3a1d940468b06816f034446640b1915a060c4ea407583961b942b88537201a00647b886490b6e15d479d8021002201d2052c649111e221446281ea813b26bc55a859d14ca224431980b1189901d60178c1b00ea18cc1bb8ce104ae06dc5354075935e060c448402f83960e1431d80a119c2347c2e9845f03a62f62010c011005e102c20b829b00420de44b980211ee216dc19583250ae619244bb89291dee18e46b740219ee2006479d8945004225e4472832b064a24ac3148f29126d00862db81cb06560c9401286490b3e008403a891b125a24e480e88e680eb1a3c48b825704c2238a017c02f06f200bc36b801905020044017832b0dae00640e583db0ae23dc429b85b70c924034198894500ea24ac49b891912f20dc43d24075839601d4496837f0c72335203ac63319aa095c0db8916805f0cac0088075003202747d3811f00323dc420c85b70c920e9c1ef802f014a25244bc89391a62239a052c94506e2081204ec32512ea1b940088945125225dc12b897300ef0f0439185050e8101d600c833100ee348403a897480ef10343728975066200644a280751a2a25dc1e2891680eb25141b8892880c700ec48583c51275018614781b7199a1dcc7938dc519de349c12e8c56808b24e44988371123d00ee01d83bd0796252a01dc90d0782247201bc6a1083100ae01b8062802338640084017820a1322008c38b00220f440fa83570536150c4918017013212ec01582c105d62c140d28241048637846b685df0b7e030c30a402b8716004414d809907a207d425d835712460cbc0158d2f05860c4413e8075018206a405e8d6d1ce636047b381b9013900ae00883d1071607d47b181c706ae0a6c19784e51c1600ac2b780ff1ce616ac7fc8f54802f38341c5801107a207d41ab8f6305360cbc1958325002e13942b78077005600ec48984b30e0209fc2bc90031e0a0a7a01dc0d7008a143c488815080570c94195828304fa16fc0208f9105c2244476240119c1a0cbc1c5833300220aa404c802b038e16dc03081c70b6e029451b8a3906560c947ff83b70076283a052c1c70b6e0cac51a83b702c203d2030c8eb00c100ae192801107160aa404c802b038e16dc052832b13f20b7c118875d13e90296008838b0552026401581c70b6e0294195811317222e3458e80b700762b7a05bce0b0dae2c4c06740a580220e2c15480990056071c2db832b07160aa404c81c7065e192408985d301420c1457040a1870a18ec76a8ba31a3e356c0a7900d03aa077c5e6402b864a071c2db832b0226382c4948975005623a446c88d504c62392015c63b12e6153c291802b0f12364c276821f0e960f3c155409987aa1b9420c4011864a0042021c6d9000100ae79e83791d55008642c884510b6213c425863304c100461958011081a3dc42db840b07aa0e9c197838b0ae215d47d88537004200ac0218007122235ec06e80eb1196232415588c680870cbc00883d5081a15d42b88537004200ac80685391ee216dc20583a7071605440a080dd1cc615d4021806101321bd425f8617036200c407588788087398c2ba8f710c92010c04c85d30dea12fc30b81b1006203ac0c58f3503fa3b5446640999cc63dc43248b29209600c407588c503fa3b5409288c1111a21bc05b8c44808715d402186f510ae12fc0758617006206c2021d04b006203ac42b402b829a00ac0d885790afa19843be8b2d0a3d00861978011081a15c429b8fb11ee216dc20583d507160082017c92d12560aac4974021a01a3dc4017814f000e24446bd802101ba03ac39e8878805f40342ba8f710c9200bc0a880430132028416f83b7030621f2050c0f5000203e405040999ee2192439e8dbd063a0b4460d809905be060c79a40998c9227cc4628183069d010e1d3804300c30a1447c40438c921cf46de831d05a224a2017c14d005e2a7c08280a512520b4c360402f80c2116480f820e80230cac00840218ba639ec6bd8e7c80230cbc1c58207039e005c00884170a8e3dc42b885751f6214dc71e8f63201a08d480d82330042052c0a7891104ca115c06a802f0c92062c5018b1717be35dc346834f030605cc1bf8c4e804319240108151027a0b246de802f031235da010c75f004200be16f802d03060de2016c649118a3cd4450826111150086324818919d632146328d6f0042310a008c38b002e0cbc0e784190dae004402185b7005a00bc48881c101ba35ec07580a1118a192442b809900020e14118888d04c2228a017c02d07160cbc20c8011008616dc0e786d7005e054424f80a10282037407480ef03860aac4d0402d87160cbc0088043039e053c017802c8087005c0968559032100b61c584190dae028424f80171e9216dc32480f5005a1c5c021402d8c92127c125802d00873eb407c88f2802f058c00b402f80220e2c19780430a2e4034017812d0ab218141a0845304aa1cf2017c38b065e010c0a8814101ba004420c86d7039e16dc01780eb01b500be0a8813d0282145c806825b0cc600bc2e9873d047200c40e840dd80ea0352017c1510282145c8068e63202e00bc018904a805f192439e90071b7a083c0178033087a186c04c80e901ba2b840fc82c5051e059c63b40dd81ba25ca04cc649118a) (ReplayFast.packedGroup 6 0x19f431f85970f1501ae1928043902e00ae00987ce803f1fdc00987c0802f050c2708e910b0a38440408327003e005c0218019064a0c9c040802b014a050c270819f00d60f8c158406b8cfe197c2c3823d088e147a021c325064e0204159802a802f005c165401f8286197c00f84e10886168200fc325064e020401582b300320c541938081005613840a184430cbe16242c38579014a025c13882670ba61714223806b0992020c00f8e110ac2010c270824900f61c2421984f70d3615c204ec95312520d944a24097864a0c9c04082b10055020e04b85f909b615b2040c3270ac202940408e0b0ee102062b085710252020c70580a50af2025c00c8e110ac2010c32f85890b0e050c270843309ee1a6c040851f0492111c6b640978ac21a842fc843309ed020e0418e0b0801020e01580191c2215840218579014a1a1c2578fc90c0a14fc084869b010206ea015c019028613842e18327064a00ac08d809701062f143bb4083812e0294015832709c2050c74885b90cbe147c22380830236158404e867f0d36263c4ce86ef0c1e28046628d35039a33a204ec097014a00ac27081430cbe147c223811b0b12161c2c185610d0e01ec00f819f040626742574097814a00ac19384e102863a442dc865f0a3e111c04186a10ac215c2041c11b0af2158427d84f70252053c3c1873d1402032c2c48587178a025c04e402b814a13840a18e910cbe147c223802b0b12161c2b080830496090c03c801f02521dc404f832700d6398a041ce110ac2020a015ce110ac200ac041c327008500ae2fc80a502861584270802b047e020c27b8e912071020e01585f90cbe16242c380a502861584270869f00f63a4428f8771088e04a46b68d7a805717e40528561048200ac34f8080805717e40a1856109c213ec27b8e910055020627081430886020c32f85890b0e3a4428f85490ee2111c0408e4881632ee460181dd187902962b081431791028610c8c46813b2f146e7899c80ef1c0c18040758f2a22d2031c26b04d22bea030c385027500ee031803b1261011631c8bea80871c5c7b48fef09ed005676580150c1500be36b86e5000100860c189b88023143481f4007865e00bc518802f000e004470c8043038e16dc01080a506560272010c043038e16dc323832b0042282a021c325008623ba008c02f0022287a017c32b005e001c0e385b700320aa40088325022638647058649008a01845c686490ba60ddc5b580f10a42356c68f8db117da076c09285ba80c3071c70c86490ba60c9400c806100ea18cc1bb8d5b07fe17345b74061838e3864324832500321b9420c83df00c201d60108ade80c3174c3198377014236c46ad40458ba624a44b980190a463f4c31c8d5b008a0dc4334895d03d20a843c4402f8656001c0e385b700c20aa40088325022638640178b3b167207dc3ae8af3148a2ae2017c1c71c32192419280190dca1e742ba84190a6e0f7c8068075167e00bc55a407583ee01d40178ab280eb2bc45228ab680c300444a240218e3a095a003c32f1c3201d403080070022008403b80a58656029400086d71ee216dc192898514320ffc50d407780c2001c03a8f3b0c8e26040c1887480eb0cbc70c8061000e01d403b832b014a000436b809d049d02961bb836f141d0276518871d013a0f04508409d8e3a283c2888a1080ef0cac3728f3b00c201d40038f710b6e25fc38e8a3080eb0184003801100ea28945118a2106561b640b08a0880eb001c008887700c23cec0c1898280c30cbc00388f280870cac70c88ed11ea23dc7a088d11e760a3403b88f8805b0dbc0004021864a284a003ce1900220084030840b082e001c1958f710b6e0c942b98fb10161001e19581cb0042018400380110816105c14d8043082e3dc41bb80010536102c0e583250ae615c416f8537201a060c01640439ee216dc19280430ae6034477b80d4800f105c7b885b70536102c00c80111e76009419086490b3e1b447d885750c5238e4003837700ea060c1a78d5319c231846a2830704be0adc4cf40758c9223146a98c6102e60302003c09d070a18ec76a8d5318c2053c0038d7b02e6038c4334061864a0cac05280750042006400880b700c23ec42b88f710832152c2db83a71676055c0618679017a2b8c58c8b7b06de049470b808d128502f605e8ade81872e4c05e8ae680c300440108075014a02dc36b840d000201841b78ade80c32adc5788b3f101620345a180b90b6e1564030818313aa04fc17e406195e22a1c1e58060816f22640ac80b70dae093a052c3250022008403a80a50656155c00c80cf01860ddc00086d71ee2047c20c85b7074e035c1558183138e26ec1a78f530e2a04942828f2281af060c4e589bf0e3a27f2061c01901863dc408f84190b6e0e9c06880d58556060c4e940d18306275a067c01900860ddc00086d71ee210642db8649118a0e9c0f981fd056e3b543088d448087224445788ab070a010a052c3250149030e36b80c30001029603a802100220cac052406183960182052c0190396033c2b88f71083214dc2db8649074e0fe480680d106ee19d4052828f1996347c0db863b1de102960ab81f305ce0292068c1bd036e03441478cd719aa1a2c66540d1912204940e440cf8dae00041bb80c3870a2aca03ac0190dca0c84140832b00e9030643283bd10c1)))) (q (q (ReplayFast.packedGroup 6 0x1044002c019000a072c2a285d2800b026419581cb000e020c00287f109be06ac7bb83b5006200ac1e880d90832151402080a70446089c6ac40418396001c0418db100da0152002c00d01320cac00581cb000e020c02e8079000a02940328e3509ce010405e8db1033a01f47c48c88817b02f465882211a35029602e8005000e020c0e280a5017b02f410e822b1a6502f6661822519490296003805d01321cf419281cb0e1604446db81c500f20cac003808300fa1354750846480fb072c6d8838100a9017604c832b0396001c0418c0f00ba1cf4385810c80bb072c032814f1b62067402a838105a901560e58fd312e5001600680990656002c19280070ef601e4002805500ba38d46da84e700fa0d5408b40058396001c39e870b0222124c200800481330cac0e58007013202947058e190c0102de6dc8dc30ba610fc24b84931f41029e6998d1b045e3072045c38706e62cea03ec00d029e0fba00ac2cf002901b61678381005d019e03382110425019e65c8217180501860308cb9180608bc663406180c207646b04061845608a4620403782d627da015c1e104e9007e6258b2a802f10a404582f0801700dc00f80190016004c015819700c21b843ea87d3204e298c4a38d03002e1efc3e18d8f02fa1f12030c03700ce007a005c02b006e1fdc00587b300ce00dc3e380190fee06643708821103a409c1c2863514c635144a38183002e1f6c3fd82b700f9002e01580370fee382c70a800b0c9e2a02015c03700561fdc00c819703321f1c03087db00da1b5c000838506de2084402815f06bd01b601b87f700cf3dc40054061806e00ac3e3881d016e029c3fb80611042157406f806c803b1b741b280c6801700640c9801d00160664099806705a102de01b80b6814f00dc05380b79046004c3ec40a7806e205c0cb819900320e9c1ab8013075e1f12052c243133a020a033c5930b02192a01bc0190b26064c00e800b0b020664011803700ce3dc4397864d05a1019e01b8417000e020c2c78197032616042fe899c806f00dc20580070106065c0c98f1b014e267201bc037032e06641ab8806806f008c0038083032e064c0cc836d006e019c0528bfb1952085419a80a78bfe124c38240a580ce008c003808306da064c00e800b067a32bc20b82d70e5e31f2033c023000e020c1b6819703260074005819919ea325416b8c6f082e1cba01bc023000e020c1b68197032606644ce806719ea325416c80371a01019e0cb819300ce0cf46508209195d019e0c981991ea1008e01189b9003224a400980a3157a384c7d881bf0ae6001c0418e0d15be2b2c13c83dd0c0217dc1c38d4b19f9008e033892902aa028c003808300422b8470c85710aea3dc47d88adf0a96130456a8acb0bee19c426e80910306120c44a8b1315a1008601180211129008e03386e51e5e2b140e38ad51e5a2b2c003808315ba24a4048808f16262b7c0118ad0804324a40098abd1e760082051c013157a001c04186e7005e0e1c56f40999eee06ac0188098811f3864033cabd002624a2031c473011e17dc30080a9185d006e6f187a91c520f04003808306da0adc00d833f02a607c4340401b86da012a006c0bd001900561c08000801b030400680070b1a15fc3018c27002a107400c8a5900c500360038015001a006c03381c70145019e00a858d0afe157c05240158186005405e883c802b032c0538015105202f4033858d0afe156c3f584cb0bfa001c1f04015802a02dc05385910afe02f4322858d102617ec00386e50fde35e205bc0a7016e20a400ac0bd0936005479d881a816f02f42c6857f016e032400385fd0fd50326417882a816f209440f40a7903615fc05e84730b1a17ec00c85910c8a019c0068421083e006c00380830fde357c05b82011a1a082c10b8d37187e3e2c05340b78afe02f4239858d0bf6165405b80c9097502de0038473003215fc00685b1016e018a065c0bd1bd620e2061c0130fa1030606087d0802b019c2c88595083e15fc2378d990c1a0052060c013103502f63e88013106902de0d781b2814b17f471d40638106163400d8097178a018c1004099841a091c0414097849206ec041c9030c1e02946008a5f0106058452040839802020c05289030026294473f801314a21b9400c8a5f0c1e192451f8d65030605a41c2837710fe310c51e8097021215d2041cc01014a240c05b8083014a240c0098a51004a02646e989928133240c0098f3b14a1020e05289030026294460080b701323004481801314a2029405b80bd0c1e02e404140bd9e76264205bca5f00262944307800102c20ddc51e8e0d1321029648180130656294204ccf3b1331025e00c80988107020c04b81c7016d025e44080a5012e265a052c559014a1e7405bca510026240a052c4af0c1e02945288e0d12060cac000837702c228f2052c1b50a4a112c2ac813f179212bc34383fb002635a448388ff0ee2154c09782e311f5025e052809715e9029604b8a51095e02940da8525030623f448383cd065623ea052cb0d012f340c25740838106004c48040838b6e2942040c01307f60e441bd892880d7262c0358cc704323272035c2110456343a00bc0170cba050c0ca83f300d61f1c40e87db03061ecc03dc55901bd01ae00987d50fa6340c3df401780d619747d180170cf6158400c86e10d5e) (q (ReplayFast.packedGroup 6 0xa2c01f402792ee3864002832b12ea215c00380830032008c1c1806312c202144718e7b12e6256c29283cc804b38342244021800e0084041401d803600740128027005a1b9472b8b1e805b04fc36b802d16b22d743748b1f0ca615740af83e51bb20fa470f867f0ade095c1d380af04f6130401780a301722d4427082bf02ee11ac5a782c71d7212a2017c3e91bb215742b7867f027e387c1f28175151a095c09f832d1b820c4c0c28059036e2e5c6698177058d00b636b800701061b9c706808b03cd009e00d801d0dae276c00380830dca008600a8020804b006400d801d0006276c0038083000a1b9c372837310d600bc4fb89f913ea018c4f38325007a063412b400380321b5c09f80030dca1b845ac881707220ddc0128023004e00ec1f682570caa0cb4157802d16a218140978a5508ba1a0a016ca8d04ae2d6418981850ba6086c0184027827e0064095832d0d0601bc01385d304360222012c675102e04fc02887990f421ca43b18e5b16a215645e4803b07da095c1ac8a8c80071b5c001802d0145000e001832b16b9000e0ab86d70cf2000c1b98083000e2d643748e110a120c8c12b8de30f521eac3b78035168a3b040124035875a39ec5a7897d1691000e19186790ace055c36b82570782378c3d487ab1c52364c3b78725031e0d141a182bd05760cac5ac86e91c22142426e85510eda01cc2ee8003004b0cb418940038aa2148c40c805f1d8239e422a8b450c6e172c73d80030242049c5a4401b803a1b5c4a988e31c1a251479d832512ee095c00d80218656008a00ec6d707f6004c00e897711c61b841c8803507e200844b98e57128a0dac0128917069a0a441d582570caa068c4b685591da6181409784f90c5a1a0c1968d2908ba3f4a012c0131cae25141b5813f0f9e0fec196832307da0c4c12b812b052e0ea41c6806f1fa634a2010c3fb01da004c01288f300420fec37083911cae25140be832704ad00963708081004a00841fd803507e20e4409f80130f9e0a5c4b986350032395c4a2817d04ae00ec1f98eb1069a3a2c5e4817f04e6057201ac3fb0722004c53b8b151cae095c4a2801906d600d4010817d01d900d648b8257027e1f3c020832d12e60c4c2e98fd3030a00c60db8cde803b004c47180130022215c3e783fb0dae382c25e896112d2007448b83e9126a31ec4a2825702a6056c33c8de3006a1ea44be896d025e02740258022803b004c0088857097a25a470589610dae00742ae8d9d12e602cc4ad401d8d66227a008c6b307f61ba400986d712e615742b784c100ba25141d78ebb0f561dbc3a280110996134c4b4895b1cb2149421c88f3065a008c588801d0e6625b407b862d00910046009897300a601744a28ebb0f621cec3d687590f561c943d483af0cf215742b786530032038409f856707f6258402b896909b611b40188313052e007420380231c220c8c4b682570f96054c19d8179061602bc0084031802625cc4a28ebb0f621cec3d5876f075e04fc3e783fb065a0c9c034809d00463c1c2038339162200c44b640579d761eac3b7813f00263f14069895b02f239dc292815304ae241422a80bf0045014e009805d128a3aec3d58745075e15742b7865301c20fec1488917003a008c708896d00c225841968057062625a40298fc512b5018626584d312d207bc4ad405d8aba15bc32980e1002619fc5758dd907d20e9c48b805d12d2015c3ee89610f5a134c3ac84ab12b5017600983fb052215bc4898fc502ee25844ad84e112da05bc725842500462e6c19682b0809f081c17d40458b6e01140278223044a015661c8c3f09d62fca027c087045e29d2022cd23045a089c6408d5509d6357a006c00d034d0106006804e8077003409b4035801a09b2019c00d018900c600687968057003474b400b801a02ea004c00d028d0016197800511e60cac70c81c70c9216dc0038e0b0c02151400c80050106008c2e98381008a357c29a8d5a800b0cac70c8005000e382c30040058012002c36b802b000a072c00380831f623cbc2ba85d30212129c03e8db100aa2fb40ce8fa48013002c36b80410056001415181cb000e020c019805d001200d4018832b1d8a3ddc0d683b5064a102c2be8c1305920d5c7b885711f623cbc2ba85730b6e14ec0818ef70d9e27e4122803b1e2205cc0488ee31a922fa202ec00703960cac0d54033800a001c1f5400b8656002a007c00f19860844684400f8456086464c400b808200ac00282a30396002c192841717b62e9c797900d0ba60a94671400b8396001c0078f85000a003c0848065008200ac151800701060174192846908ce102c20b85131cc611040058f95023201ac21a849709ea1804656808e80170034019800b1b6a365403c8d97015a374202ec06500ba001c03e8082801f019402e804100560014003808300c2105c00740618396001c04187031ca6398c232807c801f072c058806700c208a45e38b95193a075c0078c8e80cb010401580050396001c04181e50ba61264036806500ce01846e18e0109aa023c087819d05323272036c1cb0932001400381e500560a8c04180b7061a105c035405d800a0a8c0e5800701060174032806d1f0a3312036c19b0456342c6ba85e50619019620b800480bb072c20b8007010630f411782291aea3ddc6624041800a042c20b85748057) (ReplayFast.packedGroup 5 0x3ec401c804b005a00fc79d8019005e0c5c3098c1309b615c429d8f630d9e1464232803505d6007c19a88a700a9007e00f8257077e00da007c0070016011c197803d1f6200e4025802d00320114003800b065e0cac028400b9f6200b400c800f00ae002a007c02d000e0064205804f065e003c04b803b04d6196c2ba861909a200ba007c32f08163ec40168f3b000e0064014804902463cbc07e85d300a63e3c007402d9f6200b201fc0190aba1b8a01dcfe1000e00ec36983df007d0176084812280b30ddc5ad4057800e0014091404980920f9a029c337077208ac0508336809f2854368402d800e3864016400f801e0f1a023c0070ab2013c19480468097001c19780528093012410c82111979012664b822b1a09011e0258048804f071c03d401b800a045200ac55701f5002e5e280268007011c7ae4001802e002c00080032061000600a80010016156400d4053840e1e02028c2071f09012e10380768093081c03a40419b46020a003c007010500fe10383d8807b081c478403b840e3e0201ac20703c500c60d08082805f081c156402d840e1802013c24b0105009604a80828043026c041401b830e004600e85708017005c000800b072200444a98183000500460c3801a8017005c0058001004a0084013801311c600442b983a7055603b2013c687002e00944ed80ed0dd215cc1d382aa804300040c38017002b00040c189528003005c00086d71c260d2a006c07f08a6020a005c25112d9000600b800107e1000e00e8e12800300842ae80171b3a03b408a80010036276c5ae8953001612f4329800307ee05d458f82e5019a027c041400b81da04542ae8d9d13b62d744a984bd0ca6002c07384dd0aa2000c1fb81750ace2c7c17281570cf23b9c06684d70f52020c3b685f90785000e4a98e8f163e000c709400b897a205c2ae8d9d00323f243208ba9063635c429f81311dbe15e42be800b0c3a025c172826700fe00340414001802e03b408a855d1b3a008c00d89db16ba254c5a284bd0ca6000400a8b4f06de020c58f89e507ca0fdc163825707961aec05c87ad01ce1d647e48dc71691006e009801b1c25008600b83910dd20fc40768021004b10145ae4021822a00842ba80ab0ae606fc1d38101026a0bba010cf7101cd005e00280210dae009c57480070152020c00b80191c32180401288bd142e2322012ce19000e02a40418017004a15c429e80071c3218040418019185e060c01b8e0d0d0206fc00f824d03e23f946084025800e020c1c380250115009e70c83788043001400380830042215c70c8975004e05b4706801b0ae625142ba8fb1074e0f4c1ba84c112c2))) (q (q (ReplayFast.packedGroup 4 0x254c0028e1500122d6c00280110a1201041bb80091c2a00ec09f800b00321b5c2b881bf0fae14dc2ad800302de0034212802d01da00143198367005e095c0db803d0c91006600580110a12010401f805b18b100460b68559002100360028b488013385401f81390012095c005c3f3029215cc00589c48013004c70a8975007e00ec29280090e721dbc73c862d0caa01040be80230346004c769896c8013001401d8041007e012400f817d004619540d1836b0752004c20380330522001414380131c2a0104199891712da010c14484e10ab23dc43028fc90062003400c802519160084083800900561b1c71082ff009900ce00980050fae38544b68043006600e2024c36b075205b476087930e76169c024801d0fad012600283f6803303fc00c400b82fe002c0bd4047800a2c7a022c00512a5010672b8005163e004c4a2403f800a03b201dc1ff007500f6196801e807700145a24039800a1814374818106320fb2005c541001500de002839080330064020400d8032003201ac019180d00be00c8d56805b006466e40298032320a00fc0050625005e0098968801f004c02c8b1e800b001400b400b8d8a11d2003c1250a11001637280071f62002c197800f0816013c2ba835100ba00140058047000e0cbc01e85b70c8e003c205804f0aea) (ReplayFast.packedGroup 3 0x11b404684dd12fa00d400a875504b23d1a00cc013004600ec00c84cd004205b400e85748047000422580090043003c00fc183002d006e0c18044801f0084003c0011c2a001c00e8001000e005c7978008800f001c01b801b007e008c705800d0aea2c4c79780270982003c01d80e7087218bc196801e800f00dc00380239a0600fa003ce0b0036001c006401b8dae006c01f40178126002a007c017003100364b0801300190016002800e804300141f8401f800a0df200cc005169d00460028a8c801700144ed4007800a11cc0118f711e5e00ec709804507220e14003864917ca14240148425086200ba004c0050012)) (q (ReplayFast.packedGroup 2 0x14022800300220fd40b6801d0ae5001600780050036005a002c017030e003a001c001000609341a680208007003c00080030012007a001c00f0306000400c800f016a001c2b284a3049a004c005801d027e395c2ba8e130ae215cc6c381bf1ee2011c00284c1006e14dc1d3800d11a614240ab86750006) (ReplayFast.packedGroup 1 0x18013000a05b400e8e13000215c472b8e8b1ee200dc4a2825701ce01c401f40038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22941 : (runProg 6 (evenMask 217) (s22941,get4 s22941 0) p22941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h76 h78 h92 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u112 (R u107 (R u76 Z2275 76) 107) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22941 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1091,(R (R Z5323 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u16 Z1635 16),Z6942,(R u16 Z1635 16),(R u16 Z1635 16)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z237 65),(R (R Z4809 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1197,Z5534,Z1197,Z1197⟩,⟨Z1965,Z7261,Z1965,Z1965⟩,(R u109 Z3143 109)⟩,⟨⟨Z386,(R Z5096 u78 78),Z386,Z386⟩,⟨Z1353,Z5681,Z1353,Z1353⟩,⟨(R u43 Z2211 43),Z7603,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3460⟩,⟨⟨(R Z776 u111 111),Z5196,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1536,(R (R Z5848 u56 56) u120 120),Z1536,Z1536⟩,(R u113 Z2510 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5370 u124 124),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6980,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2916⟩,⟨⟨Z292,(R Z4846 u124 124),Z292,Z292⟩,⟨Z1233,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1233,Z1233⟩,⟨Z1994,Z7426,Z1994,Z1994⟩,Z3195⟩,⟨⟨Z466,(R Z5116 u78 78),Z466,Z466⟩,⟨(R u92 Z1440 92),(R Z5714 u124 124),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2244 43),Z7659,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3572⟩,⟨⟨Z920,Z5224,Z920,Z920⟩,⟨(R Z1569 u78 78),Z6593,(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R u113 Z2550 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4720 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,(R (R Z5439 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u107 Z1819 107),Z7033,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2991⟩,⟨⟨Z332,Z4887,Z332,Z332⟩,⟨Z1286,Z5615,Z1286,Z1286⟩,⟨Z2049,Z7474,Z2049,Z2049⟩,Z3239⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5140 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1488,(R Z5751 u124 124),Z1488,Z1488⟩,⟨(R u109 Z2324 109),Z7701,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3652⟩,⟨⟨Z983,Z5247,Z983,Z983⟩,⟨Z1585,Z6781,Z1585,Z1585⟩,(R u113 Z2616 113),(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4770,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1167,(R (R Z5505 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z1884 u108 108),Z7143,(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R Z3047 u124 124)⟩,⟨⟨Z353,(R Z5067 u78 78),Z353,Z353⟩,⟨Z1326,(R (R Z5649 u56 56) u120 120),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7537,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1518,(R Z5787 u124 124),Z1518,Z1518⟩,⟨(R u109 Z2361 109),Z7793,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3712⟩,⟨⟨Z1018,Z5276,Z1018,Z1018⟩,⟨Z1608,Z6880,Z1608,Z1608⟩,(R u113 Z2712 113),(R (R Z4238 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4540 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,Z5341,Z1096,Z1096⟩,⟨(R u92 Z1652 92),Z6954,(R u92 Z1652 92),(R u92 Z1652 92)⟩,Z2807⟩,⟨⟨Z256,(R (R Z4822 u56 56) u120 120),Z256,Z256⟩,⟨Z1203,Z5541,Z1203,Z1203⟩,⟨Z1973,Z7402,Z1973,Z1973⟩,Z3169⟩,⟨⟨Z395,(R Z5102 u78 78),Z395,Z395⟩,⟨(R Z1382 u28 28),Z5686,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2218 43),Z7623,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3506⟩,⟨⟨(R u16 Z791 16),(R (R Z5204 u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1546,(R (R Z5859 u56 56) u120 120),Z1546,Z1546⟩,(R u113 Z2514 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4636 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R (R Z5386 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1755,Z7002,Z1755,Z1755⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z4855 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1241,(R (R Z5594 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2020,Z7435,Z2020,Z2020⟩,Z3202⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u92 Z1450 92),Z5726,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2301 45),Z7665,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3589⟩,⟨⟨Z928,Z5233,Z928,Z928⟩,⟨Z1573,Z6622,Z1573,Z1573⟩,(R u113 Z2554 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4753 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z5453,Z1146,Z1146⟩,⟨Z1833,Z7073,Z1833,Z1833⟩,(R Z2995 u124 124)⟩,⟨⟨Z336,(R (R Z4899 u56 56) u120 120),Z336,Z336⟩,⟨Z1304,Z5624,Z1304,Z1304⟩,⟨Z2062,Z7488,Z2062,Z2062⟩,Z3246⟩,⟨⟨(R u107 Z557 107),(R Z5146 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1492,(R (R Z5764 u56 56) u120 120),Z1492,Z1492⟩,⟨(R (R u109 Z2328 109) u111 111),Z7708,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3671⟩,⟨⟨Z988,Z5256,Z988,Z988⟩,⟨Z1589,Z6794,Z1589,Z1589⟩,Z2636,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4774,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1177,Z5513,Z1177,Z1177⟩,⟨(R Z1889 u108 108),Z7193,(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u16 Z358 16),(R Z5072 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1333 u28 28),Z5653,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2155,Z7560,Z2155,Z2155⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u16 Z685 16),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1522,(R (R Z5803 u56 56) u120 120),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7806,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3718⟩,⟨⟨Z1031,(R Z5289 u124 124),Z1031,Z1031⟩,⟨Z1612,Z6896,Z1612,Z1612⟩,(R u113 Z2719 113),Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4552,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z5351,Z1100,Z1100⟩,⟨(R u92 Z1662 92),Z6962,(R u92 Z1662 92),(R u92 Z1662 92)⟩,Z2831⟩,⟨⟨Z267,Z4827,Z267,Z267⟩,⟨Z1209,Z5549,Z1209,Z1209⟩,⟨Z1982,Z7411,Z1982,Z1982⟩,Z3180⟩,⟨⟨(R Z404 u80 80),(R Z5107 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1388 92),Z5696,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2225 43),Z7634,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5209,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1552,(R (R Z5871 u56 56) u120 120),Z1552,Z1552⟩,(R u113 Z2518 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4660 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1119,Z1119⟩,⟨Z1779,Z7006,Z1779,Z1779⟩,Z2950⟩,⟨⟨Z308,Z4860,Z308,Z308⟩,⟨(R Z1252 u120 120),Z5598,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2029,Z7456,Z2029,Z2029⟩,Z3209⟩,⟨⟨Z505,(R Z5127 u78 78),Z505,Z505⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z5734 u56 56) u120 120),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 Z2310 45),Z7676,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3596⟩,⟨⟨Z933,Z5237,Z933,Z933⟩,⟨Z1577,Z6719,Z1577,Z1577⟩,(R u113 Z2558 113),Z3886⟩⟩,⟨⟨⟨Z141,(R Z4757 u78 78),Z141,Z141⟩,⟨Z1155,(R (R Z5469 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1859,Z7098,Z1859,Z1859⟩,Z2999⟩,⟨⟨Z344,(R Z5057 u78 78),Z344,Z344⟩,⟨Z1312,(R (R Z5634 u56 56) u120 120),Z1312,Z1312⟩,⟨(R u112 Z2084 112),Z7507,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R Z3261 u111 111)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z5151 u78 78),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1507,(R (R Z5775 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u45 Z2336 45),Z7772,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3677⟩,⟨⟨Z993,(R (R Z5264 u56 56) u120 120),Z993,Z993⟩,⟨Z1600,Z6821,Z1600,Z1600⟩,(R (R Z2676 u120 120) u124 124),(R (R (R Z4176 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4783,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1183,Z5520,Z1183,Z1183⟩,⟨Z1939,Z7229,Z1939,Z1939⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z367 16),(R Z5077 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1342,Z5661,Z1342,Z1342⟩,⟨Z2178,Z7574,Z2178,Z2178⟩,Z3328⟩,⟨⟨(R u16 Z730 16),(R Z5182 u78 78),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1526,(R (R Z5824 u56 56) u120 120),Z1526,Z1526⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),Z7825,(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112)⟩,Z3733⟩,⟨⟨Z1044,(R Z5300 u124 124),Z1044,Z1044⟩,⟨Z1616,Z6908,Z1616,Z1616⟩,Z2734,(R (R Z4408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4575 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,Z5361,Z1104,Z1104⟩,⟨(R Z1675 u80 80),Z6974,(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R Z2836 u120 120)⟩,⟨⟨Z283,Z4836,Z283,Z283⟩,⟨(R Z1224 u56 56),Z5565,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1989,Z7418,Z1989,Z1989⟩,Z3184⟩,⟨⟨(R u65 Z446 65),(R (R Z5112 u78 78) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1394 92),(R Z5705 u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2238 107),Z7654,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5219 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1560,Z6381,Z1560,Z1560⟩,(R u49 Z2525 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4712 u56 56) u120 120) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z5417,Z1127,Z1127⟩,⟨(R u43 Z1789 43),Z7018,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2962⟩,⟨⟨Z321,Z4867,Z321,Z321⟩,⟨Z1258,Z5607,Z1258,Z1258⟩,⟨Z2041,Z7460,Z2041,Z2041⟩,Z3235⟩,⟨⟨(R u43 Z531 43),(R Z5136 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,(R (R (R Z5747 u56 56) u120 120) u124 124),Z1471,Z1471⟩,⟨(R u109 Z2315 109),Z7684,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3616⟩,⟨⟨Z944,(R (R Z5243 u56 56) u120 120),Z944,Z944⟩,⟨Z1581,Z6730,Z1581,Z1581⟩,(R u113 Z2603 113),(R Z4038 u124 124)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4765 u78 78) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1161,(R (R Z5495 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1870,Z7116,Z1870,Z1870⟩,(R u107 Z3037 107)⟩,⟨⟨Z349,(R Z5061 u78 78),Z349,Z349⟩,⟨Z1316,Z5641,Z1316,Z1316⟩,⟨(R u112 Z2093 112),Z7513,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3265⟩,⟨⟨(R u45 Z634 45),(R Z5156 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1514,(R (R (R Z5783 u56 56) u120 120) u124 124),Z1514,Z1514⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7787,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3684⟩,⟨⟨Z1001,Z5271,Z1001,Z1001⟩,⟨Z1604,Z6854,Z1604,Z1604⟩,(R u49 Z2694 49),(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4795 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,(R (R Z5528 u56 56) u120 120),Z1188,Z1188⟩,⟨Z1950,Z7239,Z1950,Z1950⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z373 16),(R Z5087 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u92 Z1346 92),Z5670,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2203 u108 108),Z7597,(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3452⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5190 u78 78) u124 124),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1531,(R (R Z5834 u56 56) u120 120),Z1531,Z1531⟩,⟨(R u113 Z2506 113),Z7851,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3763⟩,⟨⟨Z1076,(R (R Z5309 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1624,Z6934,Z1624,Z1624⟩,Z2780,(R (R Z4454 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,Z5328,Z1093,Z1093⟩,⟨(R u16 Z1639 16),Z6945,(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z2785⟩,⟨⟨(R u65 Z239 65),Z4812,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1198,(R (R Z5538 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1967,Z7263,Z1967,Z1967⟩,(R u109 Z3145 109)⟩,⟨⟨Z389,(R (R (R Z5098 u56 56) u78 78) u120 120),Z389,Z389⟩,⟨Z1360,(R (R Z5683 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z7604,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3463⟩,⟨⟨(R u16 Z779 16),Z5197,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1537,(R (R Z5849 u56 56) u120 120),Z1537,Z1537⟩,(R u113 Z2511 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4586,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,Z5371,Z1109,Z1109⟩,⟨Z1731,Z6981,Z1731,Z1731⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z294 u78 78),Z4847,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1235,(R (R Z5582 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1996,Z7428,Z1996,Z1996⟩,Z3197⟩,⟨⟨Z477,(R Z5117 u78 78),Z477,Z477⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5715,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u43 Z2245 43),Z7660,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3574⟩,⟨⟨Z922,Z5225,Z922,Z922⟩,⟨(R Z1570 u78 78),Z6594,(R Z1570 u78 78),(R Z1570 u78 78)⟩,(R u113 Z2551 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4730,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1143,(R Z5440 u124 124),Z1143,Z1143⟩,⟨(R u107 Z1827 107),Z7036,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2992⟩,⟨⟨Z333,(R (R Z4890 u56 56) u120 120),Z333,Z333⟩,⟨Z1292,Z5616,Z1292,Z1292⟩,⟨Z2050,Z7479,Z2050,Z2050⟩,Z3241⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5142 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1489,Z5752,Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z7702,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3653⟩,⟨⟨Z984,Z5248,Z984,Z984⟩,⟨Z1586,Z6784,Z1586,Z1586⟩,(R u113 Z2617 113),(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4771,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1168,Z5509,Z1168,Z1168⟩,⟨(R Z1885 u108 108),Z7165,(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z3073⟩,⟨⟨(R u16 Z355 16),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1327,(R Z5650 u124 124),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7538,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3294⟩,⟨⟨(R u109 Z664 109),(R (R Z5169 u78 78) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1519,Z5788,Z1519,Z1519⟩,⟨(R u109 Z2363 109),Z7794,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3713⟩,⟨⟨Z1027,(R (R Z5281 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1609,Z6883,Z1609,Z1609⟩,(R u113 Z2713 113),(R (R Z4239 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1097,(R (R Z5348 u56 56) u120 120),Z1097,Z1097⟩,⟨(R u92 Z1656 92),Z6956,(R u92 Z1656 92),(R u92 Z1656 92)⟩,Z2827⟩,⟨⟨Z261,(R Z4823 u124 124),Z261,Z261⟩,⟨Z1204,Z5543,Z1204,Z1204⟩,⟨Z1976,Z7405,Z1976,Z1976⟩,Z3171⟩,⟨⟨Z398,(R Z5103 u78 78),Z398,Z398⟩,⟨(R Z1383 u28 28),(R (R Z5689 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2222 43),Z7626,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5205 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1547,(R Z5860 u124 124),Z1547,Z1547⟩,(R u113 Z2515 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4640 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,(R (R Z5393 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1768,Z7003,Z1768,Z1768⟩,Z2942⟩,⟨⟨(R Z298 u78 78),(R Z4856 u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1244,(R Z5595 u124 124),Z1244,Z1244⟩,⟨Z2021,Z7442,Z2021,Z2021⟩,Z3205⟩,⟨⟨(R u76 Z499 76),(R (R Z5124 u78 78) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5728 u56 56) u120 120),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2307 45),Z7669,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3591⟩,⟨⟨Z930,Z5234,Z930,Z930⟩,⟨Z1574,Z6709,Z1574,Z1574⟩,(R u113 Z2555 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4754 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1147,(R (R Z5460 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1837,Z7078,Z1837,Z1837⟩,(R Z2996 u124 124)⟩,⟨⟨Z340,(R (R Z4900 u56 56) u120 120),Z340,Z340⟩,⟨Z1305,(R (R Z5628 u56 56) u120 120),Z1305,Z1305⟩,⟨(R u112 Z2077 112),Z7503,(R u112 Z2077 112),(R u112 Z2077 112)⟩,Z3255⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z5147 u78 78),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1494,(R Z5765 u124 124),Z1494,Z1494⟩,⟨Z2329,Z7732,Z2329,Z2329⟩,Z3672⟩,⟨⟨Z989,Z5257,Z989,Z989⟩,⟨Z1590,Z6801,Z1590,Z1590⟩,Z2637,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z190,(R (R Z4780 u56 56) u120 120),Z190,Z190⟩,⟨Z1178,(R (R Z5517 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1890,Z7200,Z1890,Z1890⟩,(R Z3077 u28 28)⟩,⟨⟨(R u16 Z361 16),(R Z5074 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 Z1335 92),Z5655,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2175,Z7566,Z2175,Z2175⟩,Z3322⟩,⟨⟨Z696,(R Z5176 u78 78),Z696,Z696⟩,⟨Z1523,(R (R (R Z5811 u56 56) u120 120) u124 124),Z1523,Z1523⟩,⟨(R u112 Z2475 112),Z7810,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3719⟩,⟨⟨(R u92 Z1032 92),Z5290,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1613,Z6902,Z1613,Z1613⟩,(R u113 Z2720 113),(R (R Z4300 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4560,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5352,Z1101,Z1101⟩,⟨(R u92 Z1664 92),Z6963,(R u92 Z1664 92),(R u92 Z1664 92)⟩,Z2833⟩,⟨⟨Z268,Z4828,Z268,Z268⟩,⟨Z1212,(R (R Z5555 u56 56) u120 120),Z1212,Z1212⟩,⟨Z1985,Z7412,Z1985,Z1985⟩,Z3181⟩,⟨⟨(R Z405 u80 80),(R Z5108 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u92 Z1389 92),(R (R (R Z5702 u56 56) u120 120) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2232 107),Z7642,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3533⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5210,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1554,(R Z5872 u124 124),Z1554,Z1554⟩,(R u113 Z2519 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,(R (R Z5413 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1780,Z7007,Z1780,Z1780⟩,Z2958⟩,⟨⟨Z309,(R (R Z4864 u56 56) u120 120),Z309,Z309⟩,⟨(R Z1253 u120 120),(R (R Z5604 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2032,Z7457,Z2032,Z2032⟩,Z3211⟩,⟨⟨(R Z510 u78 78),(R Z5130 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1466,(R (R Z5739 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z7678,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3613⟩,⟨⟨Z934,Z5238,Z934,Z934⟩,⟨Z1578,Z6722,Z1578,Z1578⟩,(R u49 Z2579 49),Z4010⟩⟩,⟨⟨⟨Z160,(R Z4758 u78 78),Z160,Z160⟩,⟨Z1157,(R (R Z5477 u56 56) u120 120),Z1157,Z1157⟩,⟨Z1862,Z7103,Z1862,Z1862⟩,(R u43 Z3005 43)⟩,⟨⟨Z346,(R Z5058 u78 78),Z346,Z346⟩,⟨Z1313,Z5636,Z1313,Z1313⟩,⟨(R u112 Z2086 112),Z7509,(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R Z3262 u111 111)⟩,⟨⟨Z618,(R (R (R Z5153 u56 56) u78 78) u120 120),Z618,Z618⟩,⟨Z1509,(R Z5776 u124 124),Z1509,Z1509⟩,⟨(R u45 Z2337 45),Z7774,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3680⟩,⟨⟨Z995,(R Z5265 u124 124),Z995,Z995⟩,⟨Z1601,Z6824,Z1601,Z1601⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4178 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4786,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1184,Z5521,Z1184,Z1184⟩,⟨Z1943,Z7230,Z1943,Z1943⟩,(R u45 Z3111 45)⟩,⟨⟨(R u16 Z368 16),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1343,Z5662,Z1343,Z1343⟩,⟨Z2180,Z7577,Z2180,Z2180⟩,Z3372⟩,⟨⟨(R u16 Z732 16),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1527,(R Z5825 u124 124),Z1527,Z1527⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7844,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3735⟩,⟨⟨Z1065,Z5301,Z1065,Z1065⟩,⟨Z1617,Z6913,Z1617,Z1617⟩,Z2742,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4576 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5362,Z1105,Z1105⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6975,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2837 u120 120)⟩,⟨⟨Z285,Z4837,Z285,Z285⟩,⟨Z1229,Z5571,Z1229,Z1229⟩,⟨Z1990,Z7419,Z1990,Z1990⟩,Z3185⟩,⟨⟨(R u65 Z449 65),(R Z5113 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1395 92),(R Z5706 u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2239 107),Z7655,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3566⟩,⟨⟨Z883,Z5221,Z883,Z883⟩,⟨Z1563,Z6466,Z1563,Z1563⟩,(R u49 Z2526 49),Z3874⟩⟩,⟨⟨⟨Z87,(R (R Z4714 u56 56) u120 120),Z87,Z87⟩,⟨Z1128,(R (R Z5427 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u43 Z1792 43),Z7027,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2965⟩,⟨⟨Z328,(R (R Z4872 u56 56) u120 120),Z328,Z328⟩,⟨Z1266,Z5611,Z1266,Z1266⟩,⟨(R Z2043 u111 111),Z7463,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3236⟩,⟨⟨(R u43 Z532 43),(R Z5137 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1472,(R (R Z5748 u56 56) u120 120),Z1472,Z1472⟩,⟨(R u109 Z2316 109),Z7686,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3619⟩,⟨⟨Z959,(R Z5244 u124 124),Z959,Z959⟩,⟨Z1582,Z6736,Z1582,Z1582⟩,(R u113 Z2604 113),(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4766 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1163,(R Z5496 u124 124),Z1163,Z1163⟩,⟨Z1875,Z7119,Z1875,Z1875⟩,(R u107 Z3042 107)⟩,⟨⟨Z350,(R Z5062 u78 78),Z350,Z350⟩,⟨Z1317,Z5642,Z1317,Z1317⟩,⟨(R Z2098 u120 120),Z7531,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3268⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1515,(R (R Z5784 u56 56) u120 120),Z1515,Z1515⟩,⟨(R u112 (R u109 Z2357 109) 112),Z7789,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3707⟩,⟨⟨Z1002,(R (R Z5273 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1605,Z6855,Z1605,Z1605⟩,(R u49 Z2699 49),Z4214⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4797,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,(R Z5529 u124 124),Z1194,Z1194⟩,⟨Z1953,Z7246,Z1953,Z1953⟩,(R u109 Z3134 109)⟩,⟨⟨Z380,(R Z5089 u78 78),Z380,Z380⟩,⟨(R u92 Z1347 92),Z5671,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2204 u108 108),Z7600,(R Z2204 u108 108),(R Z2204 u108 108)⟩,Z3454⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5192 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1532,(R Z5835 u124 124),Z1532,Z1532⟩,(R u113 Z2507 113),Z3769⟩,⟨⟨Z1077,(R Z5310 u124 124),Z1077,Z1077⟩,⟨Z1625,Z6935,Z1625,Z1625⟩,(R Z2781 u120 120),Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4514,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1094,(R (R Z5336 u56 56) u120 120),Z1094,Z1094⟩,⟨(R u16 Z1645 16),Z6947,(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R Z2786 u120 120)⟩,⟨⟨Z244,Z4813,Z244,Z244⟩,⟨Z1199,(R Z5539 u124 124),Z1199,Z1199⟩,⟨Z1969,Z7292,Z1969,Z1969⟩,(R u109 Z3147 109)⟩,⟨⟨Z391,(R (R Z5099 u78 78) u124 124),Z391,Z391⟩,⟨Z1371,(R Z5684 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2214 43),Z7608,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3465⟩,⟨⟨(R u16 Z780 16),Z5200,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1538,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1538,Z1538⟩,(R u113 Z2512 113),Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4588,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,Z5372,Z1110,Z1110⟩,⟨Z1742,Z6983,Z1742,Z1742⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z295 u78 78),Z4848,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1238,(R (R Z5583 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2017,Z7429,Z2017,Z2017⟩,Z3199⟩,⟨⟨Z478,(R Z5119 u78 78),Z478,Z478⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5716,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u43 Z2250 43),Z7663,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3575⟩,⟨⟨Z926,(R (R Z5231 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1571 u78 78),Z6595,(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u113 Z2552 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4751 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1144,Z5441,Z1144,Z1144⟩,⟨(R u107 Z1828 107),Z7051,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2993 u124 124)⟩,⟨⟨Z334,(R Z4891 u124 124),Z334,Z334⟩,⟨Z1301,(R (R Z5621 u56 56) u120 120),Z1301,Z1301⟩,⟨Z2053,Z7482,Z2053,Z2053⟩,Z3242⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1490,(R (R Z5757 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u109 Z2326 109),Z7703,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3654⟩,⟨⟨Z985,(R (R Z5254 u56 56) u120 120),Z985,Z985⟩,⟨Z1587,Z6788,Z1587,Z1587⟩,Z2626,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4772,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1175,Z5510,Z1175,Z1175⟩,⟨(R Z1887 u108 108),Z7172,(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R Z3074 u28 28)⟩,⟨⟨Z356,(R (R Z5070 u78 78) u124 124),Z356,Z356⟩,⟨(R Z1329 u28 28),(R Z5651 u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7544,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u112 Z3300 112)⟩,⟨⟨(R u16 Z682 16),(R Z5170 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1520,(R (R Z5792 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7796,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3715⟩,⟨⟨Z1028,Z5286,Z1028,Z1028⟩,⟨Z1610,Z6889,Z1610,Z1610⟩,(R u113 Z2714 113),(R (R Z4240 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4548,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,(R Z5349 u124 124),Z1098,Z1098⟩,⟨(R u92 Z1658 92),Z6959,(R u92 Z1658 92),(R u92 Z1658 92)⟩,Z2828⟩,⟨⟨Z262,Z4824,Z262,Z262⟩,⟨Z1206,(R (R Z5547 u56 56) u120 120),Z1206,Z1206⟩,⟨Z1979,Z7406,Z1979,Z1979⟩,Z3176⟩,⟨⟨(R Z400 u80 80),(R Z5104 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1384 u28 28),(R (R Z5694 u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2223 43),Z7628,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5206,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1549,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1549,Z1549⟩,(R u113 Z2516 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5399 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1772,Z7004,Z1772,Z1772⟩,Z2946⟩,⟨⟨(R Z299 u78 78),Z4857,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1250 u120 120),Z5596,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2022,Z7443,Z2022,Z2022⟩,Z3207⟩,⟨⟨(R u76 Z500 76),(R Z5125 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z5729 u124 124),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2308 45),Z7672,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3593⟩,⟨⟨Z931,Z5235,Z931,Z931⟩,⟨Z1575,Z6713,Z1575,Z1575⟩,(R u113 Z2556 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4755 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R Z5461 u124 124),Z1148,Z1148⟩,⟨Z1853,Z7093,Z1853,Z1853⟩,Z2997⟩,⟨⟨Z341,(R Z4901 u124 124),Z341,Z341⟩,⟨Z1306,(R Z5629 u124 124),Z1306,Z1306⟩,⟨(R u112 Z2080 112),Z7504,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z5148 u78 78),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1498,Z5767,Z1498,Z1498⟩,⟨(R u45 Z2334 45),Z7769,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3674⟩,⟨⟨Z990,Z5258,Z990,Z990⟩,⟨Z1591,Z6804,Z1591,Z1591⟩,Z2648,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z4781 u124 124),Z194,Z194⟩,⟨Z1180,(R Z5518 u124 124),Z1180,Z1180⟩,⟨(R u45 Z1892 45),Z7206,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z3078 u28 28)⟩,⟨⟨Z363,(R Z5075 u78 78),Z363,Z363⟩,⟨(R u92 Z1336 92),(R (R Z5659 u56 56) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2176,Z7569,Z2176,Z2176⟩,Z3324⟩,⟨⟨Z724,(R (R (R Z5179 u56 56) u78 78) u120 120),Z724,Z724⟩,⟨Z1524,(R (R Z5812 u56 56) u120 120),Z1524,Z1524⟩,⟨(R u112 (R (R Z2482 u108 108) u111 111) 112),Z7811,(R u112 (R (R Z2482 u108 108) u111 111) 112),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩,Z3721⟩,⟨⟨Z1038,(R (R Z5294 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1614,Z6903,Z1614,Z1614⟩,(R u113 Z2725 113),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4573 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,Z5357,Z1102,Z1102⟩,⟨Z1666,Z6967,Z1666,Z1666⟩,(R Z2834 u120 120)⟩,⟨⟨Z276,(R (R Z4834 u56 56) u120 120),Z276,Z276⟩,⟨Z1215,Z5558,Z1215,Z1215⟩,⟨Z1987,Z7414,Z1987,Z1987⟩,Z3182⟩,⟨⟨(R u1 Z414 1),(R Z5109 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1391 92),(R (R Z5703 u56 56) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2233 107),Z7652,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5211,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1556,Z6346,Z1556,Z1556⟩,(R u113 Z2520 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4680 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R (R Z5414 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1782,Z7008,Z1782,Z1782⟩,Z2959⟩,⟨⟨Z310,(R Z4865 u124 124),Z310,Z310⟩,⟨Z1254,(R Z5605 u124 124),Z1254,Z1254⟩,⟨Z2035,Z7458,Z2035,Z2035⟩,Z3232⟩,⟨⟨Z512,(R (R (R Z5134 u56 56) u78 78) u120 120),Z512,Z512⟩,⟨Z1467,(R Z5740 u124 124),Z1467,Z1467⟩,⟨(R u45 Z2312 45),Z7681,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3614⟩,⟨⟨Z936,Z5239,Z936,Z936⟩,⟨Z1579,Z6723,Z1579,Z1579⟩,(R u49 Z2588 49),(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4760 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1158,(R (R Z5484 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1863,Z7109,Z1863,Z1863⟩,(R u43 Z3009 43)⟩,⟨⟨Z347,(R Z5059 u78 78),Z347,Z347⟩,⟨Z1314,(R (R Z5639 u56 56) u120 120),Z1314,Z1314⟩,⟨Z2088,Z7510,Z2088,Z2088⟩,(R Z3263 u111 111)⟩,⟨⟨(R u45 Z622 45),(R (R Z5154 u78 78) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1510,Z5777,Z1510,Z1510⟩,⟨(R u45 Z2338 45),Z7778,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3682⟩,⟨⟨Z996,Z5266,Z996,Z996⟩,⟨Z1602,Z6848,Z1602,Z1602⟩,(R (R Z2680 u120 120) u124 124),(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4787,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,Z5522,Z1186,Z1186⟩,⟨Z1946,Z7234,Z1946,Z1946⟩,(R u45 Z3115 45)⟩,⟨⟨Z369,(R (R Z5085 u78 78) u124 124),Z369,Z369⟩,⟨(R u92 Z1344 92),(R (R Z5668 u56 56) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2201,Z7579,Z2201,Z2201⟩,Z3382⟩,⟨⟨Z750,(R (R (R Z5188 u56 56) u78 78) u120 120),Z750,Z750⟩,⟨Z1528,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1528,Z1528⟩,⟨(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),Z7845,(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112)⟩,Z3739⟩,⟨⟨Z1070,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1070,Z1070⟩,⟨Z1618,Z6915,Z1618,Z1618⟩,Z2751,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4578 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5367,Z1106,Z1106⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6977,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2838 u120 120)⟩,⟨⟨Z286,Z4838,Z286,Z286⟩,⟨Z1230,(R (R Z5573 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1991,Z7422,Z1991,Z1991⟩,Z3188⟩,⟨⟨Z455,(R Z5114 u78 78),Z455,Z455⟩,⟨Z1398,Z5707,Z1398,Z1398⟩,⟨(R u107 Z2240 107),Z7656,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3569⟩,⟨⟨Z894,Z5222,Z894,Z894⟩,⟨(R Z1566 u78 78),Z6497,(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u49 Z2532 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4716 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1130,Z5432,Z1130,Z1130⟩,⟨(R u107 Z1815 107),Z7030,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2978⟩,⟨⟨Z329,(R (R Z4879 u56 56) u120 120),Z329,Z329⟩,⟨Z1267,(R (R Z5613 u56 56) u120 120),Z1267,Z1267⟩,⟨(R Z2044 u111 111),Z7464,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3237⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5138 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1477,(R (R Z5749 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2317 109),Z7687,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3620⟩,⟨⟨Z968,Z5245,Z968,Z968⟩,⟨Z1583,Z6739,Z1583,Z1583⟩,(R u113 Z2613 113),Z4042⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4767 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1164,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1164,Z1164⟩,⟨Z1876,Z7139,Z1876,Z1876⟩,(R u107 Z3044 107)⟩,⟨⟨Z351,(R Z5063 u78 78),Z351,Z351⟩,⟨Z1324,(R (R (R Z5647 u56 56) u120 120) u124 124),Z1324,Z1324⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7532,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3271⟩,⟨⟨(R u109 Z659 109),(R Z5163 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1516,(R (R Z5785 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u112 (R u109 Z2358 109) 112),Z7790,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3708⟩,⟨⟨Z1005,(R Z5274 u124 124),Z1005,Z1005⟩,⟨Z1606,Z6861,Z1606,Z1606⟩,(R u49 Z2700 49),Z4224⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4798,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,Z5531,Z1195,Z1195⟩,⟨Z1962,Z7257,Z1962,Z1962⟩,(R u109 Z3137 109)⟩,⟨⟨Z382,(R Z5090 u78 78),Z382,Z382⟩,⟨(R u92 Z1348 92),(R (R Z5676 u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2205 u108 108),Z7601,(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3456⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5194,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1534,(R (R Z5839 u56 56) u120 120),Z1534,Z1534⟩,(R u113 Z2508 113),Z3771⟩,⟨⟨Z1089,(R Z5311 u124 124),Z1089,Z1089⟩,⟨(R u16 Z1628 16),Z6937,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R Z2782 u120 120),(R (R Z4498 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4538 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5339,Z1095,Z1095⟩,⟨(R Z1647 u28 28),Z6950,(R Z1647 u28 28),(R Z1647 u28 28)⟩,Z2787⟩,⟨⟨Z247,Z4814,Z247,Z247⟩,⟨Z1201,Z5540,Z1201,Z1201⟩,⟨Z1972,Z7399,Z1972,Z1972⟩,Z3158⟩,⟨⟨Z392,(R Z5101 u78 78),Z392,Z392⟩,⟨(R Z1381 u28 28),Z5685,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2217 43),Z7610,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3496⟩,⟨⟨(R u16 Z785 16),Z5202,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1539,(R (R Z5858 u56 56) u120 120),Z1539,Z1539⟩,(R u113 Z2513 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4608 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R (R Z5378 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1749,Z7001,Z1749,Z1749⟩,(R u113 Z2934 113)⟩,⟨⟨Z296,Z4851,Z296,Z296⟩,⟨Z1239,Z5587,Z1239,Z1239⟩,⟨Z2018,Z7430,Z2018,Z2018⟩,Z3200⟩,⟨⟨(R u76 Z488 76),(R Z5120 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5721 u56 56) u120 120),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u45 Z2300 45),Z7664,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3578⟩,⟨⟨Z927,(R Z5232 u124 124),Z927,Z927⟩,⟨Z1572,Z6598,Z1572,Z1572⟩,(R u113 Z2553 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4752 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,Z5443,Z1145,Z1145⟩,⟨(R u107 Z1830 107),Z7069,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2994 u124 124)⟩,⟨⟨Z335,(R (R (R Z4898 u56 56) u120 120) u124 124),Z335,Z335⟩,⟨Z1302,Z5623,Z1302,Z1302⟩,⟨Z2056,Z7485,Z2056,Z2056⟩,Z3244⟩,⟨⟨(R u107 Z556 107),(R (R Z5145 u78 78) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1491,(R Z5758 u124 124),Z1491,Z1491⟩,⟨(R u109 Z2327 109),Z7704,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3656⟩,⟨⟨Z986,(R Z5255 u124 124),Z986,Z986⟩,⟨Z1588,Z6792,Z1588,Z1588⟩,Z2628,(R Z4150 u78 78)⟩⟩,⟨⟨⟨Z186,Z4773,Z186,Z186⟩,⟨Z1176,Z5511,Z1176,Z1176⟩,⟨(R Z1888 u108 108),Z7191,(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R Z3075 u28 28)⟩,⟨⟨Z357,(R Z5071 u78 78),Z357,Z357⟩,⟨(R Z1330 u28 28),Z5652,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7552,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u112 Z3306 112)⟩,⟨⟨(R u16 Z683 16),(R Z5171 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1521,(R (R Z5798 u56 56) u120 120),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3716⟩,⟨⟨(R u92 Z1029 92),(R (R Z5288 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1611,Z6892,Z1611,Z1611⟩,(R u113 Z2718 113),Z4249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4550,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,Z5350,Z1099,Z1099⟩,⟨Z1660,Z6960,Z1660,Z1660⟩,Z2830⟩,⟨⟨Z263,Z4826,Z263,Z263⟩,⟨Z1207,(R Z5548 u124 124),Z1207,Z1207⟩,⟨Z1981,Z7410,Z1981,Z1981⟩,Z3179⟩,⟨⟨(R Z401 u80 80),(R Z5106 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1385 u28 28),(R Z5695 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2224 43),Z7629,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5207,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1550,(R (R (R Z5870 u56 56) u120 120) u124 124),Z1550,Z1550⟩,(R u113 Z2517 113),Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4648,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R (R Z5404 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1775,Z7005,Z1775,Z1775⟩,Z2949⟩,⟨⟨Z300,Z4858,Z300,Z300⟩,⟨(R Z1251 u120 120),Z5597,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2026,Z7453,Z2026,Z2026⟩,Z3208⟩,⟨⟨(R u76 Z501 76),(R Z5126 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5730,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2309 45),Z7673,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3595⟩,⟨⟨Z932,Z5236,Z932,Z932⟩,⟨Z1576,Z6717,Z1576,Z1576⟩,(R u113 Z2557 113),Z3885⟩⟩,⟨⟨⟨Z139,(R Z4756 u78 78),Z139,Z139⟩,⟨Z1152,Z5463,Z1152,Z1152⟩,⟨Z1858,Z7094,Z1858,Z1858⟩,(R Z2998 u124 124)⟩,⟨⟨Z343,Z4903,Z343,Z343⟩,⟨Z1307,Z5630,Z1307,Z1307⟩,⟨Z2082,Z7506,Z2082,Z2082⟩,(R Z3260 u111 111)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5149 u78 78),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1506,(R (R Z5770 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u45 Z2335 45),Z7771,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3675⟩,⟨⟨Z992,Z5262,Z992,Z992⟩,⟨Z1592,Z6820,Z1592,Z1592⟩,(R (R Z2675 u120 120) u124 124),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4782,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1182,Z5519,Z1182,Z1182⟩,⟨(R u109 Z1918 109),Z7218,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3105⟩,⟨⟨(R u16 Z364 16),(R Z5076 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1337 92),(R Z5660 u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2177,Z7570,Z2177,Z2177⟩,Z3325⟩,⟨⟨(R u16 Z729 16),(R Z5181 u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1525,(R (R Z5813 u56 56) u120 120),Z1525,Z1525⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),Z7817,(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩,Z3722⟩,⟨⟨Z1042,(R (R Z5299 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1615,Z6905,Z1615,Z1615⟩,(R u113 Z2726 113),(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4574 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z5360 u124 124),Z1103,Z1103⟩,⟨(R u92 Z1669 92),Z6973,(R u92 Z1669 92),(R u92 Z1669 92)⟩,(R Z2835 u120 120)⟩,⟨⟨Z277,(R Z4835 u124 124),Z277,Z277⟩,⟨Z1218,(R (R Z5562 u56 56) u120 120),Z1218,Z1218⟩,⟨Z1988,Z7415,Z1988,Z1988⟩,Z3183⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1393 92),(R (R Z5704 u56 56) u120 120),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2234 107),Z7653,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3559⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5218 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1558,Z6354,Z1558,Z1558⟩,(R u113 Z2521 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4710 u56 56) u120 120) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R Z5415 u124 124),Z1125,Z1125⟩,⟨Z1784,Z7012,Z1784,Z1784⟩,Z2960⟩,⟨⟨Z320,Z4866,Z320,Z320⟩,⟨Z1255,Z5606,Z1255,Z1255⟩,⟨Z2038,Z7459,Z2038,Z2038⟩,Z3234⟩,⟨⟨(R u43 Z528 43),(R (R Z5135 u78 78) u124 124),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1468,Z5741,Z1468,Z1468⟩,⟨(R u109 Z2314 109),Z7683,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩,⟨⟨Z941,Z5241,Z941,Z941⟩,⟨Z1580,Z6726,Z1580,Z1580⟩,(R u113 Z2602 113),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨Z173,(R (R (R Z4764 u56 56) u78 78) u120 120),Z173,Z173⟩,⟨Z1160,(R (R Z5490 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1869,Z7110,Z1869,Z1869⟩,(R u43 Z3018 43)⟩,⟨⟨Z348,(R Z5060 u78 78),Z348,Z348⟩,⟨Z1315,(R Z5640 u124 124),Z1315,Z1315⟩,⟨(R u112 Z2090 112),Z7511,(R u112 Z2090 112),(R u112 Z2090 112)⟩,Z3264⟩,⟨⟨(R u45 Z628 45),(R Z5155 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1513,Z5778,Z1513,Z1513⟩,⟨(R u45 Z2339 45),Z7780,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3683⟩,⟨⟨Z999,Z5267,Z999,Z999⟩,⟨Z1603,Z6851,Z1603,Z1603⟩,(R u49 Z2688 49),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4788,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1187,Z5524,Z1187,Z1187⟩,⟨Z1949,Z7235,Z1949,Z1949⟩,(R u45 Z3119 45)⟩,⟨⟨(R u16 Z370 16),(R Z5086 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1345 92),(R Z5669 u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2202 u108 108),Z7584,(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3451⟩,⟨⟨Z764,(R (R (R Z5189 u56 56) u78 78) u120 120),Z764,Z764⟩,⟨Z1529,(R (R Z5833 u56 56) u120 120),Z1529,Z1529⟩,⟨(R u49 Z2505 49),Z7848,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3756⟩,⟨⟨Z1072,(R (R Z5308 u56 56) u120 120),Z1072,Z1072⟩,⟨Z1620,Z6933,Z1620,Z1620⟩,Z2754,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4580 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z5369 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6978,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2839⟩,⟨⟨Z289,(R (R Z4845 u56 56) u120 120),Z289,Z289⟩,⟨Z1232,Z5576,Z1232,Z1232⟩,⟨Z1993,Z7425,Z1993,Z1993⟩,Z3189⟩,⟨⟨Z459,(R Z5115 u78 78),Z459,Z459⟩,⟨Z1412,(R (R Z5713 u56 56) u120 120),Z1412,Z1412⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z7658,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3570⟩,⟨⟨Z906,Z5223,Z906,Z906⟩,⟨(R Z1568 u78 78),Z6499,(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u113 Z2549 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4718 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z5437,Z1131,Z1131⟩,⟨(R u107 Z1818 107),Z7032,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2989⟩,⟨⟨Z331,(R (R Z4885 u56 56) u120 120),Z331,Z331⟩,⟨Z1279,(R Z5614 u124 124),Z1279,Z1279⟩,⟨(R Z2048 u111 111),Z7467,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3238⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5139 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1487,(R Z5750 u124 124),Z1487,Z1487⟩,⟨(R u109 Z2323 109),Z7697,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3641⟩,⟨⟨Z970,Z5246,Z970,Z970⟩,⟨Z1584,Z6779,Z1584,Z1584⟩,(R u113 Z2614 113),(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4769,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1165,(R (R Z5504 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1882,Z7141,Z1882,Z1882⟩,(R u107 Z3045 107)⟩,⟨⟨Z352,(R Z5064 u78 78),Z352,Z352⟩,⟨Z1325,(R (R Z5648 u56 56) u120 120),Z1325,Z1325⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7534,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3277⟩,⟨⟨(R u109 Z660 109),(R Z5164 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1517,(R Z5786 u124 124),Z1517,Z1517⟩,⟨(R u109 Z2360 109),Z7792,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3710⟩,⟨⟨Z1008,Z5275,Z1008,Z1008⟩,⟨Z1607,Z6862,Z1607,Z1607⟩,(R u113 Z2708 113),(R (R Z4237 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1196,Z5532,Z1196,Z1196⟩,⟨Z1964,Z7260,Z1964,Z1964⟩,(R u109 Z3141 109)⟩,⟨⟨Z383,(R Z5094 u78 78),Z383,Z383⟩,⟨(R u92 Z1349 92),(R Z5677 u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2210 43),Z7602,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3458⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5195,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1535,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1535,Z1535⟩,(R u113 Z2509 113),Z3773⟩,⟨⟨Z1090,Z5312,Z1090,Z1090⟩,⟨(R u16 Z1633 16),Z6941,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R Z2783 u120 120),(R (R Z4500 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22941 ok22941)
